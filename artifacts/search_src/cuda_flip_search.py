"""
RTX 3090 Shared-SRAM CUDA Flip-Graph Search (F2 & Projective Sign-Normalized F3)
+ C++17 Hensel Lifting & Exact Rational Verification Pipeline.
"""

from __future__ import annotations
import ctypes
import math
import pathlib
import subprocess
import time
import cupy as cp
import numpy as np

from tensors import build_tensor, trivial_decomposition, verify_exact_rational, analyze_block_recursion

HERE = pathlib.Path(__file__).resolve().parent
DLL_PATH = HERE / "hensel_fast.dll"


def ensure_hensel_dll() -> ctypes.CDLL:
    if not DLL_PATH.exists() or DLL_PATH.stat().st_mtime < (HERE / "hensel_fast.cpp").stat().st_mtime:
        vcvars = r"C:\Program Files (x86)\Microsoft Visual Studio\18\BuildTools\VC\Auxiliary\Build\vcvars64.bat"
        bat = HERE / "_build_dll.bat"
        bat.write_text(
            f'@call "{vcvars}"\n@cl /nologo /std:c++17 /O2 /arch:AVX2 /EHsc /LD "{HERE / "hensel_fast.cpp"}" /Fe:"{DLL_PATH}"\n',
            encoding="utf-8",
        )
        subprocess.run([str(bat)], cwd=str(HERE), check=True)
    lib = ctypes.CDLL(str(DLL_PATH))
    lib.lift_and_reconstruct.argtypes = [
        ctypes.c_int,
        ctypes.POINTER(ctypes.c_int64),
        ctypes.POINTER(ctypes.c_int64),
        ctypes.POINTER(ctypes.c_int64),
        ctypes.POINTER(ctypes.c_int64),
        ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int,
        ctypes.POINTER(ctypes.c_int64),
        ctypes.POINTER(ctypes.c_int64),
        ctypes.POINTER(ctypes.c_int64),
    ]
    lib.lift_and_reconstruct.restype = ctypes.c_int
    return lib


CUDA_SOURCE = r"""
extern "C" {

#define MAX_R 127
#define MAX_FLIPS 256
#define BLK_F2 8
#define BLK_F3 6

__device__ __forceinline__ unsigned long long splitmix64(unsigned long long& state) {
    unsigned long long z = (state += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

// ============================================================================
// F2 Shared-Memory Flip-Graph Kernel (Zero Local-Memory Spill!)
// ============================================================================

__device__ __forceinline__ void del_term_f2(unsigned long long* u, unsigned long long* v, unsigned long long* w, int& r, int idx) {
    --r;
    if (idx < r) {
        u[idx] = u[r]; v[idx] = v[r]; w[idx] = w[r];
    }
}

__device__ void reduce_all_f2(unsigned long long* u, unsigned long long* v, unsigned long long* w, int& r) {
    bool changed = true;
    while (changed) {
        changed = false;
        for (int p = 0; p < r && !changed; ++p) {
            if (u[p] == 0 || v[p] == 0 || w[p] == 0) {
                del_term_f2(u, v, w, r, p);
                changed = true;
                break;
            }
            for (int q = p + 1; q < r; ++q) {
                int eq_u = (u[p] == u[q]);
                int eq_v = (v[p] == v[q]);
                int eq_w = (w[p] == w[q]);
                if (eq_u + eq_v + eq_w >= 2) {
                    if (eq_u && eq_v) {
                        w[p] ^= w[q];
                        del_term_f2(u, v, w, r, q);
                        if (w[p] == 0) del_term_f2(u, v, w, r, p);
                    } else if (eq_u && eq_w) {
                        v[p] ^= v[q];
                        del_term_f2(u, v, w, r, q);
                        if (v[p] == 0) del_term_f2(u, v, w, r, p);
                    } else {
                        u[p] ^= u[q];
                        del_term_f2(u, v, w, r, q);
                        if (u[p] == 0) del_term_f2(u, v, w, r, p);
                    }
                    changed = true;
                    break;
                }
            }
        }
    }
}

__device__ int rebuild_flips_f2(
    const unsigned long long* u, const unsigned long long* v, const unsigned long long* w,
    int r, unsigned short* flips)
{
    int nf = 0;
    for (int p = 0; p < r; ++p) {
        for (int q = p + 1; q < r; ++q) {
            if (u[p] == u[q])      { if (nf < MAX_FLIPS) flips[nf++] = (unsigned short)((0 << 14) | (p << 7) | q); }
            else if (v[p] == v[q]) { if (nf < MAX_FLIPS) flips[nf++] = (unsigned short)((1 << 14) | (p << 7) | q); }
            else if (w[p] == w[q]) { if (nf < MAX_FLIPS) flips[nf++] = (unsigned short)((2 << 14) | (p << 7) | q); }
        }
    }
    return nf;
}

__global__ void flip_walk_f2_kernel(
    const unsigned long long* __restrict__ pool_in,
    int pool_count,
    int start_r,
    int max_steps,
    int plus_lim,
    int save_eq,
    unsigned long long base_seed,
    unsigned long long* __restrict__ out_schemes,
    int* __restrict__ out_ranks)
{
    __shared__ unsigned long long s_u[BLK_F2][MAX_R];
    __shared__ unsigned long long s_v[BLK_F2][MAX_R];
    __shared__ unsigned long long s_w[BLK_F2][MAX_R];
    __shared__ unsigned short s_flips[BLK_F2][MAX_FLIPS];

    int lt = threadIdx.x;
    int tid = blockIdx.x * BLK_F2 + lt;
    unsigned long long rng = base_seed ^ ((unsigned long long)(tid + 1) * 0x9e3779b97f4a7c15ULL);
    splitmix64(rng);

    unsigned long long* u = s_u[lt];
    unsigned long long* v = s_v[lt];
    unsigned long long* w = s_w[lt];
    unsigned short* flips = s_flips[lt];

    int src_idx = (int)(splitmix64(rng) % (unsigned long long)pool_count);
    const unsigned long long* src = pool_in + (size_t)src_idx * start_r * 3;
    int r = start_r;
    for (int i = 0; i < r; ++i) {
        u[i] = src[3 * i + 0]; v[i] = src[3 * i + 1]; w[i] = src[3 * i + 2];
    }

    reduce_all_f2(u, v, w, r);
    int nf = rebuild_flips_f2(u, v, w, r, flips);
    int since_event = 0;
    const int r_cap = (start_r + 2 <= MAX_R) ? (start_r + 2) : MAX_R;

    for (int step = 0; step < max_steps && r >= start_r; ++step) {
        if ((nf == 0 || since_event >= plus_lim) && r < r_cap && r >= 2) {
            unsigned long long rnd = splitmix64(rng);
            int i1 = (int)(rnd % (unsigned long long)r);
            int i2 = (int)((rnd >> 16) % (unsigned long long)(r - 1));
            if (i2 >= i1) ++i2;
            int var = (int)((rnd >> 32) % 3ULL);
            unsigned long long u1 = u[i1], v1 = v[i1], w1 = w[i1];
            unsigned long long u2 = u[i2], v2 = v[i2], w2 = w[i2];
            if (var == 0) {
                u[i1] = u1 ^ u2; v[i1] = v1;      w[i1] = w1;
                u[i2] = u2;      v[i2] = v2;      w[i2] = w2 ^ w1;
                u[r]  = u2;      v[r]  = v2 ^ v1; w[r]  = w1;
            } else if (var == 1) {
                u[i1] = u1;      v[i1] = v1 ^ v2; w[i1] = w1;
                u[i2] = u2 ^ u1; v[i2] = v2;      w[i2] = w2;
                u[r]  = u1;      v[r]  = v2;      w[r]  = w2 ^ w1;
            } else {
                u[i1] = u1;      v[i1] = v1;      w[i1] = w1 ^ w2;
                u[i2] = u2;      v[i2] = v2 ^ v1; w[i2] = w2;
                u[r]  = u2 ^ u1; v[r]  = v1;      w[r]  = w2;
            }
            ++r;
            reduce_all_f2(u, v, w, r);
            nf = rebuild_flips_f2(u, v, w, r, flips);
            since_event = 0;
            continue;
        }
        if (nf == 0) break;

        unsigned long long rnd = splitmix64(rng);
        int f_idx = (int)(rnd % (unsigned long long)nf);
        unsigned short code = flips[f_idx];
        int mode = (code >> 14) & 3;
        int j1 = (code >> 7) & 127;
        int j2 = code & 127;
        if (rnd & (1ULL << 20)) { int tmp = j1; j1 = j2; j2 = tmp; }
        int m1 = (mode == 0) ? 1 : ((mode == 1) ? 2 : 0);
        int m2 = (mode == 0) ? 2 : ((mode == 1) ? 0 : 1);
        if (rnd & (1ULL << 21)) { int tmp = m1; m1 = m2; m2 = tmp; }

        if (m1 == 0) u[j1] ^= u[j2]; else if (m1 == 1) v[j1] ^= v[j2]; else w[j1] ^= w[j2];
        if (m2 == 0) u[j2] ^= u[j1]; else if (m2 == 1) v[j2] ^= v[j1]; else w[j2] ^= w[j1];

        ++since_event;
        int prev_r = r;

        bool need_full = (u[j1] == 0 || v[j1] == 0 || w[j1] == 0 || u[j2] == 0 || v[j2] == 0 || w[j2] == 0);
        if (!need_full) {
            for (int k = 0; k < r; ++k) {
                if (k != j1 && ((u[j1] == u[k]) + (v[j1] == v[k]) + (w[j1] == w[k]) >= 2)) { need_full = true; break; }
                if (k != j2 && k != j1 && ((u[j2] == u[k]) + (v[j2] == v[k]) + (w[j2] == w[k]) >= 2)) { need_full = true; break; }
            }
        }

        if (need_full) {
            reduce_all_f2(u, v, w, r);
            nf = rebuild_flips_f2(u, v, w, r, flips);
            if (r < prev_r) since_event = 0;
        } else {
            int wp = 0;
            for (int t = 0; t < nf; ++t) {
                unsigned short c = flips[t];
                int p = (c >> 7) & 127, q = c & 127;
                if (p != j1 && q != j1 && p != j2 && q != j2) flips[wp++] = c;
            }
            nf = wp;
            for (int k = 0; k < r; ++k) {
                if (k != j1 && k != j2) {
                    int a = (j1 < k) ? j1 : k, b = (j1 < k) ? k : j1;
                    if (u[j1] == u[k])      { if (nf < MAX_FLIPS) flips[nf++] = (unsigned short)((0 << 14) | (a << 7) | b); }
                    else if (v[j1] == v[k]) { if (nf < MAX_FLIPS) flips[nf++] = (unsigned short)((1 << 14) | (a << 7) | b); }
                    else if (w[j1] == w[k]) { if (nf < MAX_FLIPS) flips[nf++] = (unsigned short)((2 << 14) | (a << 7) | b); }

                    int a2 = (j2 < k) ? j2 : k, b2 = (j2 < k) ? k : j2;
                    if (u[j2] == u[k])      { if (nf < MAX_FLIPS) flips[nf++] = (unsigned short)((0 << 14) | (a2 << 7) | b2); }
                    else if (v[j2] == v[k]) { if (nf < MAX_FLIPS) flips[nf++] = (unsigned short)((1 << 14) | (a2 << 7) | b2); }
                    else if (w[j2] == w[k]) { if (nf < MAX_FLIPS) flips[nf++] = (unsigned short)((2 << 14) | (a2 << 7) | b2); }
                }
            }
            int a12 = (j1 < j2) ? j1 : j2, b12 = (j1 < j2) ? j2 : j1;
            if (u[j1] == u[j2])      { if (nf < MAX_FLIPS) flips[nf++] = (unsigned short)((0 << 14) | (a12 << 7) | b12); }
            else if (v[j1] == v[j2]) { if (nf < MAX_FLIPS) flips[nf++] = (unsigned short)((1 << 14) | (a12 << 7) | b12); }
            else if (w[j1] == w[j2]) { if (nf < MAX_FLIPS) flips[nf++] = (unsigned short)((2 << 14) | (a12 << 7) | b12); }
        }
    }

    out_ranks[tid] = r;
    if (r < start_r || (save_eq && r == start_r)) {
        unsigned long long* dst = out_schemes + (size_t)tid * start_r * 3;
        for (int i = 0; i < r; ++i) {
            dst[3 * i + 0] = u[i]; dst[3 * i + 1] = v[i]; dst[3 * i + 2] = w[i];
        }
    }
}

// ============================================================================
// F3 Shared-Memory Projective Sign-Normalized Flip-Graph Kernel (Zero Spill!)
// ============================================================================

struct B3 {
    unsigned long long lo;
    unsigned long long hi;
};

__device__ __forceinline__ bool b3_zero(B3 x) { return (x.lo | x.hi) == 0ULL; }
__device__ __forceinline__ bool b3_eq(B3 a, B3 b) { return a.lo == b.lo && a.hi == b.hi; }
__device__ __forceinline__ B3 b3_neg(B3 x) { return {x.hi, x.lo}; }
__device__ __forceinline__ B3 b3_add(B3 a, B3 b) {
    unsigned long long u = (a.lo | b.lo) & (a.hi | b.hi);
    return {(a.lo ^ b.lo) ^ (a.hi & b.hi) ^ u, (a.hi ^ b.hi) ^ (a.lo & b.lo) ^ u};
}
__device__ __forceinline__ B3 b3_sub(B3 a, B3 b) { return b3_add(a, b3_neg(b)); }

__device__ __forceinline__ bool b3_need_neg(B3 x) {
    unsigned long long nz = x.lo | x.hi;
    unsigned long long lsb = nz & (~nz + 1ULL);
    return (x.hi & lsb) != 0ULL;
}

// Returns canonical w (lowest nonzero trit == +1) and sets sgn = +1 or -1
__device__ __forceinline__ B3 b3_canon(B3 x, int& sgn) {
    if (b3_need_neg(x)) { sgn = -1; return b3_neg(x); }
    sgn = 1; return x;
}

__device__ __forceinline__ int b3_collinear_w(B3 a, B3 b) {
    if (b3_eq(a, b)) return 1;
    if (a.lo == b.hi && a.hi == b.lo) return -1;
    return 0;
}

__device__ __forceinline__ void norm_uv_f3(B3& u, B3& v, B3& w) {
    if (b3_need_neg(u)) { u = b3_neg(u); w = b3_neg(w); }
    if (b3_need_neg(v)) { v = b3_neg(v); w = b3_neg(w); }
}

__device__ __forceinline__ void del_term_f3(B3* u, B3* v, B3* w, int& r, int idx) {
    --r;
    if (idx < r) { u[idx] = u[r]; v[idx] = v[r]; w[idx] = w[r]; }
}

__device__ void reduce_all_f3(B3* u, B3* v, B3* w, int& r) {
    for (int i = 0; i < r; ) {
        if (b3_zero(u[i]) || b3_zero(v[i]) || b3_zero(w[i])) {
            del_term_f3(u, v, w, r, i);
        } else {
            norm_uv_f3(u[i], v[i], w[i]);
            ++i;
        }
    }
    bool changed = true;
    while (changed) {
        changed = false;
        for (int p = 0; p < r && !changed; ++p) {
            for (int q = p + 1; q < r; ++q) {
                int eq_u = b3_eq(u[p], u[q]);
                int eq_v = b3_eq(v[p], v[q]);
                int sw   = b3_collinear_w(w[p], w[q]);
                int eq_w = (sw != 0);
                if (eq_u + eq_v + eq_w >= 2) {
                    if (eq_u && eq_v) {
                        w[p] = b3_add(w[p], w[q]);
                        del_term_f3(u, v, w, r, q);
                        if (b3_zero(w[p])) del_term_f3(u, v, w, r, p);
                        else norm_uv_f3(u[p], v[p], w[p]);
                    } else if (eq_u && eq_w) {
                        v[p] = (sw == 1) ? b3_add(v[p], v[q]) : b3_sub(v[p], v[q]);
                        del_term_f3(u, v, w, r, q);
                        if (b3_zero(v[p])) del_term_f3(u, v, w, r, p);
                        else norm_uv_f3(u[p], v[p], w[p]);
                    } else {
                        u[p] = (sw == 1) ? b3_add(u[p], u[q]) : b3_sub(u[p], u[q]);
                        del_term_f3(u, v, w, r, q);
                        if (b3_zero(u[p])) del_term_f3(u, v, w, r, p);
                        else norm_uv_f3(u[p], v[p], w[p]);
                    }
                    changed = true;
                    break;
                }
            }
        }
    }
}

__device__ int rebuild_flips_f3(const B3* u, const B3* v, const B3* w, int r, unsigned short* flips) {
    int nf = 0;
    for (int p = 0; p < r; ++p) {
        for (int q = p + 1; q < r; ++q) {
            if (b3_eq(u[p], u[q]))                  { if (nf < MAX_FLIPS) flips[nf++] = (unsigned short)((0 << 14) | (p << 7) | q); }
            else if (b3_eq(v[p], v[q]))             { if (nf < MAX_FLIPS) flips[nf++] = (unsigned short)((1 << 14) | (p << 7) | q); }
            else if (b3_collinear_w(w[p], w[q]) != 0) { if (nf < MAX_FLIPS) flips[nf++] = (unsigned short)((2 << 14) | (p << 7) | q); }
        }
    }
    return nf;
}

__global__ void flip_walk_f3_kernel(
    const unsigned long long* __restrict__ pool_in,
    int pool_count,
    int start_r,
    int max_steps,
    int plus_lim,
    int save_eq,
    unsigned long long base_seed,
    unsigned long long* __restrict__ out_schemes,
    int* __restrict__ out_ranks)
{
    // Total shared memory: 8 * (80 * 3 * 16 + 256 * 2) = 8 * (3840 + 512) = 34,816 bytes (< 48 KB!)
    __shared__ B3 s_u[BLK_F3][MAX_R];
    __shared__ B3 s_v[BLK_F3][MAX_R];
    __shared__ B3 s_w[BLK_F3][MAX_R];
    __shared__ unsigned short s_flips[BLK_F3][MAX_FLIPS];

    int lt = threadIdx.x;
    int tid = blockIdx.x * BLK_F3 + lt;
    unsigned long long rng = base_seed ^ ((unsigned long long)(tid + 1) * 0x9e3779b97f4a7c15ULL);
    splitmix64(rng);

    B3* u = s_u[lt];
    B3* v = s_v[lt];
    B3* w = s_w[lt];
    unsigned short* flips = s_flips[lt];

    int src_idx = (int)(splitmix64(rng) % (unsigned long long)pool_count);
    const unsigned long long* src = pool_in + (size_t)src_idx * start_r * 6;
    int r = start_r;
    for (int i = 0; i < r; ++i) {
        u[i] = {src[6 * i + 0], src[6 * i + 1]};
        v[i] = {src[6 * i + 2], src[6 * i + 3]};
        w[i] = {src[6 * i + 4], src[6 * i + 5]};
    }

    reduce_all_f3(u, v, w, r);
    int nf = rebuild_flips_f3(u, v, w, r, flips);
    int since_event = 0;
    const int r_cap = (start_r + 2 <= MAX_R) ? (start_r + 2) : MAX_R;

    for (int step = 0; step < max_steps && r >= start_r; ++step) {
        if ((nf == 0 || since_event >= plus_lim) && r < r_cap && r >= 2) {
            unsigned long long rnd = splitmix64(rng);
            int i1 = (int)(rnd % (unsigned long long)r);
            int i2 = (int)((rnd >> 16) % (unsigned long long)(r - 1));
            if (i2 >= i1) ++i2;
            int var = (int)((rnd >> 32) % 3ULL);
            bool neg_a = (rnd & (1ULL << 40)) != 0ULL;

            B3 u1 = u[i1], v1 = v[i1], w1 = w[i1];
            B3 u2 = u[i2], v2 = v[i2], w2 = w[i2];
            if (var == 0) {
                u[i1] = neg_a ? b3_sub(u1, u2) : b3_add(u1, u2); v[i1] = v1; w[i1] = w1;
                u[i2] = u2; v[i2] = v2; w[i2] = neg_a ? b3_add(w2, w1) : b3_sub(w2, w1);
                u[r]  = neg_a ? b3_neg(u2) : u2; v[r] = b3_sub(v2, v1); w[r] = w1;
            } else if (var == 1) {
                u[i1] = u1; v[i1] = neg_a ? b3_sub(v1, v2) : b3_add(v1, v2); w[i1] = w1;
                u[i2] = neg_a ? b3_add(u2, u1) : b3_sub(u2, u1); v[i2] = v2; w[i2] = w2;
                u[r]  = u1; v[r] = neg_a ? b3_neg(v2) : v2; w[r] = b3_sub(w2, w1);
            } else {
                u[i1] = u1; v[i1] = v1; w[i1] = neg_a ? b3_sub(w1, w2) : b3_add(w1, w2);
                u[i2] = u2; v[i2] = neg_a ? b3_add(v2, v1) : b3_sub(v2, v1); w[i2] = w2;
                u[r]  = b3_sub(u2, u1); v[r] = v1; w[r] = neg_a ? b3_neg(w2) : w2;
            }
            ++r;
            reduce_all_f3(u, v, w, r);
            nf = rebuild_flips_f3(u, v, w, r, flips);
            since_event = 0;
            continue;
        }
        if (nf == 0) break;

        unsigned long long rnd = splitmix64(rng);
        int f_idx = (int)(rnd % (unsigned long long)nf);
        unsigned short code = flips[f_idx];
        int mode = (code >> 14) & 3;
        int j1 = (code >> 7) & 127;
        int j2 = code & 127;
        if (rnd & (1ULL << 20)) { int tmp = j1; j1 = j2; j2 = tmp; }
        int m1 = (mode == 0) ? 1 : ((mode == 1) ? 2 : 0);
        int m2 = (mode == 0) ? 2 : ((mode == 1) ? 0 : 1);
        if (rnd & (1ULL << 21)) { int tmp = m1; m1 = m2; m2 = tmp; }
        int alpha = (rnd & (1ULL << 22)) ? -1 : 1;
        int s = (mode == 2) ? b3_collinear_w(w[j1], w[j2]) : 1;

        B3* arr1 = (m1 == 0) ? u : ((m1 == 1) ? v : w);
        B3* arr2 = (m2 == 0) ? u : ((m2 == 1) ? v : w);
        arr1[j1] = (alpha == 1) ? b3_sub(arr1[j1], arr1[j2]) : b3_add(arr1[j1], arr1[j2]);
        arr2[j2] = (alpha * s == 1) ? b3_add(arr2[j2], arr2[j1]) : b3_sub(arr2[j2], arr2[j1]);

        ++since_event;
        int prev_r = r;

        bool need_full = b3_zero(u[j1]) || b3_zero(v[j1]) || b3_zero(w[j1]) ||
                         b3_zero(u[j2]) || b3_zero(v[j2]) || b3_zero(w[j2]);
        if (!need_full) {
            norm_uv_f3(u[j1], v[j1], w[j1]);
            norm_uv_f3(u[j2], v[j2], w[j2]);
            for (int k = 0; k < r; ++k) {
                if (k != j1) {
                    int c1 = b3_eq(u[j1], u[k]) + b3_eq(v[j1], v[k]) + (b3_collinear_w(w[j1], w[k]) != 0);
                    if (c1 >= 2) { need_full = true; break; }
                }
                if (k != j2 && k != j1) {
                    int c2 = b3_eq(u[j2], u[k]) + b3_eq(v[j2], v[k]) + (b3_collinear_w(w[j2], w[k]) != 0);
                    if (c2 >= 2) { need_full = true; break; }
                }
            }
        }

        if (need_full) {
            reduce_all_f3(u, v, w, r);
            nf = rebuild_flips_f3(u, v, w, r, flips);
            if (r < prev_r) since_event = 0;
        } else {
            int wp = 0;
            for (int t = 0; t < nf; ++t) {
                unsigned short c = flips[t];
                int p = (c >> 7) & 127, q = c & 127;
                if (p != j1 && q != j1 && p != j2 && q != j2) flips[wp++] = c;
            }
            nf = wp;
            for (int k = 0; k < r; ++k) {
                if (k != j1 && k != j2) {
                    int a = (j1 < k) ? j1 : k, b = (j1 < k) ? k : j1;
                    if (b3_eq(u[j1], u[k]))                  { if (nf < MAX_FLIPS) flips[nf++] = (unsigned short)((0 << 14) | (a << 7) | b); }
                    else if (b3_eq(v[j1], v[k]))             { if (nf < MAX_FLIPS) flips[nf++] = (unsigned short)((1 << 14) | (a << 7) | b); }
                    else if (b3_collinear_w(w[j1], w[k]) != 0) { if (nf < MAX_FLIPS) flips[nf++] = (unsigned short)((2 << 14) | (a << 7) | b); }

                    int a2 = (j2 < k) ? j2 : k, b2 = (j2 < k) ? k : j2;
                    if (b3_eq(u[j2], u[k]))                  { if (nf < MAX_FLIPS) flips[nf++] = (unsigned short)((0 << 14) | (a2 << 7) | b2); }
                    else if (b3_eq(v[j2], v[k]))             { if (nf < MAX_FLIPS) flips[nf++] = (unsigned short)((1 << 14) | (a2 << 7) | b2); }
                    else if (b3_collinear_w(w[j2], w[k]) != 0) { if (nf < MAX_FLIPS) flips[nf++] = (unsigned short)((2 << 14) | (a2 << 7) | b2); }
                }
            }
            int a12 = (j1 < j2) ? j1 : j2, b12 = (j1 < j2) ? j2 : j1;
            if (b3_eq(u[j1], u[j2]))                  { if (nf < MAX_FLIPS) flips[nf++] = (unsigned short)((0 << 14) | (a12 << 7) | b12); }
            else if (b3_eq(v[j1], v[j2]))             { if (nf < MAX_FLIPS) flips[nf++] = (unsigned short)((1 << 14) | (a12 << 7) | b12); }
            else if (b3_collinear_w(w[j1], w[j2]) != 0) { if (nf < MAX_FLIPS) flips[nf++] = (unsigned short)((2 << 14) | (a12 << 7) | b12); }
        }
    }

    out_ranks[tid] = r;
    if (r < start_r || (save_eq && r == start_r)) {
        unsigned long long* dst = out_schemes + (size_t)tid * start_r * 6;
        for (int i = 0; i < r; ++i) {
            dst[6 * i + 0] = u[i].lo; dst[6 * i + 1] = u[i].hi;
            dst[6 * i + 2] = v[i].lo; dst[6 * i + 3] = v[i].hi;
            dst[6 * i + 4] = w[i].lo; dst[6 * i + 5] = w[i].hi;
        }
    }
}

} // extern "C"
"""

_MOD = cp.RawModule(code=CUDA_SOURCE)
_KERN_F2 = _MOD.get_function("flip_walk_f2_kernel")
_KERN_F3 = _MOD.get_function("flip_walk_f3_kernel")


def unpack_scheme_mod(flat: np.ndarray, r: int, nU: int, nV: int, nW: int, mod: int):
    U = np.zeros((r, nU), dtype=np.int64)
    V = np.zeros((r, nV), dtype=np.int64)
    W = np.zeros((r, nW), dtype=np.int64)
    if mod == 2:
        for q in range(r):
            ub, vb, wb = int(flat[3 * q]), int(flat[3 * q + 1]), int(flat[3 * q + 2])
            for i in range(nU): U[q, i] = (ub >> i) & 1
            for j in range(nV): V[q, j] = (vb >> j) & 1
            for k in range(nW): W[q, k] = (wb >> k) & 1
    else:
        for q in range(r):
            ulo, uhi = int(flat[6 * q + 0]), int(flat[6 * q + 1])
            vlo, vhi = int(flat[6 * q + 2]), int(flat[6 * q + 3])
            wlo, whi = int(flat[6 * q + 4]), int(flat[6 * q + 5])
            for i in range(nU): U[q, i] = ((ulo >> i) & 1) | (((uhi >> i) & 1) << 1)
            for j in range(nV): V[q, j] = ((vlo >> j) & 1) | (((vhi >> j) & 1) << 1)
            for k in range(nW): W[q, k] = ((wlo >> k) & 1) | (((whi >> k) & 1) << 1)
    return U, V, W


def verify_mod_scheme(flat: np.ndarray, r: int, T_dense: np.ndarray, mod: int) -> bool:
    nU, nV, nW = T_dense.shape
    U, V, W = unpack_scheme_mod(flat, r, nU, nV, nW, mod)
    E = np.einsum("qi,qj,qk->ijk", U, V, W) % mod
    T_m = ((T_dense % mod) + mod) % mod
    return bool(np.array_equal(E, T_m))


def try_hensel_lift_pool(pool_list: list[np.ndarray], r: int, T_dense: np.ndarray, mod: int, k_steps: int = 15, max_to_lift: int = 256):
    lib = ensure_hensel_dll()
    nU, nV, nW = T_dense.shape
    T_flat = np.ascontiguousarray(T_dense.reshape(-1), dtype=np.int64)
    U_out = np.zeros((r, nU, 2), dtype=np.int64)
    V_out = np.zeros((r, nV, 2), dtype=np.int64)
    W_out = np.zeros((r, nW, 2), dtype=np.int64)

    lifted_schemes = []
    for flat in pool_list[:max_to_lift]:
        U_m, V_m, W_m = unpack_scheme_mod(flat, r, nU, nV, nW, mod)
        U_c = np.ascontiguousarray(U_m.reshape(-1), dtype=np.int64)
        V_c = np.ascontiguousarray(V_m.reshape(-1), dtype=np.int64)
        W_c = np.ascontiguousarray(W_m.reshape(-1), dtype=np.int64)
        rc = lib.lift_and_reconstruct(
            int(mod),
            T_flat.ctypes.data_as(ctypes.POINTER(ctypes.c_int64)),
            U_c.ctypes.data_as(ctypes.POINTER(ctypes.c_int64)),
            V_c.ctypes.data_as(ctypes.POINTER(ctypes.c_int64)),
            W_c.ctypes.data_as(ctypes.POINTER(ctypes.c_int64)),
            int(r), int(nU), int(nV), int(nW), int(k_steps),
            U_out.ctypes.data_as(ctypes.POINTER(ctypes.c_int64)),
            V_out.ctypes.data_as(ctypes.POINTER(ctypes.c_int64)),
            W_out.ctypes.data_as(ctypes.POINTER(ctypes.c_int64)),
        )
        if rc == 1:
            if verify_exact_rational(U_out, V_out, W_out, T_dense):
                is_Z = bool(np.all(U_out[:, :, 1] == 1) and np.all(V_out[:, :, 1] == 1) and np.all(W_out[:, :, 1] == 1))
                lifted_schemes.append((U_out.copy(), V_out.copy(), W_out.copy(), is_Z))
    return lifted_schemes


def amplify_and_lift(
    seed_pool: list[np.ndarray],
    r: int,
    T_dense: np.ndarray,
    mod: int,
    n_walkers: int = 1536,
    diffuse_steps: int = 25_000,
    plus_lim: int = 5_000,
    k_steps: int = 16,
    max_to_lift: int = 512,
):
    """Diffuses even a single scheme at rank r into hundreds of distinct rank-r schemes on GPU, then Hensel-lifts."""
    words_per_term = 3 if mod == 2 else 6
    kern = _KERN_F2 if mod == 2 else _KERN_F3
    block = 8 if mod == 2 else 6
    n_walkers = ((n_walkers + block - 1) // block) * block
    grid = n_walkers // block

    pool_arr = np.stack(seed_pool, axis=0)
    d_pool = cp.asarray(pool_arr)
    d_out = cp.zeros((n_walkers, r * words_per_term), dtype=cp.uint64)
    d_ranks = cp.full((n_walkers,), r, dtype=cp.int32)
    seed_ctr = int(time.time_ns() & 0xFFFFFFFFFFFFFFFF)

    kern(
        (grid,), (block,),
        (d_pool, np.int32(len(seed_pool)), np.int32(r), np.int32(diffuse_steps),
         np.int32(plus_lim), np.int32(1), np.uint64(seed_ctr), d_out, d_ranks)
    )
    h_ranks = d_ranks.get()
    eq_idx = np.where(h_ranks == r)[0]
    lower_idx = np.where(h_ranks < r)[0]
    cands = list(seed_pool)
    if eq_idx.size > 0:
        h_out = d_out[eq_idx].get()
        for i in range(min(eq_idx.size, max_to_lift)):
            cands.append(h_out[i, : r * words_per_term].copy())
    lifted = try_hensel_lift_pool(cands, r, T_dense, mod, k_steps=k_steps, max_to_lift=max_to_lift)
    return lifted, int(h_ranks.min()) if lower_idx.size > 0 else r


def rational_to_f3_flat(U: np.ndarray, V: np.ndarray, W: np.ndarray) -> tuple[np.ndarray, int] | None:
    """Reduces an exact Q/Z scheme (whose denominators are coprime to 3) modulo 3 into packed B3 format."""
    if np.any(U[:, :, 1] % 3 == 0) or np.any(V[:, :, 1] % 3 == 0) or np.any(W[:, :, 1] % 3 == 0):
        return None
    r, nU, _ = U.shape
    _, nV, _ = V.shape
    _, nW, _ = W.shape

    def row_to_b3(arr_row, dim):
        lo, hi = 0, 0
        for idx in range(dim):
            num = int(arr_row[idx, 0]) % 3
            den = int(arr_row[idx, 1]) % 3
            c = (num * den) % 3  # since 1^-1 = 1 and 2^-1 = 2 mod 3!
            if c == 1:
                lo |= (1 << idx)
            elif c == 2:
                hi |= (1 << idx)
        return lo, hi

    terms = []
    for q in range(r):
        ulo, uhi = row_to_b3(U[q], nU)
        vlo, vhi = row_to_b3(V[q], nV)
        wlo, whi = row_to_b3(W[q], nW)
        if (ulo | uhi) and (vlo | vhi) and (wlo | whi):
            terms.append((ulo, uhi, vlo, vhi, wlo, whi))
    new_r = len(terms)
    flat = np.zeros(new_r * 6, dtype=np.uint64)
    for i, t in enumerate(terms):
        flat[6 * i : 6 * i + 6] = t
    return flat, new_r


def gpu_pool_search(
    op: str,
    n1: int,
    n2: int | None = None,
    n3: int | None = None,
    suffix: str = "",
    mod: int = 2,
    target_rank: int = 1,
    pool_size: int = 512,
    n_walkers: int = 2400,
    steps_per_launch: int = 100_000,
    plus_lim: int = 20_000,
    max_launches_per_rank: int = 20,
    lift_at_rank: int | None = None,
    initial_pool: list[np.ndarray] | None = None,
    initial_rank: int | None = None,
    verbose: bool = True,
):
    coo, nU, nV, nW, T_dense = build_tensor(op, n1, n2, n3, suffix=suffix)
    words_per_term = 3 if mod == 2 else 6

    if initial_pool is not None and initial_rank is not None:
        cur_r = initial_rank
        for cand in initial_pool[:4]:
            assert verify_mod_scheme(cand, cur_r, T_dense, mod), "Seed pool mod check failed!"
        pool = list(initial_pool[:pool_size])
    else:
        init_terms = trivial_decomposition(T_dense, mod)
        cur_r = len(init_terms)
        assert cur_r <= 125, f"Initial rank {cur_r} > 125!"
        init_flat = np.zeros(cur_r * words_per_term, dtype=np.uint64)
        if mod == 2:
            for i, (u, v, w) in enumerate(init_terms):
                init_flat[3 * i : 3 * i + 3] = [u, v, w]
        else:
            for i, ((ulo, uhi), (vlo, vhi), (wlo, whi)) in enumerate(init_terms):
                init_flat[6 * i : 6 * i + 6] = [ulo, uhi, vlo, vhi, wlo, whi]
        assert verify_mod_scheme(init_flat, cur_r, T_dense, mod)
        pool = [init_flat]

    best_pools = {cur_r: pool}

    kern = _KERN_F2 if mod == 2 else _KERN_F3
    block = 8 if mod == 2 else 6
    n_walkers = ((n_walkers + block - 1) // block) * block
    grid = n_walkers // block
    seed_ctr = int(time.time_ns() & 0xFFFFFFFFFFFFFFFF)

    if verbose:
        print(f"[{op}{suffix} {n1}x{n2 or n1}x{n3 or n1} F_{mod}] Dims=({nU},{nV},{nW}) nnz={len(coo)} init_rank={cur_r} -> target={target_rank}", flush=True)

    while cur_r > target_rank and len(pool) > 0:
        t0 = time.perf_counter()
        pool_arr = np.stack(pool, axis=0)
        d_pool = cp.asarray(pool_arr)
        d_out = cp.zeros((n_walkers, cur_r * words_per_term), dtype=cp.uint64)
        d_ranks = cp.full((n_walkers,), cur_r, dtype=cp.int32)

        next_by_rank: dict[int, list[np.ndarray]] = {}
        launches = 0
        tot_steps = 0

        while launches < max_launches_per_rank:
            launches += 1
            cur_steps = 2500 if launches == 1 else (15000 if launches == 2 else steps_per_launch)
            cur_plus = min(plus_lim, max(cur_steps // 2, 1000))
            tot_steps += n_walkers * cur_steps
            seed_ctr = (seed_ctr + 0x9E3779B97F4A7C15) & 0xFFFFFFFFFFFFFFFF
            kern(
                (grid,), (block,),
                (d_pool, np.int32(len(pool)), np.int32(cur_r), np.int32(cur_steps),
                 np.int32(cur_plus), np.int32(0), np.uint64(seed_ctr), d_out, d_ranks)
            )
            h_ranks = d_ranks.get()
            improved_idx = np.where(h_ranks < cur_r)[0]
            if improved_idx.size > 0:
                h_out = d_out[improved_idx].get()
                for local_i, wid in enumerate(improved_idx):
                    nr = int(h_ranks[wid])
                    cand = h_out[local_i, : nr * words_per_term].copy()
                    lst = next_by_rank.setdefault(nr, [])
                    if len(lst) < pool_size:
                        if len(lst) < 4:
                            if not verify_mod_scheme(cand, nr, T_dense, mod):
                                raise RuntimeError(f"GPU scheme verification failed at rank {nr}!")
                        lst.append(cand)
                min_nr = min(next_by_rank.keys())
                if len(next_by_rank[min_nr]) >= pool_size:
                    break

        dt = time.perf_counter() - t0
        tot_steps_b = tot_steps / 1e9
        if not next_by_rank:
            if verbose:
                print(f"  Rank {cur_r}: stalled ({launches}L, {tot_steps_b:.2f}B steps, {dt:.2f}s, {tot_steps_b/max(dt,1e-6):.2f}B/s)", flush=True)
            break

        chosen_r = (cur_r - 1) if (cur_r - 1 in next_by_rank and len(next_by_rank[cur_r - 1]) >= min(pool_size // 2, 32)) else min(next_by_rank.keys())
        for k_r, k_lst in next_by_rank.items():
            best_pools.setdefault(k_r, []).extend(k_lst)
            best_pools[k_r] = best_pools[k_r][:pool_size]

        cur_r = chosen_r
        pool = best_pools[cur_r]
        if verbose:
            extra = ""
            if lift_at_rank is not None and cur_r <= lift_at_rank:
                lifted, _ = amplify_and_lift(pool, cur_r, T_dense, mod, max_to_lift=256)
                n_z = sum(1 for x in lifted if x[3])
                extra = f" | Lifted(amp): {len(lifted)}/256 (Z={n_z}, Q={len(lifted)-n_z})"
            print(f"  -> Rank {cur_r} (pool={len(pool)}, {launches}L, {tot_steps_b:.2f}B steps, {dt:.2f}s = {tot_steps_b/max(dt,1e-6):.2f}B/s){extra}", flush=True)

    return min(best_pools.keys()), best_pools, T_dense
