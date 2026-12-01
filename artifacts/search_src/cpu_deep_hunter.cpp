// cpu_deep_hunter.cpp
// Intel Core i9-12900K (22-thread AVX2/L1-cache) Ultra-Deep Sequential Flip-Graph Engine.
// Complements RTX 3090's wide 2,400-walker search with 5,000,000-step deep trajectories per thread!

#include <cstdint>
#include <vector>
#include <thread>
#include <atomic>
#include <mutex>
#include <algorithm>
#include <intrin.h>

using U64 = std::uint64_t;
using U16 = std::uint16_t;

namespace {

inline U64 splitmix64(U64& state) {
    U64 z = (state += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

struct B3 { U64 lo, hi; };
inline bool b3_z(B3 x) { return (x.lo | x.hi) == 0ULL; }
inline bool b3_eq(B3 a, B3 b) { return a.lo == b.lo && a.hi == b.hi; }
inline B3 b3_neg(B3 x) { return {x.hi, x.lo}; }
inline B3 b3_add(B3 a, B3 b) {
    U64 u = (a.lo | b.lo) & (a.hi | b.hi);
    return {(a.lo ^ b.lo) ^ (a.hi & b.hi) ^ u, (a.hi ^ b.hi) ^ (a.lo & b.lo) ^ u};
}
inline B3 b3_sub(B3 a, B3 b) { return b3_add(a, b3_neg(b)); }
inline bool b3_nn(B3 x) {
    U64 nz = x.lo | x.hi;
    return (x.hi & (nz & (~nz + 1ULL))) != 0ULL;
}
inline int b3_cw(B3 a, B3 b) {
    if (b3_eq(a, b)) return 1;
    if (a.lo == b.hi && a.hi == b.lo) return -1;
    return 0;
}
inline void norm3(B3& u, B3& v, B3& w) {
    if (b3_nn(u)) { u = b3_neg(u); w = b3_neg(w); }
    if (b3_nn(v)) { v = b3_neg(v); w = b3_neg(w); }
}

constexpr int MAX_R = 127;
constexpr int MAX_FLIPS = 512;

void reduce_f3(B3* u, B3* v, B3* w, int& r) {
    auto del = [&](int idx) { --r; if (idx < r) { u[idx] = u[r]; v[idx] = v[r]; w[idx] = w[r]; } };
    for (int i = 0; i < r; ) {
        if (b3_z(u[i]) || b3_z(v[i]) || b3_z(w[i])) del(i);
        else { norm3(u[i], v[i], w[i]); ++i; }
    }
    bool ch = true;
    while (ch) {
        ch = false;
        for (int p = 0; p < r && !ch; ++p) {
            for (int q = p + 1; q < r; ++q) {
                int eu = b3_eq(u[p], u[q]), ev = b3_eq(v[p], v[q]), sw = b3_cw(w[p], w[q]);
                if (eu + ev + (sw != 0) >= 2) {
                    if (eu && ev)           { w[p] = b3_add(w[p], w[q]); del(q); if (b3_z(w[p])) del(p); else norm3(u[p], v[p], w[p]); }
                    else if (eu && sw != 0) { v[p] = (sw == 1) ? b3_add(v[p], v[q]) : b3_sub(v[p], v[q]); del(q); if (b3_z(v[p])) del(p); else norm3(u[p], v[p], w[p]); }
                    else                    { u[p] = (sw == 1) ? b3_add(u[p], u[q]) : b3_sub(u[p], u[q]); del(q); if (b3_z(u[p])) del(p); else norm3(u[p], v[p], w[p]); }
                    ch = true; break;
                }
            }
        }
    }
}

int rebuild_f3(const B3* u, const B3* v, const B3* w, int r, U16* flips) {
    int nf = 0;
    for (int p = 0; p < r; ++p) {
        for (int q = p + 1; q < r; ++q) {
            if (b3_eq(u[p], u[q]))      { if (nf < MAX_FLIPS) flips[nf++] = (U16)((0 << 14) | (p << 7) | q); }
            else if (b3_eq(v[p], v[q])) { if (nf < MAX_FLIPS) flips[nf++] = (U16)((1 << 14) | (p << 7) | q); }
            else if (b3_cw(w[p], w[q])) { if (nf < MAX_FLIPS) flips[nf++] = (U16)((2 << 14) | (p << 7) | q); }
        }
    }
    return nf;
}

void reduce_f2(U64* u, U64* v, U64* w, int& r) {
    auto del = [&](int idx) { --r; if (idx < r) { u[idx] = u[r]; v[idx] = v[r]; w[idx] = w[r]; } };
    bool ch = true;
    while (ch) {
        ch = false;
        for (int p = 0; p < r && !ch; ++p) {
            if (!u[p] || !v[p] || !w[p]) { del(p); ch = true; break; }
            for (int q = p + 1; q < r; ++q) {
                int eu = (u[p] == u[q]), ev = (v[p] == v[q]), ew = (w[p] == w[q]);
                if (eu + ev + ew >= 2) {
                    if (eu && ev)      { w[p] ^= w[q]; del(q); if (!w[p]) del(p); }
                    else if (eu && ew) { v[p] ^= v[q]; del(q); if (!v[p]) del(p); }
                    else               { u[p] ^= u[q]; del(q); if (!u[p]) del(p); }
                    ch = true; break;
                }
            }
        }
    }
}

int rebuild_f2(const U64* u, const U64* v, const U64* w, int r, U16* flips) {
    int nf = 0;
    for (int p = 0; p < r; ++p) {
        for (int q = p + 1; q < r; ++q) {
            if (u[p] == u[q])      { if (nf < MAX_FLIPS) flips[nf++] = (U16)((0 << 14) | (p << 7) | q); }
            else if (v[p] == v[q]) { if (nf < MAX_FLIPS) flips[nf++] = (U16)((1 << 14) | (p << 7) | q); }
            else if (w[p] == w[q]) { if (nf < MAX_FLIPS) flips[nf++] = (U16)((2 << 14) | (p << 7) | q); }
        }
    }
    return nf;
}

} // namespace

extern "C" __declspec(dllexport)
int cpu_deep_walk_batch(
    int mod_p,
    const U64* pool_in,
    int pool_count,
    int start_r,
    int n_threads,
    long long steps_per_thread,
    int plus_lim,
    U64 base_seed,
    U64* out_schemes,
    int* out_ranks,
    long long* total_steps_done)
{
    std::atomic<long long> tot_steps{0};
    std::atomic<bool> found_any{false};
    std::vector<std::thread> workers;
    workers.reserve(n_threads);

    for (int tid = 0; tid < n_threads; ++tid) {
        workers.emplace_back([&, tid]() {
            U64 rng = base_seed ^ ((U64)(tid + 1) * 0x9e3779b97f4a7c15ULL);
            splitmix64(rng);
            int src_idx = (int)(splitmix64(rng) % (U64)pool_count);

            if (mod_p == 2) {
                U64 u[MAX_R], v[MAX_R], w[MAX_R];
                U16 flips[MAX_FLIPS];
                const U64* src = pool_in + (size_t)src_idx * start_r * 3;
                int r = start_r;
                for (int i = 0; i < r; ++i) { u[i] = src[3 * i]; v[i] = src[3 * i + 1]; w[i] = src[3 * i + 2]; }
                reduce_f2(u, v, w, r);
                int nf = rebuild_f2(u, v, w, r, flips);
                int since_ev = 0;
                const int r_cap = std::min(start_r + 2, MAX_R);
                long long s = 0;
                for (; s < steps_per_thread && r >= start_r; ++s) {
                    if ((s & 65535LL) == 0 && found_any.load(std::memory_order_relaxed)) break;
                    if ((nf == 0 || since_ev >= plus_lim) && r < r_cap && r >= 2) {
                        U64 rnd = splitmix64(rng);
                        int i1 = (int)(rnd % (U64)r);
                        int i2 = (int)((rnd >> 16) % (U64)(r - 1));
                        if (i2 >= i1) ++i2;
                        int var = (int)((rnd >> 32) % 3ULL);
                        U64 u1 = u[i1], v1 = v[i1], w1 = w[i1], u2 = u[i2], v2 = v[i2], w2 = w[i2];
                        if (var == 0)      { u[i1] = u1 ^ u2; u[i2] = u2; w[i2] = w2 ^ w1; u[r] = u2; v[r] = v2 ^ v1; w[r] = w1; }
                        else if (var == 1) { v[i1] = v1 ^ v2; u[i2] = u2 ^ u1; u[r] = u1; v[r] = v2; w[r] = w2 ^ w1; }
                        else               { w[i1] = w1 ^ w2; v[i2] = v2 ^ v1; u[r] = u2 ^ u1; v[r] = v1; w[r] = w2; }
                        ++r; reduce_f2(u, v, w, r); nf = rebuild_f2(u, v, w, r, flips); since_ev = 0; continue;
                    }
                    if (nf == 0) break;
                    U64 rnd = splitmix64(rng);
                    U16 code = flips[(int)(rnd % (U64)nf)];
                    int mode = (code >> 14) & 3, j1 = (code >> 7) & 127, j2 = code & 127;
                    if (rnd & (1ULL << 20)) std::swap(j1, j2);
                    int m1 = (mode == 0) ? 1 : ((mode == 1) ? 2 : 0);
                    int m2 = (mode == 0) ? 2 : ((mode == 1) ? 0 : 1);
                    if (rnd & (1ULL << 21)) std::swap(m1, m2);
                    if (m1 == 0) u[j1] ^= u[j2]; else if (m1 == 1) v[j1] ^= v[j2]; else w[j1] ^= w[j2];
                    if (m2 == 0) u[j2] ^= u[j1]; else if (m2 == 1) v[j2] ^= v[j1]; else w[j2] ^= w[j1];
                    ++since_ev;
                    int pr = r;
                    bool nf_flag = (!u[j1] || !v[j1] || !w[j1] || !u[j2] || !v[j2] || !w[j2]);
                    if (!nf_flag) {
                        for (int k = 0; k < r; ++k) {
                            if (k != j1 && ((u[j1] == u[k]) + (v[j1] == v[k]) + (w[j1] == w[k]) >= 2)) { nf_flag = true; break; }
                            if (k != j2 && k != j1 && ((u[j2] == u[k]) + (v[j2] == v[k]) + (w[j2] == w[k]) >= 2)) { nf_flag = true; break; }
                        }
                    }
                    if (nf_flag) {
                        reduce_f2(u, v, w, r); nf = rebuild_f2(u, v, w, r, flips);
                        if (r < pr) since_ev = 0;
                    } else {
                        int wp = 0;
                        for (int t = 0; t < nf; ++t) {
                            U16 c = flips[t]; int p = (c >> 7) & 127, q = c & 127;
                            if (p != j1 && q != j1 && p != j2 && q != j2) flips[wp++] = c;
                        }
                        nf = wp;
                        for (int k = 0; k < r; ++k) {
                            if (k != j1 && k != j2) {
                                int a = std::min(j1, k), b = std::max(j1, k);
                                if (u[j1] == u[k])      { if (nf < MAX_FLIPS) flips[nf++] = (U16)((0 << 14) | (a << 7) | b); }
                                else if (v[j1] == v[k]) { if (nf < MAX_FLIPS) flips[nf++] = (U16)((1 << 14) | (a << 7) | b); }
                                else if (w[j1] == w[k]) { if (nf < MAX_FLIPS) flips[nf++] = (U16)((2 << 14) | (a << 7) | b); }
                                int a2 = std::min(j2, k), b2 = std::max(j2, k);
                                if (u[j2] == u[k])      { if (nf < MAX_FLIPS) flips[nf++] = (U16)((0 << 14) | (a2 << 7) | b2); }
                                else if (v[j2] == v[k]) { if (nf < MAX_FLIPS) flips[nf++] = (U16)((1 << 14) | (a2 << 7) | b2); }
                                else if (w[j2] == w[k]) { if (nf < MAX_FLIPS) flips[nf++] = (U16)((2 << 14) | (a2 << 7) | b2); }
                            }
                        }
                        int a12 = std::min(j1, j2), b12 = std::max(j1, j2);
                        if (u[j1] == u[j2])      { if (nf < MAX_FLIPS) flips[nf++] = (U16)((0 << 14) | (a12 << 7) | b12); }
                        else if (v[j1] == v[j2]) { if (nf < MAX_FLIPS) flips[nf++] = (U16)((1 << 14) | (a12 << 7) | b12); }
                        else if (w[j1] == w[j2]) { if (nf < MAX_FLIPS) flips[nf++] = (U16)((2 << 14) | (a12 << 7) | b12); }
                    }
                }
                tot_steps.fetch_add(s, std::memory_order_relaxed);
                out_ranks[tid] = r;
                if (r < start_r) {
                    found_any.store(true, std::memory_order_relaxed);
                    U64* dst = out_schemes + (size_t)tid * start_r * 3;
                    for (int i = 0; i < r; ++i) { dst[3 * i] = u[i]; dst[3 * i + 1] = v[i]; dst[3 * i + 2] = w[i]; }
                }
            } else {
                B3 u[MAX_R], v[MAX_R], w[MAX_R];
                U16 flips[MAX_FLIPS];
                const U64* src = pool_in + (size_t)src_idx * start_r * 6;
                int r = start_r;
                for (int i = 0; i < r; ++i) {
                    u[i] = {src[6 * i], src[6 * i + 1]};
                    v[i] = {src[6 * i + 2], src[6 * i + 3]};
                    w[i] = {src[6 * i + 4], src[6 * i + 5]};
                }
                reduce_f3(u, v, w, r);
                int nf = rebuild_f3(u, v, w, r, flips);
                int since_ev = 0;
                const int r_cap = std::min(start_r + 2, MAX_R);
                long long s = 0;
                for (; s < steps_per_thread && r >= start_r; ++s) {
                    if ((s & 65535LL) == 0 && found_any.load(std::memory_order_relaxed)) break;
                    if ((nf == 0 || since_ev >= plus_lim) && r < r_cap && r >= 2) {
                        U64 rnd = splitmix64(rng);
                        int i1 = (int)(rnd % (U64)r);
                        int i2 = (int)((rnd >> 16) % (U64)(r - 1));
                        if (i2 >= i1) ++i2;
                        int var = (int)((rnd >> 32) % 3ULL);
                        bool na = (rnd & (1ULL << 40)) != 0ULL;
                        B3 u1 = u[i1], v1 = v[i1], w1 = w[i1], u2 = u[i2], v2 = v[i2], w2 = w[i2];
                        if (var == 0)      { u[i1] = na ? b3_sub(u1, u2) : b3_add(u1, u2); u[i2] = u2; w[i2] = na ? b3_add(w2, w1) : b3_sub(w2, w1); u[r] = na ? b3_neg(u2) : u2; v[r] = b3_sub(v2, v1); w[r] = w1; }
                        else if (var == 1) { v[i1] = na ? b3_sub(v1, v2) : b3_add(v1, v2); u[i2] = na ? b3_add(u2, u1) : b3_sub(u2, u1); u[r] = u1; v[r] = na ? b3_neg(v2) : v2; w[r] = b3_sub(w2, w1); }
                        else               { w[i1] = na ? b3_sub(w1, w2) : b3_add(w1, w2); v[i2] = na ? b3_add(v2, v1) : b3_sub(v2, v1); u[r] = b3_sub(u2, u1); v[r] = v1; w[r] = na ? b3_neg(w2) : w2; }
                        ++r; reduce_f3(u, v, w, r); nf = rebuild_f3(u, v, w, r, flips); since_ev = 0; continue;
                    }
                    if (nf == 0) break;
                    U64 rnd = splitmix64(rng);
                    U16 code = flips[(int)(rnd % (U64)nf)];
                    int mode = (code >> 14) & 3, j1 = (code >> 7) & 127, j2 = code & 127;
                    if (rnd & (1ULL << 20)) std::swap(j1, j2);
                    int m1 = (mode == 0) ? 1 : ((mode == 1) ? 2 : 0);
                    int m2 = (mode == 0) ? 2 : ((mode == 1) ? 0 : 1);
                    if (rnd & (1ULL << 21)) std::swap(m1, m2);
                    int alpha = (rnd & (1ULL << 22)) ? -1 : 1;
                    int sg = (mode == 2) ? b3_cw(w[j1], w[j2]) : 1;
                    B3* a1 = (m1 == 0) ? u : ((m1 == 1) ? v : w);
                    B3* a2 = (m2 == 0) ? u : ((m2 == 1) ? v : w);
                    a1[j1] = (alpha == 1) ? b3_sub(a1[j1], a1[j2]) : b3_add(a1[j1], a1[j2]);
                    a2[j2] = (alpha * sg == 1) ? b3_add(a2[j2], a2[j1]) : b3_sub(a2[j2], a2[j1]);
                    ++since_ev;
                    int pr = r;
                    bool nf_flag = b3_z(u[j1]) || b3_z(v[j1]) || b3_z(w[j1]) || b3_z(u[j2]) || b3_z(v[j2]) || b3_z(w[j2]);
                    if (!nf_flag) {
                        norm3(u[j1], v[j1], w[j1]); norm3(u[j2], v[j2], w[j2]);
                        for (int k = 0; k < r; ++k) {
                            if (k != j1 && (b3_eq(u[j1], u[k]) + b3_eq(v[j1], v[k]) + (b3_cw(w[j1], w[k]) != 0) >= 2)) { nf_flag = true; break; }
                            if (k != j2 && k != j1 && (b3_eq(u[j2], u[k]) + b3_eq(v[j2], v[k]) + (b3_cw(w[j2], w[k]) != 0) >= 2)) { nf_flag = true; break; }
                        }
                    }
                    if (nf_flag) {
                        reduce_f3(u, v, w, r); nf = rebuild_f3(u, v, w, r, flips);
                        if (r < pr) since_ev = 0;
                    } else {
                        int wp = 0;
                        for (int t = 0; t < nf; ++t) {
                            U16 c = flips[t]; int p = (c >> 7) & 127, q = c & 127;
                            if (p != j1 && q != j1 && p != j2 && q != j2) flips[wp++] = c;
                        }
                        nf = wp;
                        for (int k = 0; k < r; ++k) {
                            if (k != j1 && k != j2) {
                                int a = std::min(j1, k), b = std::max(j1, k);
                                if (b3_eq(u[j1], u[k]))      { if (nf < MAX_FLIPS) flips[nf++] = (U16)((0 << 14) | (a << 7) | b); }
                                else if (b3_eq(v[j1], v[k])) { if (nf < MAX_FLIPS) flips[nf++] = (U16)((1 << 14) | (a << 7) | b); }
                                else if (b3_cw(w[j1], w[k])) { if (nf < MAX_FLIPS) flips[nf++] = (U16)((2 << 14) | (a << 7) | b); }
                                int a2 = std::min(j2, k), b2 = std::max(j2, k);
                                if (b3_eq(u[j2], u[k]))      { if (nf < MAX_FLIPS) flips[nf++] = (U16)((0 << 14) | (a2 << 7) | b2); }
                                else if (b3_eq(v[j2], v[k])) { if (nf < MAX_FLIPS) flips[nf++] = (U16)((1 << 14) | (a2 << 7) | b2); }
                                else if (b3_cw(w[j2], w[k])) { if (nf < MAX_FLIPS) flips[nf++] = (U16)((2 << 14) | (a2 << 7) | b2); }
                            }
                        }
                        int a12 = std::min(j1, j2), b12 = std::max(j1, j2);
                        if (b3_eq(u[j1], u[j2]))      { if (nf < MAX_FLIPS) flips[nf++] = (U16)((0 << 14) | (a12 << 7) | b12); }
                        else if (b3_eq(v[j1], v[j2])) { if (nf < MAX_FLIPS) flips[nf++] = (U16)((1 << 14) | (a12 << 7) | b12); }
                        else if (b3_cw(w[j1], w[j2])) { if (nf < MAX_FLIPS) flips[nf++] = (U16)((2 << 14) | (a12 << 7) | b12); }
                    }
                }
                tot_steps.fetch_add(s, std::memory_order_relaxed);
                out_ranks[tid] = r;
                if (r < start_r) {
                    found_any.store(true, std::memory_order_relaxed);
                    U64* dst = out_schemes + (size_t)tid * start_r * 6;
                    for (int i = 0; i < r; ++i) {
                        dst[6 * i] = u[i].lo; dst[6 * i + 1] = u[i].hi;
                        dst[6 * i + 2] = v[i].lo; dst[6 * i + 3] = v[i].hi;
                        dst[6 * i + 4] = w[i].lo; dst[6 * i + 5] = w[i].hi;
                    }
                }
            }
        });
    }

    for (auto& th : workers) th.join();
    *total_steps_done = tot_steps.load();
    return found_any.load() ? 1 : 0;
}
