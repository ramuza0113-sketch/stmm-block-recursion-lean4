// hensel_fast.cpp
// Self-contained fast Hensel lifter & rational reconstructor for F2 and F3 tensor decompositions.
// Compile with MSVC: cl /O2 /EHsc /LD hensel_fast.cpp /Fe:hensel_fast.dll

#include <cstdint>
#include <vector>
#include <cmath>
#include <numeric>
#include <algorithm>
#include <intrin.h>

using U8  = std::uint8_t;
using U64 = std::uint64_t;
using I64 = std::int64_t;

namespace {

// Fast bit-packed RREF solver over F2
struct RrefF2 {
    int rows = 0, cols = 0, words = 0;
    std::vector<U64> mat;
    std::vector<int> pivot_col; // size = rank
    std::vector<int> pivot_row_idx;
    // Track row operations via augmented transformation? Faster: store row ops or augment on the fly!
    // Wait: rows <= 64*64*64? No! For n=5: 25*25*25 = 15,625 rows, cols = 75*75 = 5,625 cols!
    // Storing explicit row-op history [(piv_r, target_r), ...] or solving via column-echelon / LU over F2:
    // Let's check! In Gaussian elimination, if we keep L factors (which rows were XORed by each pivot step),
    // Wait: even simpler! Transpose J^T? No, standard PA = LU over F2:
    // At step rank_r (pivot at row r, col c): we swap row `rank_r` and `r`, and for every row `i > rank_r`
    // (forward elimination ONLY below pivot, NOT full RREF!), if bit (i, c) is 1, we XOR row `rank_r` into row `i`
    // AND record that bit in a lower-triangular bitmask, OR simply store `elim_rows`!
    // Wait: how many nonzeros in `elim_rows`? At most rank * rows bits = same size as `mat` if bit-packed!
    int rank = 0;
    std::vector<int> swap_r;
    std::vector<U64> elim_bits; // rank * row_words: bit `i` set if pivot `p` was XORed into row `i`!
    int row_words = 0;

    void factorize(std::vector<U64>& A, int R, int C) {
        rows = R; cols = C;
        words = (C + 63) / 64;
        row_words = (R + 63) / 64;
        mat.swap(A);
        pivot_col.clear();
        swap_r.clear();
        elim_bits.clear();
        rank = 0;

        for (int c = 0; c < cols && rank < rows; ++c) {
            int cw = c >> 6;
            U64 cb = 1ULL << (c & 63);
            int piv = -1;
            for (int r = rank; r < rows; ++r) {
                if (mat[(size_t)r * words + cw] & cb) {
                    piv = r;
                    break;
                }
            }
            if (piv < 0) continue;

            swap_r.push_back(piv);
            if (piv != rank) {
                for (int w = cw; w < words; ++w) {
                    std::swap(mat[(size_t)rank * words + w], mat[(size_t)piv * words + w]);
                }
            }

            size_t eb_off = (size_t)rank * row_words;
            elim_bits.resize(eb_off + row_words, 0ULL);

            const U64* piv_ptr = &mat[(size_t)rank * words];
            for (int r = rank + 1; r < rows; ++r) {
                U64* r_ptr = &mat[(size_t)r * words];
                if (r_ptr[cw] & cb) {
                    elim_bits[eb_off + (r >> 6)] |= (1ULL << (r & 63));
                    for (int w = cw; w < words; ++w) {
                        r_ptr[w] ^= piv_ptr[w];
                    }
                }
            }
            pivot_col.push_back(c);
            ++rank;
        }
    }

    bool solve(std::vector<U8>& b, std::vector<U8>& x) const {
        // Apply forward swaps and eliminations to b
        for (int p = 0; p < rank; ++p) {
            int sr = swap_r[p];
            if (sr != p) std::swap(b[p], b[sr]);
            if (b[p]) {
                const U64* eb = &elim_bits[(size_t)p * row_words];
                for (int rw = (p + 1) >> 6; rw < row_words; ++rw) {
                    U64 m = eb[rw];
                    if (rw == ((p + 1) >> 6)) {
                        m &= (~0ULL << ((p + 1) & 63));
                    }
                    while (m) {
                        unsigned long bit_idx = 0;
                        // portable ctz
                        U64 lsb = m & (~m + 1ULL);
                        int r = (rw << 6) + (int)__popcnt64(lsb - 1ULL);
                        if (r < rows) b[r] ^= 1;
                        m ^= lsb;
                    }
                }
            }
        }
        // Check consistency on zero rows
        for (int r = rank; r < rows; ++r) {
            if (b[r] != 0) return false;
        }
        // Back-substitution (free variables = 0)
        std::fill(x.begin(), x.end(), 0);
        // Pack x into bits for fast dot product during back-substitution
        std::vector<U64> x_bits(words, 0ULL);
        for (int p = rank - 1; p >= 0; --p) {
            int c = pivot_col[p];
            int cw = c >> 6;
            const U64* row_ptr = &mat[(size_t)p * words];
            U64 parity = 0;
            for (int w = cw; w < words; ++w) {
                parity ^= __popcnt64(row_ptr[w] & x_bits[w]);
            }
            U8 val = b[p] ^ (U8)(parity & 1ULL);
            x[c] = val;
            if (val) x_bits[cw] |= (1ULL << (c & 63));
        }
        return true;
    }
};

// Fast 2-bit-packed LU solver over F3 (0=00, 1=01, 2=10)
struct RrefF3 {
    int rows = 0, cols = 0, words = 0, row_words = 0, rank = 0;
    std::vector<U64> lo, hi;
    std::vector<int> pivot_col;
    std::vector<int> swap_r;
    std::vector<U64> elim_lo, elim_hi; // stores factor f in {1, 2} subtracted from row r: b[r] = (b[r] - f*b[p]) mod 3

    static inline void row_sub_mul(U64* r_lo, U64* r_hi, const U64* p_lo, const U64* p_hi, int start_w, int end_w, int factor) {
        // Subtract factor * p from r in F3: if factor==1, add (-p) = (p_hi, p_lo); if factor==2, add (+p) = (p_lo, p_hi)
        const U64* b_lo = (factor == 1) ? p_hi : p_lo;
        const U64* b_hi = (factor == 1) ? p_lo : p_hi;
        for (int w = start_w; w < end_w; ++w) {
            U64 alo = r_lo[w], ahi = r_hi[w];
            U64 blo = b_lo[w], bhi = b_hi[w];
            U64 u = (alo | blo) & (ahi | bhi);
            r_lo[w] = (alo ^ blo) ^ (ahi & bhi) ^ u;
            r_hi[w] = (ahi ^ bhi) ^ (alo & blo) ^ u;
        }
    }

    void factorize(std::vector<U64>& A_lo, std::vector<U64>& A_hi, int R, int C) {
        rows = R; cols = C;
        words = (C + 63) / 64;
        row_words = (R + 63) / 64;
        lo.swap(A_lo);
        hi.swap(A_hi);
        pivot_col.clear();
        swap_r.clear();
        elim_lo.clear();
        elim_hi.clear();
        rank = 0;

        for (int c = 0; c < cols && rank < rows; ++c) {
            int cw = c >> 6;
            U64 cb = 1ULL << (c & 63);
            int piv = -1;
            for (int r = rank; r < rows; ++r) {
                size_t idx = (size_t)r * words + cw;
                if ((lo[idx] | hi[idx]) & cb) {
                    piv = r;
                    break;
                }
            }
            if (piv < 0) continue;

            swap_r.push_back(piv);
            if (piv != rank) {
                for (int w = cw; w < words; ++w) {
                    std::swap(lo[(size_t)rank * words + w], lo[(size_t)piv * words + w]);
                    std::swap(hi[(size_t)rank * words + w], hi[(size_t)piv * words + w]);
                }
            }

            // Normalize pivot entry to 1 if it is 2 (negate pivot row: swap lo and hi; record sign in swap_r? Or handle pivot_val!)
            bool piv_is_2 = (hi[(size_t)rank * words + cw] & cb) != 0;
            if (piv_is_2) {
                for (int w = cw; w < words; ++w) {
                    std::swap(lo[(size_t)rank * words + w], hi[(size_t)rank * words + w]);
                }
            }
            // Encode piv_is_2 in bit 30 of swap_r.back()
            if (piv_is_2) swap_r.back() |= (1 << 30);

            size_t eb_off = (size_t)rank * row_words;
            elim_lo.resize(eb_off + row_words, 0ULL);
            elim_hi.resize(eb_off + row_words, 0ULL);

            const U64* p_lo = &lo[(size_t)rank * words];
            const U64* p_hi = &hi[(size_t)rank * words];
            for (int r = rank + 1; r < rows; ++r) {
                size_t idx = (size_t)r * words + cw;
                int v = ((lo[idx] & cb) ? 1 : 0) | ((hi[idx] & cb) ? 2 : 0);
                if (v != 0) {
                    if (v == 1) elim_lo[eb_off + (r >> 6)] |= (1ULL << (r & 63));
                    else        elim_hi[eb_off + (r >> 6)] |= (1ULL << (r & 63));
                    row_sub_mul(&lo[(size_t)r * words], &hi[(size_t)r * words], p_lo, p_hi, cw, words, v);
                }
            }
            pivot_col.push_back(c);
            ++rank;
        }
    }

    bool solve(std::vector<U8>& b, std::vector<U8>& x) const {
        for (int p = 0; p < rank; ++p) {
            int raw = swap_r[p];
            bool piv_is_2 = (raw & (1 << 30)) != 0;
            int sr = raw & ((1 << 30) - 1);
            if (sr != p) std::swap(b[p], b[sr]);
            if (piv_is_2 && b[p] != 0) b[p] = (U8)(3 - b[p]);

            U8 bp = b[p];
            if (bp != 0) {
                const U64* elo = &elim_lo[(size_t)p * row_words];
                const U64* ehi = &elim_hi[(size_t)p * row_words];
                for (int rw = (p + 1) >> 6; rw < row_words; ++rw) {
                    U64 m1 = elo[rw], m2 = ehi[rw];
                    if (rw == ((p + 1) >> 6)) {
                        U64 mask = (~0ULL << ((p + 1) & 63));
                        m1 &= mask; m2 &= mask;
                    }
                    while (m1) {
                        U64 lsb = m1 & (~m1 + 1ULL);
                        int r = (rw << 6) + (int)__popcnt64(lsb - 1ULL);
                        if (r < rows) b[r] = (U8)((b[r] + 3 - bp) % 3);
                        m1 ^= lsb;
                    }
                    while (m2) {
                        U64 lsb = m2 & (~m2 + 1ULL);
                        int r = (rw << 6) + (int)__popcnt64(lsb - 1ULL);
                        if (r < rows) b[r] = (U8)((b[r] + bp) % 3); // -2*bp == +bp (mod 3)
                        m2 ^= lsb;
                    }
                }
            }
        }
        for (int r = rank; r < rows; ++r) {
            if (b[r] != 0) return false;
        }
        std::fill(x.begin(), x.end(), 0);
        std::vector<U64> xlo(words, 0ULL), xhi(words, 0ULL);
        for (int p = rank - 1; p >= 0; --p) {
            int c = pivot_col[p];
            int cw = c >> 6;
            const U64* rlo = &lo[(size_t)p * words];
            const U64* rhi = &hi[(size_t)p * words];
            I64 dot = 0;
            for (int w = cw; w < words; ++w) {
                U64 same = (rlo[w] & xlo[w]) | (rhi[w] & xhi[w]); // 1*1=1, 2*2=1
                U64 diff = (rlo[w] & xhi[w]) | (rhi[w] & xlo[w]); // 1*2=2, 2*1=2
                dot += (I64)__popcnt64(same) + 2LL * (I64)__popcnt64(diff);
            }
            U8 val = (U8)(((I64)b[p] - (dot % 3) + 3) % 3);
            x[c] = val;
            if (val == 1) xlo[cw] |= (1ULL << (c & 63));
            else if (val == 2) xhi[cw] |= (1ULL << (c & 63));
        }
        return true;
    }
};

inline void compute_tensor_mod(
    const std::vector<I64>& U, const std::vector<I64>& V, const std::vector<I64>& W,
    int r, int nU, int nV, int nW, I64 mod_val, std::vector<I64>& E)
{
    E.assign((size_t)nU * nV * nW, 0);
    for (int mu = 0; mu < r; ++mu) {
        for (int i = 0; i < nU; ++i) {
            I64 u = U[(size_t)mu * nU + i] % mod_val;
            if (!u) continue;
            for (int j = 0; j < nV; ++j) {
                I64 v = V[(size_t)mu * nV + j] % mod_val;
                if (!v) continue;
                I64 uv = (u * v) % mod_val;
                I64* e_row = &E[((size_t)i * nV + j) * nW];
                const I64* w_row = &W[(size_t)mu * nW];
                for (int k = 0; k < nW; ++k) {
                    I64 w = w_row[k];
                    if (w) e_row[k] = (e_row[k] + uv * w) % mod_val;
                }
            }
        }
    }
}

inline bool rat_recon(I64 a, I64 M, I64 bound, I64& num_out, I64& den_out) {
    a = ((a % M) + M) % M;
    if (a == 0) { num_out = 0; den_out = 1; return true; }
    if (a <= bound) { num_out = a; den_out = 1; return true; }
    if (M - a <= bound) { num_out = a - M; den_out = 1; return true; }

    I64 r0 = M, r1 = a;
    I64 t0 = 0, t1 = 1;
    while (r1 > bound) {
        I64 q = r0 / r1;
        I64 r2 = r0 - q * r1; r0 = r1; r1 = r2;
        I64 t2 = t0 - q * t1; t0 = t1; t1 = t2;
    }
    if (t1 == 0 || std::abs(t1) > bound) return false;
    if (t1 < 0) { r1 = -r1; t1 = -t1; }
    if (std::gcd(std::abs(r1), t1) != 1) return false;
    num_out = r1;
    den_out = t1;
    return true;
}

} // namespace

extern "C" __declspec(dllexport)
int lift_and_reconstruct(
    int mod_p,
    const I64* T0_ptr,
    const I64* U_in, const I64* V_in, const I64* W_in,
    int r, int nU, int nV, int nW, int k_steps,
    I64* U_out, I64* V_out, I64* W_out)
{
    const int t_size = nU * nV * nW;
    const int n_vars = r * (nU + nV + nW);
    std::vector<I64> U(U_in, U_in + (size_t)r * nU);
    std::vector<I64> V(V_in, V_in + (size_t)r * nV);
    std::vector<I64> W(W_in, W_in + (size_t)r * nW);
    std::vector<I64> E;

    compute_tensor_mod(U, V, W, r, nU, nV, nW, mod_p, E);
    for (int idx = 0; idx < t_size; ++idx) {
        I64 t_m = ((T0_ptr[idx] % mod_p) + mod_p) % mod_p;
        I64 e_m = ((E[idx] % mod_p) + mod_p) % mod_p;
        if (t_m != e_m) return -1; // invalid mod p input
    }

    int words = (n_vars + 63) / 64;
    int v_off = r * nU;
    int w_off = r * (nU + nV);

    RrefF2 solver2;
    RrefF3 solver3;

    if (mod_p == 2) {
        std::vector<U64> J((size_t)t_size * words, 0ULL);
        for (int i = 0; i < nU; ++i) {
            for (int j = 0; j < nV; ++j) {
                for (int k = 0; k < nW; ++k) {
                    int row = (i * nV + j) * nW + k;
                    U64* jrow = &J[(size_t)row * words];
                    for (int mu = 0; mu < r; ++mu) {
                        I64 u = U[(size_t)mu * nU + i] & 1;
                        I64 v = V[(size_t)mu * nV + j] & 1;
                        I64 w = W[(size_t)mu * nW + k] & 1;
                        if (v & w) { int c = i * r + mu; jrow[c >> 6] ^= (1ULL << (c & 63)); }
                        if (u & w) { int c = v_off + j * r + mu; jrow[c >> 6] ^= (1ULL << (c & 63)); }
                        if (u & v) { int c = w_off + k * r + mu; jrow[c >> 6] ^= (1ULL << (c & 63)); }
                    }
                }
            }
        }
        solver2.factorize(J, t_size, n_vars);
    } else if (mod_p == 3) {
        std::vector<U64> Jlo((size_t)t_size * words, 0ULL), Jhi((size_t)t_size * words, 0ULL);
        auto set_f3 = [&](int row, int col, I64 val) {
            val %= 3;
            if (val == 1) Jlo[(size_t)row * words + (col >> 6)] |= (1ULL << (col & 63));
            else if (val == 2) Jhi[(size_t)row * words + (col >> 6)] |= (1ULL << (col & 63));
        };
        for (int i = 0; i < nU; ++i) {
            for (int j = 0; j < nV; ++j) {
                for (int k = 0; k < nW; ++k) {
                    int row = (i * nV + j) * nW + k;
                    for (int mu = 0; mu < r; ++mu) {
                        I64 u = U[(size_t)mu * nU + i] % 3;
                        I64 v = V[(size_t)mu * nV + j] % 3;
                        I64 w = W[(size_t)mu * nW + k] % 3;
                        if (v && w) set_f3(row, i * r + mu, v * w);
                        if (u && w) set_f3(row, v_off + j * r + mu, u * w);
                        if (u && v) set_f3(row, w_off + k * r + mu, u * v);
                    }
                }
            }
        }
        solver3.factorize(Jlo, Jhi, t_size, n_vars);
    } else {
        return -2;
    }

    std::vector<U8> b(t_size), x(n_vars);
    I64 p_pow = mod_p; // p^1
    for (int step = 0; step < k_steps; ++step) {
        I64 mod_next = p_pow * mod_p; // p^(step+2)
        compute_tensor_mod(U, V, W, r, nU, nV, nW, mod_next, E);
        for (int idx = 0; idx < t_size; ++idx) {
            I64 diff = ((T0_ptr[idx] - E[idx]) % mod_next + mod_next) % mod_next;
            b[idx] = (U8)(diff / p_pow);
        }
        bool ok = (mod_p == 2) ? solver2.solve(b, x) : solver3.solve(b, x);
        if (!ok) return 0; // Obstruction at step

        for (int i = 0; i < nU; ++i)
            for (int mu = 0; mu < r; ++mu)
                U[(size_t)mu * nU + i] = (U[(size_t)mu * nU + i] + (I64)x[i * r + mu] * p_pow) % mod_next;
        for (int j = 0; j < nV; ++j)
            for (int mu = 0; mu < r; ++mu)
                V[(size_t)mu * nV + j] = (V[(size_t)mu * nV + j] + (I64)x[v_off + j * r + mu] * p_pow) % mod_next;
        for (int k = 0; k < nW; ++k)
            for (int mu = 0; mu < r; ++mu)
                W[(size_t)mu * nW + k] = (W[(size_t)mu * nW + k] + (I64)x[w_off + k * r + mu] * p_pow) % mod_next;

        p_pow = mod_next;
    }

    I64 bound = (I64)std::sqrt((double)p_pow / 2.0);
    for (size_t idx = 0; idx < U.size(); ++idx) {
        if (!rat_recon(U[idx], p_pow, bound, U_out[2 * idx], U_out[2 * idx + 1])) return 2; // lifted, recon failed
    }
    for (size_t idx = 0; idx < V.size(); ++idx) {
        if (!rat_recon(V[idx], p_pow, bound, V_out[2 * idx], V_out[2 * idx + 1])) return 2;
    }
    for (size_t idx = 0; idx < W.size(); ++idx) {
        if (!rat_recon(W[idx], p_pow, bound, W_out[2 * idx], W_out[2 * idx + 1])) return 2;
    }
    return 1; // Success!
}
