"""
Exact 3-way bilinear tensor generators & recursive call analyzers for
Structured Fast Matrix Multiplication (Level-3 BLAS & Masked Attention).
"""

from __future__ import annotations
import math
from fractions import Fraction
import numpy as np


def sym_pack(i: np.ndarray | int, j: np.ndarray | int, n: int):
    i2 = np.minimum(i, j)
    j2 = np.maximum(i, j)
    return (i2 * (2 * n - i2 - 1)) // 2 + j2


def skew_pack(i: np.ndarray | int, j: np.ndarray | int, n: int):
    i2 = np.minimum(i, j)
    j2 = np.maximum(i, j)
    return (i2 * (2 * n - i2 - 1)) // 2 + (j2 - i2 - 1)


def param_dim(struct: str, n_rows: int, n_cols: int) -> int:
    if struct == "g":
        return n_rows * n_cols
    assert n_rows == n_cols, f"Structure {struct} requires square operand"
    n = n_rows
    if struct in ("u", "l", "s", "w"):
        return n * (n + 1) // 2
    if struct == "k":
        return n * (n - 1) // 2
    raise ValueError(f"Unknown structure: {struct}")


def _left_policy(struct: str, I: np.ndarray, J: np.ndarray, n1: int, n2: int):
    if struct == "g":
        return I * n2 + J, np.ones_like(I, dtype=np.int8), np.ones_like(I, dtype=bool)
    assert n1 == n2
    if struct == "u":
        return sym_pack(I, J, n1), np.ones_like(I, dtype=np.int8), (J >= I)
    if struct == "l":
        return sym_pack(I, J, n1), np.ones_like(I, dtype=np.int8), (J <= I)
    if struct == "s":
        return sym_pack(I, J, n1), np.ones_like(I, dtype=np.int8), np.ones_like(I, dtype=bool)
    if struct == "k":
        p, q = np.minimum(I, J), np.maximum(I, J)
        return skew_pack(p, q, n1), np.where(I < J, 1, -1).astype(np.int8), (I != J)
    if struct == "w":
        p, q = np.minimum(I, J), np.maximum(I, J)
        return sym_pack(p, q, n1), np.where(I <= J, 1, -1).astype(np.int8), np.ones_like(I, dtype=bool)
    raise ValueError(f"Unknown left structure: {struct}")


def _right_policy(struct: str, J: np.ndarray, K: np.ndarray, n2: int, n3: int):
    if struct == "g":
        return J * n3 + K, np.ones_like(J, dtype=np.int8), np.ones_like(J, dtype=bool)
    assert n2 == n3
    n = n2
    if struct == "u":
        return sym_pack(J, K, n), np.ones_like(J, dtype=np.int8), (J <= K)
    if struct == "l":
        return sym_pack(J, K, n), np.ones_like(J, dtype=np.int8), (J >= K)
    if struct == "s":
        return sym_pack(J, K, n), np.ones_like(J, dtype=np.int8), np.ones_like(J, dtype=bool)
    if struct == "k":
        p, q = np.minimum(J, K), np.maximum(J, K)
        return skew_pack(p, q, n), np.where(J < K, 1, -1).astype(np.int8), (J != K)
    if struct == "w":
        p, q = np.minimum(J, K), np.maximum(J, K)
        return sym_pack(p, q, n), np.where(J <= K, 1, -1).astype(np.int8), np.ones_like(J, dtype=bool)
    raise ValueError(f"Unknown right structure: {struct}")


MUL_OPS = {
    "gg": ("g", "g", "general"),
    "gg_up": ("g", "g", "packed_upper"),   # Exact Causal Attention: Up(A @ B)
    "ug": ("u", "g", "general"),           # BLAS TRMM: U @ B
    "sg": ("s", "g", "general"),           # Scalar SYMM: S @ B
    "kg": ("k", "g", "general"),
    "wg": ("w", "g", "general"),
    "uu": ("u", "u", "packed_upper"),
    "us": ("u", "s", "general"),
    "uk": ("u", "k", "general"),
    "uw": ("u", "w", "general"),
    "ul": ("u", "l", "general"),
    "ss": ("s", "s", "general"),
    "sk": ("s", "k", "general"),
    "sw": ("s", "w", "general"),
    "kk": ("k", "k", "general"),
    "ww": ("w", "w", "general"),
}

T_OPS = {
    "gt": "g",   # BLAS SYRK: Up(A @ A^T)
    "ut": "u",   # Reverse Cholesky: Up(U @ U^T)
    "st": "s",
    "kt": "k",
    "wt": "w",
}


def build_tensor(op: str, n1: int, n2: int | None = None, n3: int | None = None, suffix: str = ""):
    """
    Returns (coo, nU, nV, nW, T_dense) where:
      coo: int64 array of shape (nnz, 4) -> [alpha, beta, gamma, val]
      T_dense: int64 array of shape (nU, nV, nW)
    suffix in {"", "a", "b", "c"} removes corner output entries C[0,0] and/or C[n1-1,n1-1].
    """
    if n2 is None:
        n2 = n1
    if n3 is None:
        n3 = n1

    if op in MUL_OPS:
        a_st, b_st, gamma_mode = MUL_OPS[op]
        nU = param_dim(a_st, n1, n2)
        nV = param_dim(b_st, n2, n3)
        nW = (n1 * (n1 + 1) // 2) if gamma_mode == "packed_upper" else (n1 * n3)

        I = np.repeat(np.arange(n1, dtype=np.int64), n2 * n3)
        J = np.tile(np.repeat(np.arange(n2, dtype=np.int64), n3), n1)
        K = np.tile(np.arange(n3, dtype=np.int64), n1 * n2)

        alpha, sL, mL = _left_policy(a_st, I, J, n1, n2)
        beta, sR, mR = _right_policy(b_st, J, K, n2, n3)
        mask = mL & mR
        if gamma_mode == "packed_upper":
            assert n1 == n3
            mask = mask & (I <= K)
            gamma = sym_pack(I, K, n1)
        else:
            gamma = I * n3 + K

        alpha, beta, gamma = alpha[mask], beta[mask], gamma[mask]
        val = (sL[mask] * sR[mask]).astype(np.int64)
    elif op in T_OPS:
        st = T_OPS[op]
        assert n1 == n3
        gamma_mode = "packed_upper"
        nU = param_dim(st, n1, n2)
        nV = nU
        nW = n1 * (n1 + 1) // 2

        iu, ku = np.triu_indices(n1)
        I = np.repeat(iu.astype(np.int64), n2)
        K = np.repeat(ku.astype(np.int64), n2)
        J = np.tile(np.arange(n2, dtype=np.int64), iu.size)

        alpha, sL, mL = _left_policy(st, I, J, n1, n2)
        beta, sR, mR = _left_policy(st, K, J, n1, n2)
        mask = mL & mR
        alpha, beta = alpha[mask], beta[mask]
        gamma = sym_pack(I[mask], K[mask], n1)
        val = (sL[mask] * sR[mask]).astype(np.int64)
    else:
        raise ValueError(f"Unknown op: {op}")

    if suffix:
        assert n1 == n3
        g_first = 0
        g_last = (n1 * (n1 + 1) // 2 - 1) if gamma_mode == "packed_upper" else (n1 * n1 - 1)
        keep = np.ones(alpha.size, dtype=bool)
        if suffix in ("a", "c"):
            keep &= (gamma != g_first)
        if suffix in ("b", "c"):
            keep &= (gamma != g_last)
        if suffix == "d":
            # Exclude ALL diagonal entries of packed_upper output (forcing k*n2 diagonal calls or k gg_up calls)
            diag_gammas = {int(sym_pack(t, t, n1)) for t in range(n1)}
            keep &= np.array([int(g) not in diag_gammas for g in gamma], dtype=bool)
        alpha, beta, gamma, val = alpha[keep], beta[keep], gamma[keep], val[keep]

    assert nU <= 64 and nV <= 64 and nW <= 64, f"Dims ({nU},{nV},{nW}) exceed 64-bit word"

    T_dense = np.zeros((nU, nV, nW), dtype=np.int64)
    for a, b, g, v in zip(alpha, beta, gamma, val):
        T_dense[a, b, g] += v

    nz_a, nz_b, nz_g = np.nonzero(T_dense)
    nz_v = T_dense[nz_a, nz_b, nz_g]
    coo = np.stack([nz_a, nz_b, nz_g, nz_v], axis=1).astype(np.int64)
    return coo, nU, nV, nW, T_dense


def trivial_decomposition(T_dense: np.ndarray, mod: int) -> list[tuple[int, int, int]]:
    """
    Generates a small initial decomposition over F_mod by grouping rank-1 fibres
    along whichever mode gives the fewest nonzero slices.
    Returns list of packed triples:
      for mod==2: (u_bits, v_bits, w_bits)
      for mod==3: ((u_lo, u_hi), (v_lo, v_hi), (w_lo, w_hi))
    """
    nU, nV, nW = T_dense.shape
    T_mod = ((T_dense % mod) + mod) % mod

    def pack_vec_f2(vec):
        bits = 0
        for idx, val in enumerate(vec):
            if int(val) & 1:
                bits |= (1 << idx)
        return bits

    def pack_vec_f3(vec):
        lo, hi = 0, 0
        for idx, val in enumerate(vec):
            c = int(val) % 3
            if c == 1:
                lo |= (1 << idx)
            elif c == 2:
                hi |= (1 << idx)
        return (lo, hi)

    pack_fn = pack_vec_f2 if mod == 2 else pack_vec_f3

    best_terms = None
    # Try grouping over (i, j) -> w vector, (i, k) -> v vector, (j, k) -> u vector
    for mode in range(3):
        terms = []
        if mode == 2:
            for i in range(nU):
                for j in range(nV):
                    vec = T_mod[i, j, :]
                    if np.any(vec):
                        u_v = np.zeros(nU, dtype=np.int64); u_v[i] = 1
                        v_v = np.zeros(nV, dtype=np.int64); v_v[j] = 1
                        terms.append((pack_fn(u_v), pack_fn(v_v), pack_fn(vec)))
        elif mode == 1:
            for i in range(nU):
                for k in range(nW):
                    vec = T_mod[i, :, k]
                    if np.any(vec):
                        u_v = np.zeros(nU, dtype=np.int64); u_v[i] = 1
                        w_v = np.zeros(nW, dtype=np.int64); w_v[k] = 1
                        terms.append((pack_fn(u_v), pack_fn(vec), pack_fn(w_v)))
        else:
            for j in range(nV):
                for k in range(nW):
                    vec = T_mod[:, j, k]
                    if np.any(vec):
                        v_v = np.zeros(nV, dtype=np.int64); v_v[j] = 1
                        w_v = np.zeros(nW, dtype=np.int64); w_v[k] = 1
                        terms.append((pack_fn(vec), pack_fn(v_v), pack_fn(w_v)))
        if best_terms is None or len(terms) < len(best_terms):
            best_terms = terms
    return best_terms


def verify_exact_rational(U: np.ndarray, V: np.ndarray, W: np.ndarray, T_dense: np.ndarray) -> bool:
    """
    Exact Fraction verification of U (r, nU, 2), V (r, nV, 2), W (r, nW, 2) against integer T_dense.
    """
    r, nU, _ = U.shape
    _, nV, _ = V.shape
    _, nW, _ = W.shape
    Uf = [[Fraction(int(U[q, i, 0]), int(U[q, i, 1])) for i in range(nU)] for q in range(r)]
    Vf = [[Fraction(int(V[q, j, 0]), int(V[q, j, 1])) for j in range(nV)] for q in range(r)]
    Wf = [[Fraction(int(W[q, k, 0]), int(W[q, k, 1])) for k in range(nW)] for q in range(r)]

    for i in range(nU):
        for j in range(nV):
            for k in range(nW):
                s = Fraction(0, 1)
                for q in range(r):
                    u_qi = Uf[q][i]
                    if u_qi:
                        v_qj = Vf[q][j]
                        if v_qj:
                            w_qk = Wf[q][k]
                            if w_qk:
                                s += u_qi * v_qj * w_qk
                if s != int(T_dense[i, j, k]):
                    return False
    return True


def analyze_block_recursion(op: str, n: int, U: np.ndarray, V: np.ndarray, W: np.ndarray, suffix: str = ""):
    """
    Rigorous non-commutative block recursion analyzer!
    Distinguishes:
      - gg_up: W supported only on diagonal outputs (i,i) -> true gg_up recursive call!
      - gt:
          * U_q == c * V_q (proportional!) -> true gt recursive call (Z Z^T)!
          * U_q != c * V_q, but W_q supported only on diagonal outputs (i,i) -> gg_up call!
      - ug: U_q supported only on diagonal blocks (i,i) -> true ug recursive call!
      - uu: U_q and V_q on diagonal -> uu call; one on diagonal -> ug call!
      - ul: U_q and V_q on diagonal -> ul call; one on diagonal -> ug call!
    """
    r = U.shape[0]
    omega = math.log2(7.0)

    def is_nz(arr_row):
        return [idx for idx in range(arr_row.shape[0]) if arr_row[idx, 0] != 0]

    if op == "gg_up":
        diag_w = {int(sym_pack(t, t, n)) for t in range(n)}
        q_up = 0
        for q in range(r):
            nz_w = is_nz(W[q])
            if nz_w and all(idx in diag_w for idx in nz_w):
                q_up += 1
        # Add corner recursive calls if suffix used (each excluded corner (0,0) or (n-1,n-1)
        # of Up(A @ B) requires n recursive gg_up calls: Up(sum_j A_{0,j} B_{j,0}) = sum_j Up(A_{0,j} B_{j,0})!)
        extra_corners = (1 if suffix in ("a", "b") else (2 if suffix == "c" else (n if suffix == "d" else 0)))
        total_r = r + extra_corners * n
        total_q_up = q_up + extra_corners * n
        gamma = (total_r - total_q_up) / (n ** omega - total_q_up)
        return {"total_r": total_r, "q_self": total_q_up, "gamma_strassen": gamma, "gamma_cubic": (total_r - total_q_up) / (n**3 - total_q_up)}

    if op == "gt":
        diag_w = {int(sym_pack(t, t, n)) for t in range(n)}
        q_gt = 0
        q_up = 0
        for q in range(r):
            # Check if U[q] and V[q] are exact scalar multiples of each other
            u_vec = [Fraction(int(U[q, i, 0]), int(U[q, i, 1])) for i in range(U.shape[1])]
            v_vec = [Fraction(int(V[q, i, 0]), int(V[q, i, 1])) for i in range(V.shape[1])]
            nz_u = [i for i, x in enumerate(u_vec) if x != 0]
            nz_v = [i for i, x in enumerate(v_vec) if x != 0]
            prop = False
            if nz_u and nz_u == nz_v:
                ratio = u_vec[nz_u[0]] / v_vec[nz_u[0]]
                if all(u_vec[i] == ratio * v_vec[i] for i in nz_u):
                    prop = True
            if prop:
                q_gt += 1
            else:
                nz_w = is_nz(W[q])
                if nz_w and all(idx in diag_w for idx in nz_w):
                    q_up += 1
        extra_corners = (1 if suffix in ("a", "b") else (2 if suffix == "c" else (n if suffix == "d" else 0)))
        total_r = r + extra_corners * n
        total_q_gt = q_gt + extra_corners * n
        return {
            "total_r": total_r,
            "q_gt": total_q_gt,
            "q_gg_up": q_up,
            "gamma_pure_gt": (total_r - total_q_gt) / (n ** omega - total_q_gt),
        }

    if op == "ug":
        diag_u = {int(sym_pack(t, t, n)) for t in range(n)}
        q_ug = 0
        for q in range(r):
            nz_u = is_nz(U[q])
            if nz_u and all(idx in diag_u for idx in nz_u):
                q_ug += 1
        gamma = (r - q_ug) / (n ** omega - q_ug)
        return {"total_r": r, "q_self": q_ug, "gamma_strassen": gamma}

    return {"total_r": r}
