"""
Fast-Triage Mathematical & Computational Scout for:
  solveall:goodness-of-fit-test-for-the-husler-reiss-domain-of-attraction

Verifies numerically and analytically:
  1. Asymmetric Pythagorean Tawn copula C_1:
       L_1(x, y) = (3/4)*y + sqrt(x^2 + (y/4)^2)
     has strictly positive C^inf density on (0,1)^2 and Pickands function
       A_1(t) = (3/4)*(1-t) + sqrt(t^2 + ((1-t)/4)^2),
     satisfying the elementary algebraic lower bound
       A_1(3/4) - A_1(1/4) = (sqrt(145) - 11)/16 > 1/16 = 0.0625,
     whereas EVERY bivariate Husler-Reiss Pickands function A_lam (lam in [0, inf])
     is symmetric: A_lam(t) = A_lam(1-t). Hence every mixture
       A^{(k)} = (1 - W_k) A_{lam0} + W_k A_1  (W_k = 2^{1-k} > 0)
     satisfies inf_{lam in [0, inf]} ||A^{(k)} - A_lam||_inf >= W_k * (sqrt(145)-11)/32 > W_k / 32 > 0!
  2. Exact 2-block ordinal sum C^{(delta)} copula properties and TV convergence
     d_TV(C^{(delta)}, C_1) -> 0 as delta -> 0+.
  3. Explicit single fixed null distribution C*_slow in D(G_{Gamma_0}) subset H_0:
       C*_slow = sum_{m=1}^inf [1/(m(m+1))] * C^{(10^{-2^m})}
     exact finite-threshold bias vs k_n^{-1/2}, showing sqrt(k_n) * bias -> +infinity
     (catastrophic Type I error breakdown of every sqrt(k_n)-scaled GoF test).
  4. Monte Carlo verification comparing a standard sqrt(k_n)-scaled CvM test
     against our unscaled countable-threshold test (Theorem 3) on C_0 (H_0),
     C*_slow (H_0), and C_1 (H_1^*).
  5. Oscillating infinite ordinal sum F_osc in H_1 = D_HR^c (Theorem 2 witness):
     exact persistent oscillation of s^{-1} P(V_1 > 1-s or V_2 > 1-s) between 1.000
     and 2*(1 - 2^{-2*Phi(1/sqrt(2))}) ~= 1.3029.
"""

import time
import numpy as np
from scipy.stats import norm
from scipy.optimize import minimize_scalar

t0 = time.perf_counter()

# ---------------------------------------------------------------------------
# 1. Husler-Reiss vs Asymmetric Tawn (psi=1/4, theta=2) Pickands separation
# ---------------------------------------------------------------------------
def A_hr(t, lam):
    """Bivariate Husler-Reiss Pickands dependence function (Gamma_12 = 4 * lam^2)."""
    t = np.asarray(t, dtype=float)
    if lam <= 0.0:
        return np.maximum(t, 1.0 - t)
    if np.isinf(lam):
        return np.ones_like(t)
    out = np.empty_like(t)
    mask = (t > 0.0) & (t < 1.0)
    tm = t[mask]
    log_ratio = np.log(tm / (1.0 - tm))
    u = lam + log_ratio / (2.0 * lam)
    v = lam - log_ratio / (2.0 * lam)
    out[mask] = tm * norm.cdf(u) + (1.0 - tm) * norm.cdf(v)
    out[~mask] = 1.0
    return out


def A_tawn(t):
    """Asymmetric Tawn Pickands function: A_1(t) = (3/4)(1-t) + sqrt(t^2 + ((1-t)/4)^2)."""
    t = np.asarray(t, dtype=float)
    return 0.75 * (1.0 - t) + np.sqrt(t ** 2 + (0.25 * (1.0 - t)) ** 2)


print("=" * 78)
print("SECTION 1: Symmetry-based separation of A^{(k)} from ALL Husler-Reiss laws")
print("=" * 78)

lam0 = 1.0 / np.sqrt(2.0)  # Gamma_12 = 2
diff_exact = (np.sqrt(145.0) - 11.0) / 16.0
diff_num = float(A_tawn(0.75) - A_tawn(0.25))
print(f"A_1(3/4) = {float(A_tawn(0.75)):.8f}, A_1(1/4) = {float(A_tawn(0.25)):.8f} (exact 7/8 = 0.875)")
print(f"A_1(3/4) - A_1(1/4) = {diff_num:.8f} (exact (sqrt(145)-11)/16 = {diff_exact:.8f} > 1/16 = 0.0625)")

t_grid = np.linspace(1e-4, 1.0 - 1e-4, 2001)
A0_grid = A_hr(t_grid, lam0)
A1_grid = A_tawn(t_grid)

print("\nInf_{lam in [0, inf]} || A^{(k)} - A_lam ||_inf vs analytical lower bound W_k*(sqrt(145)-11)/32:")
for k in range(1, 7):
    Wk = 2.0 ** (1 - k)
    Ak = (1.0 - Wk) * A0_grid + Wk * A1_grid

    def dist_lam(lam):
        return float(np.max(np.abs(Ak - A_hr(t_grid, lam))))

    cand_lams = np.concatenate([[0.0], np.geomspace(1e-3, 20.0, 200), [np.inf]])
    dists = [dist_lam(l) for l in cand_lams]
    idx = int(np.argmin(dists))
    if 0 < idx < len(cand_lams) - 1:
        res = minimize_scalar(dist_lam, bounds=(cand_lams[idx - 1], cand_lams[idx + 1]), method="bounded")
        best_d, best_l = res.fun, res.x
    else:
        best_d, best_l = dists[idx], cand_lams[idx]
    lb = 0.5 * Wk * diff_exact
    print(f"  k={k}, W_k={Wk:.5f}: inf_lam ||A^(k)-A_lam||_inf = {best_d:.6f} "
          f"(lower bound = {lb:.6f}, best lam={best_l:.4f})")

# ---------------------------------------------------------------------------
# 2. Exact 2D copula densities c_1 (Tawn), c_0 (HR), and d_TV(C^(delta), C_1) -> 0
# ---------------------------------------------------------------------------
print("\n" + "=" * 78)
print("SECTION 2: Copula density normalization & d_TV(C^(delta), C_1) -> 0")
print("=" * 78)


def c_tawn(u1, u2):
    """Exact 2D asymmetric Tawn copula density on (0,1)^2 for L(x,y) = (3/4)y + sqrt(x^2 + (y/4)^2)."""
    x = -np.log(u1)
    y = -np.log(u2)
    r = np.sqrt(x * x + (0.25 * y) ** 2)
    L = 0.75 * y + r
    L_x = x / r
    L_y = 0.75 + (0.0625 * y) / r
    L_xy = -(0.0625 * x * y) / (r ** 3)
    return np.exp(-L) * (L_x * L_y - L_xy) / (u1 * u2)


def c_hr2(u1, u2, lam):
    """Exact 2D Husler-Reiss max-stable copula density on (0,1)^2."""
    x = -np.log(u1)
    y = -np.log(u2)
    log_xy = np.log(x / y)
    a = lam + log_xy / (2.0 * lam)
    b = lam - log_xy / (2.0 * lam)
    L = x * norm.cdf(a) + y * norm.cdf(b)
    L_x = norm.cdf(a)
    L_y = norm.cdf(b)
    L_xy = -norm.pdf(a) / (2.0 * lam * y)
    return np.exp(-L) * (L_x * L_y - L_xy) / (u1 * u2)


M_grid = 400
du = 1.0 / M_grid
pts = (np.arange(M_grid) + 0.5) * du
U1, U2 = np.meshgrid(pts, pts, indexing="ij")
int_c1 = np.sum(c_tawn(U1, U2)) * du * du
int_c0 = np.sum(c_hr2(U1, U2, lam0)) * du * du
print(f"Midpoint integral ({M_grid}x{M_grid}): c_1 (Tawn) = {int_c1:.6f}, c_0 (HR lam0) = {int_c0:.6f}")

c1_vals = c_tawn(U1, U2)
print("\nNumerical TV distance d_TV(C^(delta), C_1) as delta -> 0+:")
for delta in [0.2, 0.1, 0.05, 0.02, 0.01, 0.005]:
    c_del = np.zeros_like(U1)
    m1 = (U1 < 1.0 - delta) & (U2 < 1.0 - delta)
    m2 = (U1 > 1.0 - delta) & (U2 > 1.0 - delta)
    c_del[m1] = c_tawn(U1[m1] / (1.0 - delta), U2[m1] / (1.0 - delta)) / (1.0 - delta)
    c_del[m2] = c_hr2((U1[m2] - (1.0 - delta)) / delta, (U2[m2] - (1.0 - delta)) / delta, lam0) / delta
    tv = 0.5 * np.sum(np.abs(c_del - c1_vals)) * du * du
    print(f"  delta={delta:.4f}: d_TV(C^(delta), C_1) ~= {tv:.5f}")

# ---------------------------------------------------------------------------
# 3. Single fixed null C*_slow in D(G_{Gamma_0}) breaking ALL sqrt(k_n)-tests
# ---------------------------------------------------------------------------
print("\n" + "=" * 78)
print("SECTION 3: Exact finite-threshold bias of C*_slow in D(G_{Gamma_0}) subset H_0")
print("=" * 78)


def exact_ell_ordinal2(x1, x2, r, delta, lam):
    """Exact r * P_{C^(delta)}(V_1 > 1 - x1/r or V_2 > 1 - x2/r) for 2-block ordinal sum."""
    u1 = 1.0 - x1 / r
    u2 = 1.0 - x2 / r
    s = 1.0 - delta
    if u1 >= s and u2 >= s:
        w1 = np.clip((u1 - s) / delta, 1e-15, 1.0)
        w2 = np.clip((u2 - s) / delta, 1e-15, 1.0)
        lx, ly = -np.log(w1), -np.log(w2)
        if lx == 0.0 and ly == 0.0:
            c0_val = 1.0
        elif lx == 0.0:
            c0_val = w2
        elif ly == 0.0:
            c0_val = w1
        else:
            t = lx / (lx + ly)
            c0_val = np.exp(-(lx + ly) * float(A_hr(np.array([t]), lam)[0]))
        cdf = s + delta * c0_val
    elif u1 <= s and u2 <= s:
        w1 = np.clip(u1 / s, 1e-15, 1.0)
        w2 = np.clip(u2 / s, 1e-15, 1.0)
        lx, ly = -np.log(w1), -np.log(w2)
        c1_val = np.exp(-(0.75 * ly + np.sqrt(lx * lx + (0.25 * ly) ** 2)))
        cdf = s * c1_val
    else:
        cdf = min(u1, u2)
    return r * (1.0 - cdf)


def exact_A_slow(t_arr, r, M_terms=30):
    """
    Exact finite-threshold slice A_slow(t; r) = r * P(V_1 > 1 - t/r or V_2 > 1 - (1-t)/r)
    for C*_slow = sum_{m=1}^inf [1/(m(m+1))] * C^{(10^{-2^m})} in D(G_{Gamma_0}).
    """
    out = np.zeros_like(t_arr, dtype=float)
    for idx, t in enumerate(t_arr):
        val = 0.0
        u1, u2 = 1.0 - t / r, 1.0 - (1.0 - t) / r
        lx, ly = -np.log(u1), -np.log(u2)
        ell_c1 = r * (1.0 - np.exp(-(0.75 * ly + np.sqrt(lx * lx + (0.25 * ly) ** 2))))
        for m in range(1, M_terms + 1):
            w_m = 1.0 / (m * (m + 1))
            if 2 ** m > 300:
                delta_m = 0.0
            else:
                delta_m = 10.0 ** (-(2 ** m))
            if delta_m == 0.0 or delta_m < 1e-16 / r:
                val += w_m * ell_c1
            else:
                val += w_m * exact_ell_ordinal2(t, 1.0 - t, r, delta_m, lam0)
        val += (1.0 / (M_terms + 1)) * ell_c1
        out[idx] = val
    return out


t_eval = np.linspace(0.02, 0.98, 97)
print("C*_slow = sum_{m>=1} [1/(m(m+1))] C^{(10^{-2^m})} in D(G_{Gamma_0}), k_n=floor(sqrt(n)):")
print(f"{'n':>11} {'k_n':>8} {'r_n':>10} {'inf_lam||A-A_lam||':>20} {'k_n^{-1/2}':>12} {'sqrt(k_n)*bias':>16}")
for n in [10**3, 10**4, 10**5, 10**6, 10**7, 10**8, 10**10]:
    k_n = int(np.floor(np.sqrt(n)))
    r_n = n / k_n
    A_sl = exact_A_slow(t_eval, r_n, M_terms=20)
    res = minimize_scalar(lambda lam: float(np.max(np.abs(A_sl - A_hr(t_eval, lam)))),
                          bounds=(0.05, 5.0), method="bounded")
    bias = res.fun
    print(f"{n:11d} {k_n:8d} {r_n:10.1f} {bias:20.6e} {k_n**(-0.5):12.4e} {np.sqrt(k_n)*bias:16.3f}")

# ---------------------------------------------------------------------------
# 4. Monte Carlo demo: standard sqrt(k_n)-scaled CvM test vs unscaled test
# ---------------------------------------------------------------------------
print("\n" + "=" * 78)
print("SECTION 4: Monte Carlo comparison on C_0 (H_0), C*_slow (H_0), C_1 (H_1^*)")
print("=" * 78)

rng = np.random.default_rng(42)


def sample_tawn(n, rng):
    """Exact sampling of asymmetric Tawn copula C_1: V_1 = W_1, V_2 = max(W_2^4, U_0^{4/3})."""
    Z = rng.standard_normal(n)
    S = 0.5 / (Z * Z)  # positive 1/2-stable with Laplace exp(-sqrt(t))
    E1 = rng.exponential(1.0, n)
    E2 = rng.exponential(1.0, n)
    W1 = np.exp(-((E1 / S) ** 0.5))
    W2 = np.exp(-((E2 / S) ** 0.5))
    U0 = rng.uniform(0.0, 1.0, n)
    V1 = W1
    V2 = np.maximum(W2 ** 4, U0 ** (4.0 / 3.0))
    return np.column_stack([V1, V2])


def sample_hr2(n, lam, rng):
    """Exact sampling of 2D Husler-Reiss max-stable copula via conditional CDF inversion."""
    u1 = rng.uniform(1e-12, 1.0 - 1e-12, n)
    p = rng.uniform(1e-12, 1.0 - 1e-12, n)
    x = -np.log(u1)
    lo = np.full(n, -25.0)
    hi = np.full(n, 25.0)
    for _ in range(42):
        mid = 0.5 * (lo + hi)
        y = x * np.exp(mid)
        a = lam - mid / (2.0 * lam)
        b = lam + mid / (2.0 * lam)
        L = x * norm.cdf(a) + y * norm.cdf(b)
        H = np.exp(x - L) * norm.cdf(a)
        go_right = H > p
        lo = np.where(go_right, mid, lo)
        hi = np.where(go_right, hi, mid)
    u2 = np.exp(-x * np.exp(0.5 * (lo + hi)))
    return np.column_stack([u1, u2])


def sample_slow_null(n, lam, rng):
    """Exact sampling from C*_slow = sum_{m=1}^inf (1/(m(m+1))) C^{(10^{-2^m})} in D(G_{Gamma_0})."""
    M = np.floor(1.0 / rng.uniform(0.0, 1.0, n)).astype(int)
    deltas = np.where(M < 8, 10.0 ** (-(2 ** np.minimum(M, 7))), 0.0)
    branch_hr = rng.uniform(0.0, 1.0, n) < deltas
    out = np.empty((n, 2))
    n_hr = int(np.sum(branch_hr))
    n_t = n - n_hr
    if n_hr > 0:
        W0 = sample_hr2(n_hr, lam, rng)
        d0 = deltas[branch_hr, None]
        out[branch_hr] = (1.0 - d0) + d0 * W0
    if n_t > 0:
        W1 = sample_tawn(n_t, rng)
        d1 = deltas[~branch_hr, None]
        out[~branch_hr] = (1.0 - d1) * W1
    return out


# Sanity check samplers
S_t = sample_tawn(50000, rng)
emp_t = np.mean((S_t[:, 0] <= 0.5) & (S_t[:, 1] <= 0.5))
ex_t = np.exp(-(0.75 * np.log(2) + np.sqrt(np.log(2) ** 2 + (0.25 * np.log(2)) ** 2)))
print(f"Sampler check C_1(0.5,0.5): Tawn emp={emp_t:.4f} (exact {ex_t:.4f}); "
      f"margins E[V1]={np.mean(S_t[:,0]):.4f}, E[V2]={np.mean(S_t[:,1]):.4f}")

grid_t = np.linspace(0.05, 0.95, 19)
lam_lib = np.concatenate([[0.0], np.geomspace(0.05, 8.0, 160), [np.inf]])
A_lib = np.array([A_hr(grid_t, l) for l in lam_lib])


def compute_stats(X, k_n):
    """Rank-based T_inf, T_L2, and symmetry discrepancy |hat_A(3/4) - hat_A(1/4)|."""
    n = X.shape[0]
    r1 = np.argsort(np.argsort(X[:, 0])) + 1
    r2 = np.argsort(np.argsort(X[:, 1])) + 1
    exc = (r1 > n - k_n) | (r2 > n - k_n)
    e1 = n - r1[exc]
    e2 = n - r2[exc]
    thresh1 = np.floor(k_n * grid_t)[:, None]
    thresh2 = np.floor(k_n * (1.0 - grid_t))[:, None]
    hat_A = np.sum((e1[None, :] < thresh1) | (e2[None, :] < thresh2), axis=1) / float(k_n)
    diff = np.abs(A_lib - hat_A[None, :])
    T_inf = float(np.min(np.max(diff, axis=1)))
    T_l2 = float(np.sqrt(np.min(np.mean(diff ** 2, axis=1))))
    return T_inf, T_l2


# Use n=40000, k_n=1000 (r_n=40, k_n^{-1/2}=0.0316 < 0.045 Tawn distance!)
n_mc = 40000
k_mc = 1000
B_cal = 60
cvm_null = [np.sqrt(k_mc) * compute_stats(sample_hr2(n_mc, lam0, rng), k_mc)[1] for _ in range(B_cal)]
crit_95 = float(np.quantile(cvm_null, 0.95))
print(f"Calibrated sqrt(k_n)*T_L2 95% crit under pure HR C_0 (n={n_mc}, k={k_mc}, r_n={n_mc//k_mc}): {crit_95:.4f}")

alpha = 0.05
B_eval = 60
c_thresh = np.array([1.0 / (5.0 * m) for m in range(1, 21)])  # 0.2, 0.1, 0.0667, 0.05, 0.04, ...
w_thresh = np.array([2.0 ** (-m) for m in range(1, 21)])

for label, sampler in [
    ("Pure HR C_0 (in H_0)", lambda: sample_hr2(n_mc, lam0, rng)),
    ("Slow null C*_slow (in H_0!)", lambda: sample_slow_null(n_mc, lam0, rng)),
    ("Asym Tawn C_1 (in H_1^*)", lambda: sample_tawn(n_mc, rng)),
]:
    rej_cvm = 0
    psi_vals = []
    tinf_vals = []
    for _ in range(B_eval):
        X = sampler()
        t_inf, t_l2 = compute_stats(X, k_mc)
        tinf_vals.append(t_inf)
        if np.sqrt(k_mc) * t_l2 > crit_95:
            rej_cvm += 1
        psi = alpha + (1.0 - alpha) * float(np.sum(w_thresh[t_inf > c_thresh]))
        psi_vals.append(psi)
    print(f"  {label:30s}: mean T_inf={np.mean(tinf_vals):.4f} | "
          f"sqrt(k_n)-CvM rej={rej_cvm/B_eval:.2f} | unscaled psi_n mean={np.mean(psi_vals):.4f}")

# ---------------------------------------------------------------------------
# 5. Theorem 2 witness: Oscillating infinite ordinal sum F_osc in H_1 = D_HR^c
# ---------------------------------------------------------------------------
print("\n" + "=" * 78)
print("SECTION 5: Oscillating infinite ordinal sum F_osc in H_1 = D_HR^c")
print("=" * 78)

u_cuts = [0.0] + [1.0 - 10.0 ** (-(k * (k + 1)) // 2) for k in range(1, 7)]


def tail_ratio_F_osc(s):
    u = 1.0 - s
    for k in range(1, len(u_cuts)):
        if u_cuts[k - 1] <= u <= u_cuts[k]:
            width = u_cuts[k] - u_cuts[k - 1]
            w = (u - u_cuts[k - 1]) / width
            c0_diag = w ** (2.0 * norm.cdf(lam0))
            cdf = u_cuts[k - 1] + width * c0_diag
            return (1.0 - cdf) / s
    return np.nan


lim_high = 2.0 * (1.0 - 0.5 ** (2.0 * norm.cdf(lam0)))
print(f"Theoretical upper oscillation limit 2*(1 - 2^(-2*Phi(1/sqrt(2)))) = {lim_high:.6f}")
for k in range(1, 6):
    s_cut = 1.0 - u_cuts[k]
    s_mid = 0.5 * (1.0 - u_cuts[k - 1])
    print(f"  k={k}: at s_cut=1-u_k={s_cut:.1e} -> ratio={tail_ratio_F_osc(s_cut):.6f} | "
          f"at s_mid=0.5*(1-u_{{k-1}})={s_mid:.1e} -> ratio={tail_ratio_F_osc(s_mid):.6f}")

print(f"\nDone in {time.perf_counter() - t0:.2f}s.")
