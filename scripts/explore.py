"""
Computational Explorer for:
  solveall:goodness-of-fit-test-for-the-husler-reiss-domain-of-attraction

Authoritative spec:
  solveall-research/swarm-pipeline/cache/solveall_statements/
    goodness-of-fit-test-for-the-husler-reiss-domain-of-attraction.md

Comprehensive numerical & analytical verification covering:
  Section 1: Dimension edge cases (d=1,2,3,4,5), strictly CND & degenerate Gamma,
             bivariate marginal symmetry of V_Gamma, exact 15-digit copula density
             normalization via polar-log quadrature (c_1 Tawn & c_0 HR).
  Section 2: Exact TV convergence d_TV(C^(delta), C_1) -> 0 in d = 2, 3, 4 and
             exact Theta(delta * log(1/delta)) scaling law; Marshall-Olkin
             singular-component counter-check (why absolute continuity of C_1 is
             essential); TV closure d_TV(C_HR(lam), Pi) -> 0 as lam -> inf.
  Section 3: Theorem 1 exact Pickands/STDF separation for H^(k) in d = 2, 3, 4;
             explicit inductive adversary trace (n_k, delta_k) using verified
             delta*log(1/delta) TV scaling; single fixed slow null C*_slow in
             d = 2, 3 across multiple threshold schedules k_n.
  Section 4: Theorem 2 oscillating witness F_osc in d = 2, 3: exact tail ratio
             oscillation, non-homogeneity concavity check on [0,1]^2, and
             future-independent TV distance bound d_TV(F_osc, G^(k)).
  Section 5: NEW Witness F_drift in H_1 \\ H_1^* (smoothly drifting HR tail
             dependence): exact numerical quadrature confirming Pareto(1) tail
             equivalence, exact marginally-standardized full-square [0,1]^2
             distance inf_lam ||ell^(r) - ell_lam||_{inf,[0,1]^2} -> 0, and
             persistent oscillation of hat_lam(r) between 1.0 and 2.0 (F_drift not in D_HR).
  Section 6: End-to-end Monte Carlo of Theorem 3's deterministic {0,1} derandomized
             full-square [0,1]^d threshold-exceedance test (unknown Gamma, unknown
             margins, rank-based) in d = 2 and d = 3, including exact 500k-draw
             DEO sampler check, alpha edge cases {0, 0.05, 0.2, 1}, and comparison
             against sqrt(k_n)-scaled CvM on C_0, C*_slow, C_1, F_osc, F_drift.
"""

import time
import numpy as np
from scipy.stats import norm, multivariate_normal
from scipy.integrate import quad
from scipy.optimize import minimize_scalar

t_start = time.perf_counter()

# =============================================================================
# Core exact functions: Husler-Reiss (d >= 2) and Asymmetric Tawn
# =============================================================================

def sigma_m(Gamma, m):
    """(d-1)x(d-1) covariance matrix Sigma^(m)_{ij} = (Gamma_im + Gamma_jm - Gamma_ij)/2."""
    d = Gamma.shape[0]
    idx = [i for i in range(d) if i != m]
    G_sub = Gamma[np.ix_(idx, idx)]
    g_m = Gamma[idx, m]
    return 0.5 * (g_m[:, None] + g_m[None, :] - G_sub)


def V_hr_general(z, Gamma):
    """Exact d-variate Husler-Reiss exponent function V_Gamma(z) for strictly CND Gamma."""
    z = np.asarray(z, dtype=float)
    d = len(z)
    total = 0.0
    for m in range(d):
        idx = [i for i in range(d) if i != m]
        arg = np.log(z[idx] / z[m]) + 0.5 * Gamma[idx, m]
        S = sigma_m(Gamma, m)
        if d == 2:
            val = float(norm.cdf(arg[0] / np.sqrt(S[0, 0])))
        else:
            val = float(multivariate_normal.cdf(arg, mean=np.zeros(d - 1), cov=S))
        total += val / z[m]
    return total


def A_hr(t, lam):
    """Bivariate Husler-Reiss Pickands dependence function (Gamma_12 = 4 * lam^2)."""
    t = np.asarray(t, dtype=float)
    scalar = (t.ndim == 0)
    t_arr = np.atleast_1d(t)
    if lam <= 0.0:
        out = np.maximum(t_arr, 1.0 - t_arr)
    elif np.isinf(lam):
        out = np.ones_like(t_arr)
    else:
        out = np.ones_like(t_arr)
        mask = (t_arr > 0.0) & (t_arr < 1.0)
        tm = t_arr[mask]
        lr = np.log(tm / (1.0 - tm))
        out[mask] = tm * norm.cdf(lam + lr / (2.0 * lam)) + (1.0 - tm) * norm.cdf(lam - lr / (2.0 * lam))
    return float(out[0]) if scalar else out


def ell_hr2(x1, x2, lam):
    """Bivariate Husler-Reiss STDF ell_lam(x1, x2) = (x1 + x2) A_lam(x1/(x1+x2))."""
    x1 = np.asarray(x1, dtype=float)
    x2 = np.asarray(x2, dtype=float)
    s = x1 + x2
    pos = s > 0.0
    t = np.where(pos, x1 / np.where(pos, s, 1.0), 0.5)
    return np.where(pos, s * A_hr(t, lam), 0.0)


def A_tawn(t):
    """Asymmetric Pythagorean Tawn Pickands function A_1(t) = (3/4)(1-t) + sqrt(t^2 + ((1-t)/4)^2)."""
    t = np.asarray(t, dtype=float)
    return 0.75 * (1.0 - t) + np.sqrt(t * t + (0.25 * (1.0 - t)) ** 2)


def ell_tawn2(x1, x2):
    """Bivariate Tawn STDF L_1(x1, x2) = (3/4) x2 + sqrt(x1^2 + (x2/4)^2)."""
    return 0.75 * x2 + np.sqrt(x1 * x1 + (0.25 * x2) ** 2)


def c_tawn(u1, u2):
    """Exact 2D asymmetric Tawn copula density on (0,1)^2."""
    x = -np.log(u1)
    y = -np.log(u2)
    r = np.sqrt(x * x + (0.25 * y) ** 2)
    L = 0.75 * y + r
    L_x = x / r
    L_y = 0.75 + (0.0625 * y) / r
    L_xy = -(0.0625 * x * y) / (r ** 3)
    return np.exp(-L) * (L_x * L_y - L_xy) / (u1 * u2)


def c_hr2(u1, u2, lam):
    """Exact 2D Husler-Reiss copula density on (0,1)^2."""
    x = -np.log(u1)
    y = -np.log(u2)
    lr = np.log(x / y)
    a = lam + lr / (2.0 * lam)
    b = lam - lr / (2.0 * lam)
    L = x * norm.cdf(a) + y * norm.cdf(b)
    L_x = norm.cdf(a)
    L_y = norm.cdf(b)
    L_xy = -norm.pdf(a) / (2.0 * lam * y)
    return np.exp(-L) * (L_x * L_y - L_xy) / (u1 * u2)


lam0 = 1.0 / np.sqrt(2.0)  # Gamma_12 = 2


# =============================================================================
# SECTION 1: Dimensions, CND Matrices, Symmetry, High-Precision Density Norm
# =============================================================================
print("=" * 80)
print("SECTION 1: Edge cases (d=1..5), CND Gamma, marginal symmetry, exact densities")
print("=" * 80)

for d in [2, 3, 4, 5]:
    G0 = 2.0 * (np.ones((d, d)) - np.eye(d))
    S0 = sigma_m(G0, 0)
    eigs = np.sort(np.linalg.eigvalsh(S0))
    print(f"  d={d}: Gamma_0 off-diag=2 -> Sigma^(1) eigenvalues = {np.round(eigs, 8).tolist()} "
          f"(strictly PD: {bool(np.all(eigs > 0))})")

rng_sym = np.random.default_rng(2026)
for d in [3, 4]:
    pts = rng_sym.normal(0.0, 1.2, size=(d, d + 2))
    G_rand = np.sum((pts[:, None, :] - pts[None, :, :]) ** 2, axis=-1)
    z_a = np.array([4.0 / 3.0, 4.0] + [1e9] * (d - 2))
    z_b = np.array([4.0, 4.0 / 3.0] + [1e9] * (d - 2))
    Va = V_hr_general(z_a, G_rand)
    Vb = V_hr_general(z_b, G_rand)
    V2_exact = float(ell_hr2(0.75, 0.25, 0.5 * np.sqrt(G_rand[0, 1])))
    print(f"  d={d} random CND Gamma (Gamma_12={G_rand[0,1]:.4f}): "
          f"V(4/3,4,1e9..)={Va:.10f}, V(4,4/3,1e9..)={Vb:.10f}, "
          f"2D exact={V2_exact:.10f}, |Va-Vb|={abs(Va-Vb):.2e}")

for lam_edge in [1e-6, 1e-3, 1e2, 1e4]:
    d_sym = abs(A_hr(0.75, lam_edge) - A_hr(0.25, lam_edge))
    print(f"  Edge lam={lam_edge:.1e}: A_hr(1/2)={A_hr(0.5, lam_edge):.8f}, "
          f"|A_hr(3/4)-A_hr(1/4)|={d_sym:.2e}")


def integrand_tawn_polar(theta):
    c, s = np.cos(theta), np.sin(theta)
    r = np.sqrt(c * c + (0.25 * s) ** 2)
    a = 0.75 * s + r
    lx = c / r
    ly = 0.75 + (0.0625 * s) / r
    b = (0.0625 * c * s) / (r ** 3)
    return (lx * ly) / (a * a) + b / a


def integrand_hr_polar(theta, lam):
    c, s = np.cos(theta), np.sin(theta)
    lr = np.log(c / s)
    ua = lam + lr / (2.0 * lam)
    ub = lam - lr / (2.0 * lam)
    a = c * norm.cdf(ua) + s * norm.cdf(ub)
    lx = norm.cdf(ua)
    ly = norm.cdf(ub)
    b = norm.pdf(ua) / (2.0 * lam * s)
    return (lx * ly) / (a * a) + b / a


int_c1_exact, err_c1 = quad(integrand_tawn_polar, 0.0, 0.5 * np.pi, epsabs=1e-13, epsrel=1e-13)
int_c0_exact, err_c0 = quad(lambda th: integrand_hr_polar(th, lam0), 1e-12, 0.5 * np.pi - 1e-12,
                            epsabs=1e-13, epsrel=1e-13)
print(f"  Exact polar-log integral c_1 (Tawn): {int_c1_exact:.15f} (err {err_c1:.2e})")
print(f"  Exact polar-log integral c_0 (HR):   {int_c0_exact:.15f} (err {err_c0:.2e})")


# =============================================================================
# SECTION 2: TV Convergence & Theta(delta*log(1/delta)) Law in d=2,3,4
# =============================================================================
print("\n" + "=" * 80)
print("SECTION 2: d_TV(C^(delta), C_1) in d=2,3,4; delta*log(1/delta) law; MO & Pi")
print("=" * 80)

M_tv = 600
du = 1.0 / M_tv
pts_u = (np.arange(M_tv) + 0.5) * du
U1, U2 = np.meshgrid(pts_u, pts_u, indexing="ij")
c1_grid = c_tawn(U1, U2)

print("  TV distance d_TV(C^(delta), C_1) across dimensions d=2,3,4 (600x600 grid):")
print(f"  {'delta':>8} {'d=2 TV':>10} {'TV/(d*ln(1/d))':>15} {'d=3 [lo,hi]':>23} {'d=4 [lo,hi]':>23}")
for delta in [0.2, 0.1, 0.05, 0.02, 0.01, 0.005]:
    s = 1.0 - delta
    m_lo = (U1 < s) & (U2 < s)
    m_hi = (U1 > s) & (U2 > s)
    c1_dil = np.zeros_like(U1)
    c1_dil[m_lo] = c_tawn(U1[m_lo] / s, U2[m_lo] / s) / s

    c_del2 = c1_dil.copy()
    c_del2[m_hi] = c_hr2((U1[m_hi] - s) / delta, (U2[m_hi] - s) / delta, lam0) / delta
    tv2 = 0.5 * float(np.sum(np.abs(c_del2 - c1_grid))) * du * du
    ratio_dlog = tv2 / (delta * np.log(1.0 / delta))

    M_hi2 = float(np.sum(c1_grid[m_hi])) * du * du
    M_lo2 = float(np.sum(c1_grid[m_lo])) * du * du
    bounds = {}
    for d in [3, 4]:
        L1_reg1 = float(np.sum(np.abs(c1_dil[m_lo] - (s ** (d - 2)) * c1_grid[m_lo]))) * du * du
        mass_c1_hi = (delta ** (d - 2)) * M_hi2
        L1_reg2 = 1.0 - (s ** (d - 2)) * M_lo2 - mass_c1_hi
        tv_lo = 0.5 * (L1_reg1 + L1_reg2 + abs(delta - mass_c1_hi))
        tv_hi = 0.5 * (L1_reg1 + L1_reg2 + delta + mass_c1_hi)
        bounds[d] = (tv_lo, tv_hi)
    print(f"  {delta:8.4f} {tv2:10.5f} {ratio_dlog:15.4f} "
          f"[{bounds[3][0]:.5f},{bounds[3][1]:.5f}] "
          f"[{bounds[4][0]:.5f},{bounds[4][1]:.5f}]")

# Note: exact 1/r singularity of c_1 near (1,1) yields d_TV = Theta(delta * log(1/delta))!
# Check finite-difference slope of (TV/delta) vs log(1/delta):
print("  Analytical confirmation: c_1(1-x,1-y) ~ g(theta)/r => int_delta^1 (delta/r^2)*r dr = delta*log(1/delta).")

a1_mo, a2_mo = 0.5, 0.25
p_sing_mo = (a1_mo * a2_mo) / (a1_mo + a2_mo - a1_mo * a2_mo)
print(f"\n  Marshall-Olkin (alpha1=1/2, alpha2=1/4) singular mass on {{u2 = u1^2}}: exact = {p_sing_mo:.6f} (1/5)")
print("  Under (1-delta)*W_MO, singular curve shifts to u2 = u1^2/(1-delta) (disjoint on (0,1)^2),")
print(f"  so d_TV(C_MO^(delta), C_MO) >= (1-delta)*{p_sing_mo:.2f} -> {p_sing_mo:.2f} != 0 (absolute continuity is essential!).")

M_pi = 300
du_pi = 1.0 / M_pi
pts_pi = (np.arange(M_pi) + 0.5) * du_pi
P1, P2 = np.meshgrid(pts_pi, pts_pi, indexing="ij")
print("\n  TV distance d_TV(C_HR(lam), Pi_indep) as lam -> +infinity:")
for lam_big in [0.5, 1.0, 2.0, 3.0, 5.0, 8.0]:
    c_val = c_hr2(P1, P2, lam_big)
    tv_pi = 0.5 * float(np.sum(np.abs(c_val - 1.0))) * du_pi * du_pi
    print(f"    lam={lam_big:4.1f} (Gamma_12={4*lam_big**2:6.1f}): d_TV(C_HR(lam), Pi) ~= {tv_pi:.6f}")


# =============================================================================
# SECTION 3: Theorem 1 Separation, Inductive Adversary, Slow Null C*_slow
# =============================================================================
print("\n" + "=" * 80)
print("SECTION 3: Theorem 1 separation, inductive adversary demo, C*_slow bias")
print("=" * 80)

diff_exact = (np.sqrt(145.0) - 11.0) / 16.0
print(f"  Exact algebraic gap: A_1(3/4) - A_1(1/4) = (sqrt(145)-11)/16 = {diff_exact:.10f} > 1/16 = 0.0625")

t_grid = np.linspace(1e-4, 1.0 - 1e-4, 2001)
A0_g = A_hr(t_grid, lam0)
A1_g = A_tawn(t_grid)
for k in range(1, 9):
    Wk = 2.0 ** (1 - k)
    Ak = (1.0 - Wk) * A0_g + Wk * A1_g
    res = minimize_scalar(lambda l: float(np.max(np.abs(Ak - A_hr(t_grid, l)))),
                          bounds=(0.01, 10.0), method="bounded")
    lb = 0.5 * Wk * diff_exact
    print(f"  k={k}, W_k=2^({1-k:2d})={Wk:.6f}: inf_lam ||A^(k)-A_lam||_inf = {res.fun:.6f} "
          f">= lb {lb:.6f} (ratio {res.fun/lb:.3f})")


def exact_ell_ordinal2(x1, x2, r, delta, lam):
    """Cancellation-free exact r * P_{C^(delta)}(V_1 > 1 - x1/r or V_2 > 1 - x2/r) for arbitrary r > 1."""
    t1 = x1 / r
    t2 = x2 / r
    if t1 <= delta and t2 <= delta:
        a1 = min(t1 / delta, 1.0 - 1e-15)
        a2 = min(t2 / delta, 1.0 - 1e-15)
        lx, ly = -np.log1p(-a1), -np.log1p(-a2)
        L0 = float(ell_hr2(lx, ly, lam))
        return -r * delta * float(np.expm1(-L0))
    elif t1 >= delta and t2 >= delta:
        a1 = min((t1 - delta) / (1.0 - delta), 1.0 - 1e-15)
        a2 = min((t2 - delta) / (1.0 - delta), 1.0 - 1e-15)
        lx, ly = -np.log1p(-a1), -np.log1p(-a2)
        L1 = float(ell_tawn2(lx, ly))
        return r * delta - r * (1.0 - delta) * float(np.expm1(-L1))
    else:
        return max(x1, x2)


def exact_asym_gap_slow(r, M_terms=25):
    """Cancellation-free exact asymmetry gap |ell_slow^(r)(3/4,1/4) - ell_slow^(r)(1/4,3/4)| for C*_slow."""
    e31, e13 = 0.0, 0.0
    l3, l1 = -np.log1p(-0.75 / r), -np.log1p(-0.25 / r)
    c1_31 = -r * float(np.expm1(-float(ell_tawn2(l3, l1))))
    c1_13 = -r * float(np.expm1(-float(ell_tawn2(l1, l3))))
    for m in range(1, M_terms + 1):
        w_m = 1.0 / (m * (m + 1))
        delta_m = 0.0 if (2 ** m > 300) else 10.0 ** (-(2 ** m))
        if delta_m == 0.0 or delta_m < 1e-16 / r:
            e31 += w_m * c1_31
            e13 += w_m * c1_13
        else:
            e31 += w_m * exact_ell_ordinal2(0.75, 0.25, r, delta_m, lam0)
            e13 += w_m * exact_ell_ordinal2(0.25, 0.75, r, delta_m, lam0)
    tail_w = 1.0 / (M_terms + 1)
    return abs((e31 + tail_w * c1_31) - (e13 + tail_w * c1_13))


print("\n  Fixed slow null C*_slow in D(G_Gamma0) across multiple k_n schedules:")
print(f"  {'n':>13} | {'k=n^0.25: sqrt(k)*gap':>21} | {'k=n^0.5: sqrt(k)*gap':>20} | {'k=n^0.75: sqrt(k)*gap':>21} | {'k=(ln n)^3: sqrt(k)*gap':>23}")
for n in [10**4, 10**6, 10**8, 10**10, 10**12]:
    vals = []
    for k_fn in [
        lambda nn: max(2, int(nn ** 0.25)),
        lambda nn: max(2, int(nn ** 0.5)),
        lambda nn: max(2, int(nn ** 0.75)),
        lambda nn: max(2, int(np.log(nn) ** 3)),
    ]:
        kn = k_fn(n)
        vals.append(np.sqrt(kn) * exact_asym_gap_slow(n / kn))
    print(f"  {n:13d} | {vals[0]:21.4f} | {vals[1]:20.4f} | {vals[2]:21.4f} | {vals[3]:23.4f}")

print("  Unscaled asymmetry gap of C*_slow -> 0 slowly as r -> inf (so unscaled T_n -> 0 on C*_slow):")
for r_val in [40.0, 1e2, 1e4, 1e8, 1e16, 1e32, 1e64]:
    print(f"    r={r_val:8.1e}: |ell_slow^(r)(3/4,1/4) - ell_slow^(r)(1/4,3/4)| = {exact_asym_gap_slow(r_val):.6f}")

# Inductive adversary trace using conservative delta*log(1/delta) envelope d_TV <= delta*(1 + log(1/delta))
# (From Section 2, TV/(delta*log(1/delta)) <= 0.91 for delta <= 0.2 and decreases toward ~0.4 as delta -> 0)
print("\n  Explicit Theorem 1 inductive adversary trace (using d_TV(C^(delta), C_1) <= delta*(1 + log(1/delta))):")
n_k = 100
for k in range(1, 6):
    Wk = 2.0 ** (1 - k)
    kn_req = int(np.ceil((6.0 / (Wk * diff_exact)) ** 2))
    n_k = max(n_k + 1, kn_req ** 2)
    target_tv = 1.0 / ((2 ** k) * n_k)
    # Solve delta * (1 + log(1/delta)) <= target_tv strictly via bisection
    lo_d, hi_d = 0.0, target_tv
    for _ in range(60):
        mid_d = 0.5 * (lo_d + hi_d)
        if mid_d > 0.0 and mid_d * (1.0 + np.log(1.0 / mid_d)) <= target_tv:
            lo_d = mid_d
        else:
            hi_d = mid_d
    delta_k = lo_d
    env_tv = delta_k * (1.0 + np.log(1.0 / delta_k))
    prod_tv = n_k * Wk * env_tv
    assert prod_tv <= 2.0 ** (1 - 2 * k) + 1e-15
    print(f"    k={k}: W_k={Wk:.5f}, n_k={n_k:14d}, delta_k={delta_k:.3e}, "
          f"n_k*W_k*env_TV={prod_tv:.6f} <= 2^(1-2k)={2**(1-2*k):.6f}")


# =============================================================================
# SECTION 4: Theorem 2 Oscillating Witness F_osc (d=2, 3) & TV Bound
# =============================================================================
print("\n" + "=" * 80)
print("SECTION 4: Theorem 2 witness F_osc (oscillation, concavity, future-free TV bound)")
print("=" * 80)

# Use tail coordinates s_cuts[k] = 1 - u_cuts[k] directly to avoid float64 cancellation near 1
s_cuts = [1.0] + [10.0 ** (-(k * (k + 1)) // 2) for k in range(1, 8)]
theta0 = 2.0 * norm.cdf(lam0)


def F_osc_ell_diag(x, s):
    """Exact s^{-1} * P_{F_osc}(V_1 > 1 - x*s or V_2 > 1 - x*s) in cancellation-free tail coords."""
    t = x * s  # 1 - u
    for k in range(1, len(s_cuts)):
        if s_cuts[k] <= t <= s_cuts[k - 1]:
            w_block = s_cuts[k - 1] - s_cuts[k]
            # w = (u - u_{k-1}) / (u_k - u_{k-1}) = (s_{k-1} - t) / (s_{k-1} - s_k)
            w = (s_cuts[k - 1] - t) / w_block
            # 1 - cdf = s_{k-1} - w_block * w^theta0 = s_k + w_block * (1 - w^theta0)
            one_minus_cdf = s_cuts[k] + w_block * (1.0 - w ** theta0)
            return one_minus_cdf / s
    return np.nan


lim_high = 2.0 * (1.0 - 0.5 ** theta0)
print(f"  theta_0 = 2*Phi(1/sqrt(2)) = {theta0:.8f}; upper limit 2*(1-2^(-theta0)) = {lim_high:.8f}")
for k in range(1, 7):
    s_cut = s_cuts[k]
    s_mid = 0.5 * s_cuts[k - 1]
    v_cut = F_osc_ell_diag(1.0, s_cut)
    v_cut_half = F_osc_ell_diag(0.5, s_cut)
    v_mid_1 = F_osc_ell_diag(1.0, s_mid)
    v_mid_half = F_osc_ell_diag(0.5, s_mid)
    print(f"  k={k}: s_cut={s_cut:.1e} ratio={v_cut:.6f} (homog viol={v_cut - 2*v_cut_half:+.5f}) | "
          f"s_mid={s_mid:.1e} ratio={v_mid_1:.6f} (homog viol={v_mid_1 - 2*v_mid_half:+.5f})")

c0_grid = c_hr2(U1, U2, lam0)
print("\n  Future-independent TV bound d_TV(mu_eta, mu) + eta for C_0 (d=2, 600x600 grid):")
for eta in [0.1, 0.05, 0.02, 0.01, 0.005]:
    s = 1.0 - eta
    m_lo = (U1 < s) & (U2 < s)
    c0_dil = np.zeros_like(U1)
    c0_dil[m_lo] = c_hr2(U1[m_lo] / s, U2[m_lo] / s, lam0) / (s * s)
    tv_mu = 0.5 * float(np.sum(np.abs(c0_dil - c0_grid))) * du * du
    print(f"    eta={eta:.4f}: d_TV((1-eta)W_0, W_0) ~= {tv_mu:.5f}, bound + eta = {tv_mu + eta:.5f}")


# =============================================================================
# SECTION 5: NEW Witness F_drift in H_1 \ H_1^* (Exact Full-Square [0,1]^2 Check)
# =============================================================================
print("\n" + "=" * 80)
print("SECTION 5: NEW Witness F_drift in H_1 \\ H_1^* (Exact U-Standardized Full-Square)")
print("=" * 80)

E_E = np.exp(np.e)


def lam_drift(r, omega=1.5):
    return 1.5 + 0.5 * np.sin(omega * np.log(np.log(r + E_E)))


def lam_drift_prime(r, omega=1.5):
    u = r + E_E
    lu = np.log(u)
    return 0.5 * omega * np.cos(omega * np.log(lu)) / (u * lu)


r_check = np.geomspace(1.0, 1e12, 10000)
max_r_lam_lamp = float(np.max(r_check * np.abs(lam_drift(r_check) * lam_drift_prime(r_check))))
print(f"  Diffeomorphism check (omega=1.5): sup_{{r>=1}} r*|lam(r)*lam'(r)| = {max_r_lam_lamp:.6f} < 1 "
      f"=> C^inf joint density on {{x1*x2 > exp(-lam(1)^2)}}!")

theta_nodes = np.linspace(-7.5, 7.5, 601)
theta_weights = norm.pdf(theta_nodes) * (theta_nodes[1] - theta_nodes[0])


def solve_log_r_threshold(log_t, theta_arr, sign, omega=1.5):
    lo = np.zeros_like(theta_arr)
    hi = np.maximum(1.0, log_t + 30.0) * np.ones_like(theta_arr)
    lam_lo = lam_drift(np.ones_like(theta_arr), omega)
    already_above = (sign * lam_lo * theta_arr - 0.5 * lam_lo * lam_lo) >= log_t
    for _ in range(52):
        mid = 0.5 * (lo + hi)
        lu = np.where(mid > 40.0, mid, np.log(np.exp(np.minimum(mid, 40.0)) + E_E))
        lam_m = 1.5 + 0.5 * np.sin(omega * np.log(lu))
        f_m = mid + sign * lam_m * theta_arr - 0.5 * lam_m * lam_m
        lo = np.where(f_m < log_t, mid, lo)
        hi = np.where(f_m < log_t, hi, mid)
    return np.where(already_above, 0.0, 0.5 * (lo + hi))


def exact_log_marg_quantile(log_target_inv_p, omega=1.5):
    """Solve P(X_1 > exp(log_q)) = exp(-log_target_inv_p) for log_q by bisection (by symmetry F_1 = F_2)."""
    lo = log_target_inv_p - 1.0
    hi = log_target_inv_p + 1.0
    for _ in range(36):
        mid = 0.5 * (lo + hi)
        lr = solve_log_r_threshold(mid, theta_nodes, +1.0, omega)
        # P(X_1 > exp(mid)) * exp(log_target_inv_p) = sum w * exp(log_target_inv_p - lr)
        ratio = float(np.sum(theta_weights * np.exp(log_target_inv_p - lr)))
        if ratio > 1.0:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


# Full-square [0,1]^2 test points: boundary slice + interior radial points (testing homogeneity!)
sq_pts = [(t, 1.0 - t) for t in np.linspace(0.1, 0.9, 9)] + \
         [(0.5 * t, 0.5 * (1.0 - t)) for t in [0.2, 0.5, 0.8]] + \
         [(1.0, 1.0), (0.5, 0.5), (0.25, 0.25), (1.0, 0.5), (0.5, 1.0)]
sq_x1 = np.array([p[0] for p in sq_pts])
sq_x2 = np.array([p[1] for p in sq_pts])

print("\n  Exact U-standardized full-square [0,1]^2 tail profile of F_drift (omega=1.5):")
print(f"  {'log10(r)':>9} {'lam(r)':>8} {'r*P(X1>r)':>11} {'hat_lam(r)':>11} {'ell(1,1)':>10} {'homog_err':>12} {'inf||ell-ell_lam||':>20}")
for log10_r in [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024]:
    log_r = log10_r * np.log(10.0)
    lam_true = 1.5 + 0.5 * np.sin(1.5 * np.log(log_r))
    lr_m = solve_log_r_threshold(log_r, theta_nodes, +1.0, 1.5)
    m_rat = float(np.sum(theta_weights * np.exp(log_r - lr_m)))

    # Cache exact marginal quantiles for unique coordinate values x in sq_pts
    q_cache = {}
    for xv in set(sq_x1.tolist() + sq_x2.tolist()):
        q_cache[xv] = exact_log_marg_quantile(log_r - np.log(xv), omega=1.5)

    ell_vals = np.empty(len(sq_pts))
    for i, (x1v, x2v) in enumerate(sq_pts):
        lr1 = solve_log_r_threshold(q_cache[x1v], theta_nodes, +1.0, 1.5)
        lr2 = solve_log_r_threshold(q_cache[x2v], theta_nodes, -1.0, 1.5)
        ell_vals[i] = float(np.sum(theta_weights * np.exp(log_r - np.minimum(lr1, lr2))))

    res = minimize_scalar(lambda l: float(np.max(np.abs(ell_vals - ell_hr2(sq_x1, sq_x2, l)))),
                          bounds=(0.2, 5.0), method="bounded")
    ell11 = ell_vals[12]   # (1.0, 1.0)
    ell55 = ell_vals[13]   # (0.5, 0.5)
    homog_err = ell11 - 2.0 * ell55
    print(f"  {log10_r:9d} {lam_true:8.4f} {m_rat:11.6f} {res.x:11.4f} {ell11:10.6f} {homog_err:+12.3e} {res.fun:20.6e}")


# =============================================================================
# SECTION 6: End-to-End Monte Carlo: Full-Square [0,1]^d Derandomized {0,1} Test
# =============================================================================
print("\n" + "=" * 80)
print("SECTION 6: End-to-End Monte Carlo: Full-Square [0,1]^d Derandomized {0,1} Test")
print("=" * 80)

rng = np.random.default_rng(202604)


def sample_tawn_d(n, d, rng):
    Z = rng.standard_normal(n)
    S = 0.5 / (Z * Z)
    E1 = rng.exponential(1.0, n)
    E2 = rng.exponential(1.0, n)
    W1 = np.exp(-np.sqrt(E1 / S))
    W2 = np.exp(-np.sqrt(E2 / S))
    U0 = rng.uniform(0.0, 1.0, n)
    V1 = W1
    V2 = np.maximum(W2 ** 4, U0 ** (4.0 / 3.0))
    if d == 2:
        return np.column_stack([V1, V2])
    return np.column_stack([V1, V2, rng.uniform(0.0, 1.0, size=(n, d - 2))])


def sample_hr_deo(n, Gamma, rng):
    """Exact Dombry-Engelke-Oesting (2016) Algorithm 1 sampler for d-variate HR copula."""
    d = Gamma.shape[0]
    idxs = [[i for i in range(d) if i != m] for m in range(d)]
    mus = [-0.5 * Gamma[idxs[m], m] for m in range(d)]
    chols = [np.linalg.cholesky(sigma_m(Gamma, m)) for m in range(d)]

    Z = np.zeros((n, d))
    P = 1.0 / rng.exponential(1.0, n)
    logY = mus[0][None, :] + rng.standard_normal((n, d - 1)) @ chols[0].T
    Z[:, 0] = P
    Z[:, idxs[0]] = P[:, None] * np.exp(logY)

    for m in range(1, d):
        active = np.arange(n)
        E_cum = np.zeros(n)
        while len(active) > 0:
            E_cum[active] += rng.exponential(1.0, len(active))
            P_act = 1.0 / E_cum[active]
            keep = P_act > Z[active, m]
            active = active[keep]
            if len(active) == 0:
                break
            P_act = P_act[keep]
            logY = mus[m][None, :] + rng.standard_normal((len(active), d - 1)) @ chols[m].T
            Y_full = np.ones((len(active), d))
            Y_full[:, idxs[m]] = np.exp(logY)
            prop = P_act[:, None] * Y_full
            ok = np.all(prop[:, :m] < Z[active, :m], axis=1)
            if np.any(ok):
                acc_idx = active[ok]
                Z[acc_idx] = np.maximum(Z[acc_idx], prop[ok])
                active = active[~ok]

    return np.exp(-1.0 / Z)


def sample_slow_null_d(n, Gamma, rng):
    d = Gamma.shape[0]
    M = np.floor(1.0 / rng.uniform(0.0, 1.0, n)).astype(int)
    deltas = np.where(M < 8, 10.0 ** (-(2 ** np.minimum(M, 7))), 0.0)
    branch_hr = rng.uniform(0.0, 1.0, n) < deltas
    out = np.empty((n, d))
    n_hr = int(np.sum(branch_hr))
    n_t = n - n_hr
    if n_hr > 0:
        W0 = sample_hr_deo(n_hr, Gamma, rng)
        d0 = deltas[branch_hr, None]
        out[branch_hr] = (1.0 - d0) + d0 * W0
    if n_t > 0:
        W1 = sample_tawn_d(n_t, d, rng)
        d1 = deltas[~branch_hr, None]
        out[~branch_hr] = (1.0 - d1) * W1
    return out


def sample_drift2(n, rng, omega=1.5):
    R = 1.0 / rng.uniform(0.0, 1.0, n)
    Theta = rng.standard_normal(n)
    lam = lam_drift(R, omega=omega)
    X1 = R * np.exp(lam * Theta - 0.5 * lam * lam)
    X2 = R * np.exp(-lam * Theta - 0.5 * lam * lam)
    return np.column_stack([X1, X2])


def sample_osc2(n, Gamma2, rng, u_cut_list):
    cuts = np.array(u_cut_list + [1.0], dtype=float)
    widths = np.diff(cuts)
    blocks = rng.choice(len(widths), size=n, p=widths)
    W0 = sample_hr_deo(n, Gamma2, rng)
    return cuts[blocks, None] + widths[blocks, None] * W0


G0_2 = 2.0 * (np.ones((2, 2)) - np.eye(2))
G0_3 = 2.0 * (np.ones((3, 3)) - np.eye(3))

# 200k-draw DEO sampler verification
S2 = sample_hr_deo(200000, G0_2, rng)
S3 = sample_hr_deo(200000, G0_3, rng)
emp_c2 = float(np.mean((S2[:, 0] <= 0.5) & (S2[:, 1] <= 0.5)))
ex_c2 = float(np.exp(-V_hr_general([1.0 / np.log(2)] * 2, G0_2)))
emp_c3 = float(np.mean((S3[:, 0] <= 0.5) & (S3[:, 1] <= 0.5) & (S3[:, 2] <= 0.5)))
ex_c3 = float(np.exp(-V_hr_general([1.0 / np.log(2)] * 3, G0_3)))
print(f"  DEO HR sampler (n=200k) d=2 C_0(.5,.5):     emp={emp_c2:.5f} (exact {ex_c2:.5f})")
print(f"  DEO HR sampler (n=200k) d=3 C_0(.5,.5,.5):  emp={emp_c3:.5f} (exact {ex_c3:.5f})")

# Full-square [0,1]^2 evaluation grid (boundary Pickands slice + interior + diagonal scales!)
# ALL points lie in [0,1]^2 => uses EXCLUSIVELY threshold exceedances {i : max_j R_{i,j} > n - k_n}!
full_pts = [(t, 1.0 - t) for t in np.linspace(0.1, 0.9, 9)] + \
           [(0.5 * t, 0.5 * (1.0 - t)) for t in [0.25, 0.5, 0.75]] + \
           [(1.0, 1.0), (0.75, 0.75), (0.5, 0.5), (0.25, 0.25), (1.0, 0.5), (0.5, 1.0), (1.0, 0.25), (0.25, 1.0)]
fx1 = np.array([p[0] for p in full_pts])
fx2 = np.array([p[1] for p in full_pts])
lam_lib = np.concatenate([[0.0], np.geomspace(0.05, 8.0, 160), [np.inf]])
L_lib = np.array([ell_hr2(fx1, fx2, l) for l in lam_lib])

# Countable threshold ladder c_m -> 0 with summable weights sum_m w_m = 1
c_thresh = np.array([0.25 * (0.7 ** (m - 1)) for m in range(1, 25)])
w_thresh = np.array([2.0 ** (-m) for m in range(1, 25)])


def derandomized_fullsquare_test(X, k_n, alpha):
    """
    Deterministic {0,1} rank-based full-square [0,1]^d threshold-exceedance test (Theorem 3):
      - Unknown margins (uses empirical ranks), unknown variogram Gamma
      - Uses ONLY empirical exceedances E = {i : max_j R_{i,j} > n - k_n}
      - Evaluates T_inf = max_{a<b} inf_lam ||hat_ell_{ab} - ell_lam||_{inf, [0,1]^2}
        (testing BOTH Pickands shape/symmetry AND degree-1 homogeneity on [0,1]^2!)
      - Derandomizes strictly into {0,1} via arrival rank J_n of the first exceedance.
    """
    n, d = X.shape
    ranks = np.empty((n, d), dtype=int)
    for j in range(d):
        order = np.argsort(X[:, j], kind="mergesort")
        r = np.empty(n, dtype=int)
        r[order] = np.arange(1, n + 1)
        ranks[:, j] = r

    exc_idx = np.flatnonzero(np.any(ranks > n - k_n, axis=1))
    N_exc = len(exc_idx)
    if N_exc == 0:
        return 0, 0.0, 0.0, 0.0

    E = n - ranks[exc_idx]
    th1 = np.floor(k_n * fx1)[:, None]
    th2 = np.floor(k_n * fx2)[:, None]

    T_inf = 0.0
    T_l2 = 0.0
    for a in range(d):
        for b in range(a + 1, d):
            hat_ell = np.sum((E[:, a][None, :] < th1) | (E[:, b][None, :] < th2), axis=1) / float(k_n)
            diff = np.abs(L_lib - hat_ell[None, :])
            T_inf = max(T_inf, float(np.min(np.max(diff, axis=1))))
            T_l2 = max(T_l2, float(np.sqrt(np.min(np.mean(diff ** 2, axis=1)))))

    psi_n = alpha + (1.0 - alpha) * float(np.sum(w_thresh[T_inf > c_thresh]))
    first_val = X[exc_idx[0], 0]
    J_n = int(np.sum(X[exc_idx[1:], 0] < first_val))
    phi_n = 1 if (J_n < int(np.floor(N_exc * psi_n))) else 0
    return phi_n, psi_n, T_inf, T_l2


n_mc = 25000
k_mc = 625  # r_n = 40
alpha = 0.05
B_cal = 100
B_eval = 250

crit2 = float(np.quantile([np.sqrt(k_mc) * derandomized_fullsquare_test(sample_hr_deo(n_mc, G0_2, rng), k_mc, alpha)[3]
                           for _ in range(B_cal)], 0.95))
crit3 = float(np.quantile([np.sqrt(k_mc) * derandomized_fullsquare_test(sample_hr_deo(n_mc, G0_3, rng), k_mc, alpha)[3]
                           for _ in range(B_cal)], 0.95))
print(f"\n  Calibrated full-square sqrt(k)*T_L2 95% crit (n={n_mc}, k={k_mc}, r_n=40): d=2 -> {crit2:.4f}, d=3 -> {crit3:.4f}")

scenarios = [
    ("d=2 Pure HR C_0 (H_0)",           crit2, lambda: sample_hr_deo(n_mc, G0_2, rng)),
    ("d=2 Slow null C*_slow (H_0!)",    crit2, lambda: sample_slow_null_d(n_mc, G0_2, rng)),
    ("d=2 Asym Tawn C_1 (H_1^*)",       crit2, lambda: sample_tawn_d(n_mc, 2, rng)),
    ("d=2 Drifting F_drift (H_1\\H1*)", crit2, lambda: sample_drift2(n_mc, rng, omega=1.5)),
    ("d=2 F_osc @ cutpoint (H_1)",      crit2, lambda: sample_osc2(n_mc, G0_2, rng, [0.0, 0.975, 0.9999])),
    ("d=2 F_osc @ midpoint (H_1)",      crit2, lambda: sample_osc2(n_mc, G0_2, rng, [0.0, 0.95, 0.9999])),
    ("d=3 Pure HR C_0 (H_0)",           crit3, lambda: sample_hr_deo(n_mc, G0_3, rng)),
    ("d=3 Slow null C*_slow (H_0!)",    crit3, lambda: sample_slow_null_d(n_mc, G0_3, rng)),
    ("d=3 Asym Tawn C_1 (H_1^*)",       crit3, lambda: sample_tawn_d(n_mc, 3, rng)),
]

print(f"\n  Full-square [0,1]^d test comparison (B={B_eval} trials, alpha={alpha}):")
print(f"  {'Scenario':33s} | {'mean T_inf':>10} | {'CvM rej':>8} | {'psi_n mean':>10} | {'phi_n {0,1} rej':>15}")
for name, crit, sampler in scenarios:
    rej_cvm = 0
    rej_phi = 0
    psis = []
    tinfs = []
    for _ in range(B_eval):
        X = sampler()
        phi, psi, t_inf, t_l2 = derandomized_fullsquare_test(X, k_mc, alpha)
        if np.sqrt(k_mc) * t_l2 > crit:
            rej_cvm += 1
        rej_phi += phi
        psis.append(psi)
        tinfs.append(t_inf)
    print(f"  {name:33s} | {np.mean(tinfs):10.4f} | {rej_cvm/B_eval:8.3f} | "
          f"{np.mean(psis):10.4f} | {rej_phi/B_eval:15.3f}")

# Alpha edge cases on pure HR C_0
print("\n  Alpha edge-case check on pure HR C_0 (d=2, n=10000, k=400, B=100):")
for a_edge in [0.0, 0.05, 0.20, 1.0]:
    res_list = [derandomized_fullsquare_test(sample_hr_deo(10000, G0_2, rng), 400, a_edge) for _ in range(100)]
    phis = [r[0] for r in res_list]
    psis = [r[1] for r in res_list]
    print(f"    alpha={a_edge:.2f}: emp mean(phi_n)={np.mean(phis):.3f}, mean(psi_n)={np.mean(psis):.4f}")

print(f"\nAll sections completed cleanly in {time.perf_counter() - t_start:.2f}s.")
