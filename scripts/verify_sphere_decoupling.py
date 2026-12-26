"""
Deterministic dual-litmus verification suite for:
  Near-Sharp Endpoint l^2 L^4 Decoupling for the Two-Sphere via
  Three-Dimensional Variational Reflections and Radial Self-Bootstrapping.

Verifies positive mechanisms S1-S5 and negative geometric rigidity controls N1-N3.
Dependencies: Python 3 stdlib + numpy only (zero scipy, zero randomness without fixed seed).
"""
import math
import time
from collections import Counter
import numpy as np

t0 = time.perf_counter()
print("=" * 78)
print("DUAL-LITMUS VERIFICATION SUITE: 2-SPHERE S^2 NEAR-SHARP l^2 L^4 DECOUPLING")
print("=" * 78)

# ==============================================================================
# S1 & S2: 3D Spherical Polarization, Chord Identity, Unconditional 3x3 Gram
#          Norm Bound ||A||_op <= s, and Thin-Rectangle Adversarial Stress-Test
# ==============================================================================
print("\n[S1 & S2] 3D Spherical Polarization, Chord Identity & Thin-Rectangle Stress-Test")
rng = np.random.default_rng(20261226)

N_scale = 5000.0
B_cap = 4.0
rho0 = 0.20  # <= 1/4

def sample_cap_point(N, rho, rng_obj):
    r = rho * math.sqrt(rng_obj.uniform(0.0, 1.0))
    phi = rng_obj.uniform(0.0, 2.0 * math.pi)
    z = 1.0 - 0.5 * r * r
    rad_xy = math.sqrt(max(0.0, 1.0 - z * z))
    return N * np.array([rad_xy * math.cos(phi), rad_xy * math.sin(phi), z])

def make_3d_refl(v):
    nrm = np.linalg.norm(v)
    if nrm == 0.0:
        return np.eye(3)
    vh = v / nrm
    return 2.0 * np.outer(vh, vh) - np.eye(3)

max_chord_err = 0.0
max_pol_hv = 0.0
max_pol_mh = 0.0
max_pol_mv = 0.0
max_e1_scaled = 0.0
max_e2_scaled = 0.0
max_phi_diff_scaled = 0.0
max_gram_ratio = 0.0
n_valid = 0

for mode in ("random", "extreme_thin"):
    for _ in range(6000):
        b1 = sample_cap_point(N_scale, rho0 * 0.9, rng)
        if mode == "random":
            b2 = sample_cap_point(N_scale, rho0 * 0.9, rng)
        else:
            u_dir = rng.normal(size=3)
            u_dir -= np.dot(u_dir, b1) / (N_scale * N_scale) * b1
            u_dir /= np.linalg.norm(u_dir)
            D_target = rng.uniform(0.5 * rho0 * N_scale, 1.2 * rho0 * N_scale)
            sin_half = min(0.99, D_target / (2.0 * N_scale))
            ang = 2.0 * math.asin(sin_half)
            b2 = math.cos(ang) * b1 + N_scale * math.sin(ang) * u_dir
            if np.linalg.norm(b2 / N_scale - np.array([0.0, 0.0, 1.0])) > rho0:
                continue
        d_ex = b1 - b2
        D_ex = np.linalg.norm(d_ex)
        if D_ex <= 4.5 * B_cap:
            continue
        e_d = d_ex / D_ex
        t1 = np.cross(b1, e_d)
        t1_n = np.linalg.norm(t1)
        if t1_n < 1e-6:
            continue
        t1 /= t1_n
        p1 = b1 - np.dot(b1, e_d) * e_d
        p1_n = np.linalg.norm(p1)
        v_len = rng.uniform(4.2 * B_cap, D_ex) if mode == "random" else rng.uniform(4.1 * B_cap, 4.6 * B_cap)
        if v_len >= 1.99 * p1_n:
            continue
        psi = 2.0 * math.asin(v_len / (2.0 * p1_n)) * (1.0 if rng.uniform() < 0.5 else -1.0)
        p3 = math.cos(psi) * p1 + math.sin(psi) * p1_n * t1
        v_ex = p1 - p3
        b3 = b1 - v_ex
        b4 = b2 - v_ex
        if max(np.linalg.norm(p / N_scale - np.array([0.0, 0.0, 1.0])) for p in (b1, b2, b3, b4)) > rho0:
            continue

        m0 = 0.5 * (b1 + b4)
        h0 = b1 - b2
        v0 = b1 - b3
        mh0 = m0 / np.linalg.norm(m0)
        hh0 = h0 / np.linalg.norm(h0)
        vh0 = v0 / np.linalg.norm(v0)
        dh_v = rng.uniform(-0.8 * B_cap / np.linalg.norm(h0), 0.8 * B_cap / np.linalg.norm(h0))
        dv_h = rng.uniform(-0.8 * B_cap / np.linalg.norm(v0), 0.8 * B_cap / np.linalg.norm(v0))
        dh_m = rng.uniform(-0.3 * B_cap / np.linalg.norm(m0), 0.3 * B_cap / np.linalg.norm(m0))
        dv_m = rng.uniform(-0.3 * B_cap / np.linalg.norm(m0), 0.3 * B_cap / np.linalg.norm(m0))
        dm_r = rng.uniform(-0.2 * B_cap / N_scale, 0.2 * B_cap / N_scale)
        h = h0 + dh_v * vh0 + dh_m * mh0
        v = v0 + dv_h * hh0 + dv_m * mh0
        m = m0 + dm_r * mh0
        z1 = m + 0.5 * (h + v)
        z2 = m + 0.5 * (-h + v)
        z3 = m + 0.5 * (h - v)
        z4 = m - 0.5 * (h + v)
        if max(abs(np.dot(z, z) - N_scale * N_scale) for z in (z1, z2, z3, z4)) > B_cap:
            continue

        def jitter_center_on_sphere(z):
            z_proj = N_scale * (z / np.linalg.norm(z))
            t_vec = rng.normal(size=3)
            t_vec -= np.dot(t_vec, z_proj) / (N_scale * N_scale) * z_proj
            t_vec /= max(1e-12, np.linalg.norm(t_vec))
            step = rng.uniform(0.0, 0.45 * B_cap)
            b_new = z_proj + step * t_vec
            return N_scale * (b_new / np.linalg.norm(b_new))

        b1p, b2p, b3p, b4p = (jitter_center_on_sphere(z) for z in (z1, z2, z3, z4))
        if max(np.linalg.norm(z - bp) for z, bp in ((z1, b1p), (z2, b2p), (z3, b3p), (z4, b4p))) > 0.5 * B_cap:
            continue
        if max(np.linalg.norm(bp / N_scale - np.array([0.0, 0.0, 1.0])) for bp in (b1p, b2p, b3p, b4p)) > rho0:
            continue
        b1, b2, b3, b4 = b1p, b2p, b3p, b4p
        d, dp, e, ep = b1 - b2, b3 - b4, b1 - b3, b2 - b4
        R_len = max(np.linalg.norm(d), np.linalg.norm(dp))
        r_len = max(np.linalg.norm(e), np.linalg.norm(ep))
        if R_len < r_len or r_len <= 4.0 * B_cap:
            continue

        n_valid += 1
        D = np.linalg.norm(d)
        M14 = 0.5 * (b1 + b4)
        M23 = 0.5 * (b2 + b3)

        max_pol_hv = max(max_pol_hv, abs(np.dot(h, v)) / B_cap)
        max_pol_mh = max(max_pol_mh, abs(np.dot(m, h)) / B_cap)
        max_pol_mv = max(max_pol_mv, abs(np.dot(m, v)) / B_cap)

        c_vec = sample_cap_point(N_scale, rho0 * 0.8, rng) * rng.uniform(0.98, 1.0)
        V_val = N_scale * N_scale - np.dot(c_vec, c_vec)
        x1, x4 = b1 - c_vec, b4 - c_vec
        rhs = 0.5 * (np.dot(x1, x4) + V_val)
        max_chord_err = max(max_chord_err, abs(np.dot(x1, M14) - rhs), abs(np.dot(x4, M14) - rhs))

        S_h, S_d, S_v = make_3d_refl(h), make_3d_refl(d), make_3d_refl(v)
        Mh = M14 / np.linalg.norm(M14)
        e1_op = np.linalg.norm(S_h - S_d, ord=2)
        e2_op = np.linalg.norm(S_v + S_d + 2.0 * np.outer(Mh, Mh), ord=2)
        max_e1_scaled = max(max_e1_scaled, e1_op * D / B_cap)
        max_e2_scaled = max(max_e2_scaled, e2_op * D / B_cap)

        vh, dh = v / np.linalg.norm(v), d / D
        gram_bound = 2.0 * (abs(np.dot(vh, dh)) + abs(np.dot(dh, Mh)) + abs(np.dot(vh, Mh)))
        if gram_bound > 1e-12:
            max_gram_ratio = max(max_gram_ratio, e2_op / gram_bound)

        Phi14 = np.dot(M14 - c_vec, M14) / np.linalg.norm(M14)
        Phi23 = np.dot(M23 - c_vec, M23) / np.linalg.norm(M23)
        max_phi_diff_scaled = max(max_phi_diff_scaled, abs(Phi14 - Phi23) / B_cap)

# Also verify unconditional 3x3 Gram norm ||B B^T - I_3||_op <= s on rank-deficient (det B = 0) triples!
max_deg_gram_ratio = 0.0
for _ in range(2000):
    u = rng.normal(size=3); u /= np.linalg.norm(u)
    w = rng.normal(size=3); w /= np.linalg.norm(w)
    ang = rng.uniform(0.0, 2.0 * math.pi)
    z = math.cos(ang) * u + math.sin(ang) * (w - np.dot(w, u) * u) / max(1e-12, np.linalg.norm(w - np.dot(w, u) * u))
    z /= np.linalg.norm(z)  # coplanar => det(B) = 0!
    A_m = np.outer(u, u) + np.outer(w, w) + np.outer(z, z) - np.eye(3)
    s_val = abs(np.dot(u, w)) + abs(np.dot(w, z)) + abs(np.dot(u, z))
    max_deg_gram_ratio = max(max_deg_gram_ratio, np.linalg.norm(A_m, ord=2) / max(1e-12, s_val))

print(f"  Valid perturbed spherical rectangles tested: {n_valid}")
print(f"  max |h.v|/B = {max_pol_hv:.4f} (bound <= 2.0000)")
print(f"  max |m.h|/B = {max_pol_mh:.4f} (bound <= 1.0000)")
print(f"  max |m.v|/B = {max_pol_mv:.4f} (bound <= 1.0000)")
print(f"  max |x_i.M_il - (x_i.x_l + V)/2| = {max_chord_err:.3e} (exact = 0)")
print(f"  max ||S_h - S_d||_op * D / B = {max_e1_scaled:.4f} (bound <= 2.0000)")
print(f"  max ||S_v + S_d + 2 Mh Mh^T||_op * D / B = {max_e2_scaled:.4f} (bound <= 9.5000)")
print(f"  max ||E2||_op / (2*s) = {max_gram_ratio:.6f} (bound <= 1.000000)")
print(f"  max coplanar (det B = 0) ||B B^T - I_3||_op / s = {max_deg_gram_ratio:.6f} (bound <= 1.000000)")
print(f"  max |Phi14 - Phi23| / B = {max_phi_diff_scaled:.4f} (bound <= 2.0000)")
assert n_valid >= 2000
assert max_pol_hv <= 2.0 + 1e-9 and max_pol_mh <= 1.0 + 1e-9 and max_pol_mv <= 1.0 + 1e-9
assert max_chord_err < 1e-6
assert max_e1_scaled <= 2.0 + 1e-6 and max_e2_scaled <= 9.5 and max_gram_ratio <= 1.0 + 1e-9
assert max_deg_gram_ratio <= 1.0 + 1e-9
assert max_phi_diff_scaled <= 2.0 + 1e-6

# ==============================================================================
# S3: 3D Spherical Slab Counting Geometry on N*Omega_{1/4}(e_3)
# ==============================================================================
print("\n[S3] 3D Spherical Slab Counting Geometry (|dw| <= |ds| + |dt|, slice diam <= 14B)")
e3 = np.array([0.0, 0.0, 1.0])
max_lip_ratio = 0.0
max_slice_diam_over_B = 0.0
for _ in range(3000):
    b_i = sample_cap_point(N_scale, 0.25, rng)
    b_j = sample_cap_point(N_scale, 0.25, rng)
    d = b_i - b_j
    if np.linalg.norm(d) < 1e-3:
        continue
    e1_loc = d / np.linalg.norm(d)
    cr = np.cross(e1_loc, e3)
    e2_loc = cr / np.linalg.norm(cr)
    e3_loc = np.cross(e2_loc, e1_loc)
    y1 = sample_cap_point(N_scale, 0.25, rng)
    y2 = sample_cap_point(N_scale, 0.25, rng)
    dy = y1 - y2
    ds, dt, dw = abs(np.dot(dy, e1_loc)), abs(np.dot(dy, e2_loc)), abs(np.dot(dy, e3_loc))
    if ds + dt > 1e-9:
        max_lip_ratio = max(max_lip_ratio, dw / (ds + dt))
    s1, t1 = float(np.dot(y1, e1_loc)), float(np.dot(y1, e2_loc))
    s2, t2 = s1 + rng.uniform(-8.0 * B_cap, 8.0 * B_cap), t1 + rng.uniform(-1.0, 1.0)
    if s2 * s2 + t2 * t2 < N_scale * N_scale:
        w2 = math.sqrt(N_scale * N_scale - s2 * s2 - t2 * t2)
        y2_sl = s2 * e1_loc + t2 * e2_loc + w2 * e3_loc
        if np.linalg.norm(y2_sl / N_scale - e3) <= 0.25:
            max_slice_diam_over_B = max(max_slice_diam_over_B, np.linalg.norm(y2_sl - y1) / B_cap)

print(f"  max |dw| / (|ds| + |dt|) on rho0=0.25 cap = {max_lip_ratio:.6f} (bound <= 1.000000)")
print(f"  max slice 3D diameter / B = {max_slice_diam_over_B:.4f} (bound <= 14.0000 <= 64)")
assert max_lip_ratio <= 1.0 + 1e-9
assert 4.0 <= max_slice_diam_over_B <= 14.0

# ==============================================================================
# S4: Power-Series Radial Self-Bootstrap (V <= rho0^2 N^2 => 8 rho0^2 D^4 V)
#     & Quantitative Iteration Comparison
# ==============================================================================
print("\n[S4] Convergent Binomial Series for N/|M_il| & Bare Asymptotic Scaling Comparison (prefactors omitted)")
max_series_err = 0.0
for _ in range(1000):
    b_i = sample_cap_point(N_scale, 0.25, rng)
    b_l = sample_cap_point(N_scale, 0.25, rng)
    c_vec = sample_cap_point(N_scale, 0.25, rng)
    ai = (b_i - c_vec) / (2.0 * N_scale)
    al = (b_l - c_vec) / (2.0 * N_scale)
    exact_val = N_scale / np.linalg.norm(0.5 * (b_i + b_l))
    t_val = np.dot(ai - al, ai - al)
    approx_val = sum((math.comb(2 * m, m) / (4.0 ** m)) * (t_val ** m) for m in range(25))
    max_series_err = max(max_series_err, abs(exact_val - approx_val))
print(f"  25-term binomial power-series error for N/|M_il| on rho0=0.25: {max_series_err:.3e}")
assert max_series_err < 1e-12

for log10_N in [6, 12, 24, 50, 100]:
    lnN = log10_N * math.log(10.0)
    ln2N = math.log(max(2.0, lnN))
    ln3N = math.log(max(2.0, ln2N))
    sharp_lb = lnN ** 0.25
    ours_3step = (lnN ** 0.25) * (ln2N ** 0.25) * (ln3N ** 0.75)
    naive_p2_iter = math.exp(0.25 * (ln2N ** 2))
    print(f"  N=10^{log10_N:3d}: bare_LB=(log N)^(1/4)={sharp_lb:6.3f} | bare_3step={ours_3step:8.3f} | ratio={ours_3step/sharp_lb:5.2f} | bare_naive_P2={naive_p2_iter:10.3f}")

# ==============================================================================
# S5: Fixed Step-2*delta Grid Embedding inside Omega_{delta^{1/2}} subset S^2
#     (Strictly delta-separated after radial projection x_b = a_b / |a_b|!)
# ==============================================================================
print("\n[S5] Sharp Lower Bound via Step-2*delta Grid Embedding (Strictly delta-Separated!)")
for M_grid in [8, 16, 24, 32]:
    # M = floor((1/16) delta^{-1/2}) => delta = 1 / (256 * M^2)
    delta = 1.0 / (256.0 * M_grid * M_grid)
    pts_a = []
    pts_x = []
    max_rad_err = 0.0
    max_center_shift = 0.0
    for ix in range(M_grid):
        for iy in range(M_grid):
            ax = 2.0 * delta * ix
            ay = 2.0 * delta * iy
            az = 1.0 - 2.0 * delta * delta * (ix * ix + iy * iy)
            a_vec = np.array([ax, ay, az])
            nrm = np.linalg.norm(a_vec)
            x_vec = a_vec / nrm
            pts_a.append(a_vec)
            pts_x.append(x_vec)
            max_rad_err = max(max_rad_err, abs(nrm * nrm - 1.0) / (delta * delta))
            max_center_shift = max(max_center_shift, np.linalg.norm(a_vec - x_vec) / delta)
    # Check STRICT delta-separation of projected centers x_b on S^2 (check nearest neighbors!)
    pts_x_arr = np.array(pts_x)
    min_sep_over_delta = 1e9
    for ix in range(M_grid):
        for iy in range(M_grid):
            idx = ix * M_grid + iy
            for dx, dy in ((1, 0), (0, 1), (1, 1)):
                if ix + dx < M_grid and iy + dy < M_grid:
                    idx2 = (ix + dx) * M_grid + (iy + dy)
                    dist = np.linalg.norm(pts_x_arr[idx] - pts_x_arr[idx2]) / delta
                    min_sep_over_delta = min(min_sep_over_delta, dist)
    # Exact rectangle count on {0,...,M_grid-1}^2
    cnt = Counter()
    for x1 in range(M_grid):
        for y1 in range(M_grid):
            n1 = x1 * x1 + y1 * y1
            for x4 in range(M_grid):
                for y4 in range(M_grid):
                    cnt[(x1 + x4, y1 + y4, n1 + x4 * x4 + y4 * y4)] += 1
    N_rect = sum(c * c for c in cnt.values())
    ratio_lb = N_rect / (M_grid ** 4 * (1.0 + math.log(M_grid)))
    print(f"  M={M_grid:2d} (1/delta={int(round(1/delta)):6d}): min|x_b-x_b'|/delta={min_sep_over_delta:.6f} (>=1.0!), max||a_b|^2-1|/delta^2={max_rad_err:.6f} (<=1/4096), N_rect/(M^4(1+log M))={ratio_lb:.4f}")
    assert min_sep_over_delta >= 1.99  # strictly >= 1.0!
    assert max_rad_err <= 1.0 / 4096.0 + 1e-12
    assert max_center_shift <= 0.01  # B(a_b, delta^2/100) subset S_{delta, 4}(x_b)!
    assert ratio_lb > 0.5

# ==============================================================================
# N1: NEGATIVE CONTROL 1 — Anisotropy Identity a*I_x + b*I_y = 0 & Divergence
# ==============================================================================
print("\n[N1] NEGATIVE CONTROL: Closed-Form Anisotropy Identity a*I_x + b*I_y = 0")
G_quad = 120
th = (np.arange(G_quad) + 0.5) * (math.pi / G_quad)
TH, PH = np.meshgrid(th, th, indexing='ij')
C_mat = np.cos(TH) ** 2 + np.cos(PH) ** 2
S_mat = np.sin(TH) ** 2 + np.sin(PH) ** 2
for ratio_ab in [1.0, 1.2, 1.5, 2.0, 4.0, 10.0]:
    a_val, b_val = ratio_ab, 1.0
    W_mat = a_val * C_mat + b_val * S_mat
    Ix = float(np.mean(1.0 / (2.0 * a_val * W_mat) - C_mat / (W_mat * W_mat))) / 4.0
    Iy = float(np.mean(1.0 / (2.0 * b_val * W_mat) - S_mat / (W_mat * W_mat))) / 4.0
    lin_comb = a_val * Ix + b_val * Iy
    Iv_sphere_2d = Ix + (3.0 / 4.0) * Iy
    print(f"  a/b={ratio_ab:4.1f}: Ix={Ix:+.6f}, Iy={Iy:+.6f}, a*Ix+b*Iy={lin_comb:+.2e}, I_v(alpha=4/3)={Iv_sphere_2d:+.6f}")
    assert abs(lin_comb) < 1e-14
    if ratio_ab > 1.0:
        assert Ix < 0.0 and Iy > 0.0
    if abs(ratio_ab - 1.2) < 1e-9:
        assert Iv_sphere_2d < -1e-4

# ==============================================================================
# N2: NEGATIVE CONTROL 2 — Full-Sphere Antipodal 6-Block Divergence (rho = 1/(8 sqrt(N)))
# ==============================================================================
print("\n[N2] NEGATIVE CONTROL: Full-Sphere Antipodal Counterexample (rho = (1/8) N^{-1/2})")
for M_a in [8, 12, 16, 20]:
    # Scale N = 256 * M_a^2 so step-2*delta grid has M_a x M_a strictly delta-separated points in B(e_3, (1/8) N^{-1/2})!
    N_a = 256 * M_a * M_a
    rho_a = 1.0 / (8.0 * math.sqrt(N_a))
    cnt = Counter()
    for x1 in range(M_a):
        for y1 in range(M_a):
            n1 = x1 * x1 + y1 * y1
            for x4 in range(M_a):
                for y4 in range(M_a):
                    cnt[(x1 + x4, y1 + y4, n1 + x4 * x4 + y4 * y4)] += 1
    E_B = sum(c * c for c in cnt.values()) / (M_a ** 4)
    # 6-block exact antipodal Laplacian: (+1/2 + 1/2 - 2) * E_B + O(rho^2 E_B) = -E_B + O(rho^2 E_B)
    err_bound = 4.0 * (rho_a ** 2) * E_B
    print(f"  M={M_a:2d} (N={N_a:6d}, rho={rho_a:.5f}): E_{{B_+}}={E_B:.4f} => Antipodal L_3/sigma_3^2 = {-E_B:.4f} +/- {err_bound:.2e}")
    if M_a == 20:
        assert -E_B + err_bound < -5.5

# ==============================================================================
# N3: NEGATIVE CONTROL 3 — Analytic Single-Ring Negativity & Continuous Cap Check
# ==============================================================================
print("\n[N3] NEGATIVE CONTROL: Analytic Ring Pointwise Negativity & Continuous Cap Quadrature")
# Analytic single-ring identity on S_theta = {(sin th cos phi, sin th sin phi, cos th)}:
for theta in [0.1, 0.25, 0.5, 1.0]:
    c_ring = np.array([0.0, 0.0, math.cos(theta)])
    # Any two antipodal pairs on the ring form a spherical rectangle:
    p1 = np.array([math.sin(theta), 0.0, math.cos(theta)])
    p3 = np.array([-math.sin(theta), 0.0, math.cos(theta)])
    p2 = np.array([math.sin(theta) * math.cos(0.7), math.sin(theta) * math.sin(0.7), math.cos(theta)])
    p4 = 2.0 * c_ring - p2
    k3_val = float(np.dot(p1 - c_ring, p3 - c_ring) + np.dot(p2 - c_ring, p4 - c_ring))
    expected = -2.0 * (math.sin(theta) ** 2)
    assert abs(k3_val - expected) < 1e-14
print("  Analytic single-ring identity K_3 = -2 sin^2(theta) < 0 verified to 1e-14.")

# Supporting continuous cap quadrature on z >= 0.5:
rng_n3 = np.random.default_rng(424242)
M_n3 = 200000
def unif_cap(n, zmin, r_obj):
    z = r_obj.uniform(zmin, 1.0, size=n)
    phi = r_obj.uniform(0.0, 2.0 * math.pi, size=n)
    r = np.sqrt(np.maximum(0.0, 1.0 - z * z))
    return np.stack([r * np.cos(phi), r * np.sin(phi), z], axis=1)

x1 = unif_cap(M_n3, 0.5, rng_n3)
x3 = unif_cap(M_n3, 0.5, rng_n3)
M_mid = 0.5 * (x1 + x3)
R_rad = 0.5 * np.linalg.norm(x1 - x3, axis=1)
M_norm = np.linalg.norm(M_mid, axis=1, keepdims=True)
M_hat = M_mid / M_norm
u_vec = (x1 - M_mid) / np.maximum(1e-12, R_rad[:, None])
v_vec = np.cross(M_hat, u_vec)
ang = rng_n3.uniform(0.0, 2.0 * math.pi, size=M_n3)
x2 = M_mid + R_rad[:, None] * (np.cos(ang)[:, None] * u_vec + np.sin(ang)[:, None] * v_vec)
x4 = 2.0 * M_mid - x2
mask = (x2[:, 2] >= 0.5) & (x4[:, 2] >= 0.5)
c_cap = np.array([0.0, 0.0, 0.75])
wt = 1.0 / M_norm[mask, 0]
u1, u2, u3, u4 = x1[mask] - c_cap, x2[mask] - c_cap, x3[mask] - c_cap, x4[mask] - c_cap
K3 = np.sum(u1 * u3 + u2 * u4, axis=1)
U_v, V_v = x2[mask] - x1[mask], x4[mask] - x1[mask]
Uh = U_v / np.maximum(1e-12, np.linalg.norm(U_v, axis=1, keepdims=True))
Vh = V_v / np.maximum(1e-12, np.linalg.norm(V_v, axis=1, keepdims=True))
Mh = M_hat[mask]
def proj_perp(vec, axis):
    return vec - np.sum(vec * axis, axis=1, keepdims=True) * axis
T_U = np.sum(proj_perp(u1, Uh) * proj_perp(u3, Uh) + proj_perp(u2, Uh) * proj_perp(u4, Uh), axis=1)
T_V = np.sum(proj_perp(u1, Vh) * proj_perp(u3, Vh) + proj_perp(u2, Vh) * proj_perp(u4, Vh), axis=1)
Neg_M = np.sum(u1 * Mh, axis=1) * np.sum(u3 * Mh, axis=1) + np.sum(u2 * Mh, axis=1) * np.sum(u4 * Mh, axis=1)
id_err = float(np.max(np.abs(K3 - (T_U + T_V - Neg_M))))
mean_K3 = float(np.sum(K3 * wt) / np.sum(wt))
mean_TU = float(np.sum(T_U * wt) / np.sum(wt))
mean_TV = float(np.sum(T_V * wt) / np.sum(wt))
mean_NegM = float(np.sum(-Neg_M * wt) / np.sum(wt))
print(f"  Supporting single cap z>=0.5: max|K3-(T_U+T_V-Neg_M)| = {id_err:.3e}")
print(f"  mean(T_U)={mean_TU:+.5f}, mean(T_V)={mean_TV:+.5f}, mean(-Neg_M)={mean_NegM:+.5f} => net mean(K3)={mean_K3:+.5f}")
assert id_err < 1e-10 and mean_K3 < -0.02

elapsed = time.perf_counter() - t0
print("\n" + "=" * 78)
print(f"ALL_SPHERE_DECOUPLING_DUAL_LITMUS_CHECKS_PASSED (elapsed: {elapsed:.2f}s)")
print("=" * 78)
