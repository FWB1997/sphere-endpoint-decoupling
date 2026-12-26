# Research Summary: Near-Sharp Endpoint $\ell^2 L^4$ Decoupling for the Two-Sphere

- **Manuscript**: `paper/main.tex` (pure-ASCII `amsart`, Sections 1-6, 12 verified references)
- **Formalization**: `lean/` (7,992 lines of pure-Mathlib4 Lean 4.36.0, 53 substantive `#print axioms` theorems, 0 warnings, 0 `sorry`, 0 custom axioms)
- **Dual-Litmus Suite**: `scripts/verify_sphere_decoupling.py` (Python 3 + `numpy`, positive mechanisms S1-S5 and negative rigidity controls N1-N3)

## Core Mathematical Mechanism

Following the December 2026 sharp $(\log(1/\delta))^{1/4}$ endpoint $\ell^2 L^4$ decoupling proofs for the 2D paraboloid $\mathbb{P}^2 \subset \mathbb{R}^3$ by Lai-Xu (`arXiv:2612.26385`) and Oliveira-Ramos (`arXiv:2612.38022`), reducing the two-sphere $\mathbb{S}^2 \subset \mathbb{R}^3$ to $\mathbb{P}^2$ via local osculating paraboloids at cap radius $\rho \asymp \delta^{1/2}$ loses a factor at each square-root scale step, producing a super-polylogarithmic bound $\exp(c(\log\log(1/\delta))^2)$.

We break this super-polylogarithmic barrier directly on $\mathbb{S}^2$ through three coordinated mechanisms:

1. **Three-Dimensional Variational Reflection Algebra & Unconditional $3 \times 3$ Gram Bound** (Section 2, `EntropyComparison.lean` & `SphericalGeometry3D.lean`):
   - Extends the simplex entropy comparison lemma to $\mathbb{R}^3$ with exact second variations $\mathcal{D}\mathcal{H} = -V$, $\mathcal{D}P_2 = 2V_2$, and $\mathcal{D} w_{ijkl} = w_{ijkl}(x_i \cdot x_l + x_j \cdot x_k - \frac{1}{4}|\delta_{ijkl}|^2)$.
   - Proves the unconditional $3 \times 3$ spectral identity $\|u u^T + v v^T + w w^T - I_3\|_{\mathrm{op}} \le |u\cdot v| + |v\cdot w| + |u\cdot w|$ via characteristic-polynomial equivalence of $BB^T$ and $B^T B$ (valid even when $\det B = 0$), yielding $O(B/D)$ cancellation across extreme thin rectangles ($|\hat{v} \cdot \hat{M}_{il}| \le \frac{5B}{3N} \le \frac{5B}{6D}$).

2. **All-$D$ Spherical Slab Counting & Convergent Binomial Radial Self-Bootstrap** (Section 3, `SlabCounting3D.lean` & `RadialBootstrapTheorem.lean`):
   - Constructs a local orthonormal frame $\{e_1, e_2, e_3^{\mathrm{loc}}\}$ on $N\Omega_{1/4}(e_3)$ with $|\Delta w| \le |\Delta s| + |\Delta t|$ and slice diameter at most $14B \le 64B$, giving unconditional quadruple marginalization bounds $I_1 \le 6M^2(2+V)$ and $I_2 \le 7M^2 V$.
   - Isolates the rank-one radial reflection defect via the exact spherical chord identity $2(x_i \cdot M_{il}) = 2(x_l \cdot M_{il}) = x_i \cdot x_l + V$ and expands $|M_{il}|^{-1} = N^{-1}(1 - |a_i - a_l|^2)^{-1/2}$ in a convergent binomial power series, giving the non-circular **radial self-bootstrap** $\mathcal{M}_{\mathrm{rad}} \le 8\rho_0^2 D^4 V$ on any cap of radius $\rho_0 \le \min(1/4, (6\sqrt{1+\log(\#I)})^{-1})$.
   - Closes the cap-level Shannon-entropy decoupling estimate with explicit constant $2248 A^2 M^2 (1 + \mathcal{H}(q))$ (Theorem 1.2), formalized on an arbitrary measure space $(X, \mu)$ under a genuine $L^4(\mu)$ decoupling hypothesis in `RadialBootstrapTheorem.lean`.

3. **Constant-1 Coarse-Scale Iteration, Step-$2\delta$ Lower Bound & Obstruction Atlas** (Sections 4-5, `IterationAndObstructions.lean`):
   - For $A \ge 4$, fine $(\delta, A)$-slabs nest inside coarse $(\rho_0, A)$-slabs with constant $1$ and unchanged aperture $A$, shrinking $N = \delta^{-1}$ logarithmically ($N \mapsto 6\sqrt{1+2\log(4N)}$) at each step. This yields the $L^*(1/\delta)$ product bound, the elementary 3-step bound $(1+\log(1/\delta))^{1/4}(1+\log^{(2)}(1/\delta))^{1/4}(1+\log^{(3)}(1/\delta))^{3/4}$, and arbitrary depth-$r$ bounds matching the step-$2\delta$ parabolic grid lower bound $c_0(1+\log(1/\delta))^{1/4}$ up to $(\log\log(1/\delta))^{1/4+o(1)}$ (Theorem 1.1).
   - Theorem 1.3 proves why all three restrictions are structurally sharp: local anisotropy conservation $a I_x + b I_y \equiv 0$ rules out constant linear perturbations on non-umbilic surfaces; antipodal caps of radius $\rho = \frac{1}{8} N^{-1/2}$ give $\mathcal{D} F(p) = -E_{B_+} + O(\rho^2 E_{B_+}) \le -c\log N$; and a single latitude ring plus a symmetric two-grid construction give pointwise negativity $-2\sin^2\theta < 0$ and analytic radial tightness $\mathcal{M}_{\mathrm{rad}} \ge c\rho_0^2(\log N)V$.
