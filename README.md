# Near-Sharp Endpoint $\ell^2 L^4$ Decoupling for the Two-Sphere via Three-Dimensional Variational Reflections and Radial Self-Bootstrapping

Research manuscript, pure-Mathlib4 Lean 4.36.0 formalization, and deterministic dual-litmus numerical verification suite establishing near-sharp endpoint $\ell^2 L^4(\mathbb{R}^3)$ decoupling bounds for the unit two-sphere $\mathbb{S}^2$ and all nondegenerate ellipsoids $\mathcal{E}_Q \subset \mathbb{R}^3$.

> **Authorship & AI Transparency**: Conducted by **FWB1997** (problem formulation, mathematical direction, and adversarial review) in collaboration with **Gemini 4 Neon** (proof drafting, Lean 4.36.0 formalization, and numerical verification scripts). All Tier 1 algebraic, geometric, combinatorial, measure-space bootstrapping, and iterative theorems are mechanically checked by the Lean 4.36.0 kernel against Mathlib4 alone, with zero `sorry` placeholders and zero custom axioms.

---

## Main Results

Let $\delta \in (0, 1/2)$, $N = \delta^{-1}$, and $A > 0$. For $x \in \mathbb{S}^2$, define the spherical $(\delta, A)$-slab

```math
\mathcal{S}_{\delta,A}(x) := \bigl\lbrace \xi \in \mathbb{R}^3 : \bigl\lvert \lvert \xi \rvert^2 - 1 \bigr\rvert \le A\delta^2,\; \lvert \xi - x \rvert \le (A/2)\delta \bigr\rbrace,
```

and let $`D_{\mathbb{S}^2}(\delta, A)`$ denote the $\ell^2 L^4(\mathbb{R}^3)$ decoupling constant over finite $\delta$-separated subsets $\Lambda \subset \mathbb{S}^2$.

1. **Theorem 1.1 (Near-sharp endpoint decoupling for $\mathbb{S}^2$ and ellipsoids)**:
   - **Iterated $L^*$ upper bound**: For every $A \ge 4$ (and monotonically for $A \in (0, 4)$ via $`D_{\mathbb{S}^2}(\delta, A) \le D_{\mathbb{S}^2}(\delta, 4)`$),

```math
D_{\mathbb{S}^2}(\delta, A) \le C_0(A) \prod_{j=1}^{L^*(1/\delta)} \Bigl( C_1(A)\bigl(1 + \log^{(j)}(1/\delta)\bigr)^{1/4} \Bigr).
```

   - **Elementary three-step bound** (using zero $\delta^{-\varepsilon}$ decoupling input):

```math
D_{\mathbb{S}^2}(\delta, A) \le C_{\mathrm{elem}}(A)\bigl(1 + \log(1/\delta)\bigr)^{1/4}\bigl(1 + \log^{(2)}(1/\delta)\bigr)^{1/4}\bigl(1 + \log^{(3)}(1/\delta)\bigr)^{3/4}.
```

   - **Arbitrary depth $r$ bound**: For every integer $r \ge 1$ and $\varepsilon > 0$, $`D_{\mathbb{S}^2}(\delta, A) \le C(A,r,\varepsilon) \bigl(\prod_{j=1}^r (1+\log^{(j)}(1/\delta))^{1/4}\bigr)(1+\log^{(r+1)}(1/\delta))^{1/4+\varepsilon}`$ (and the compact form with $r-1$ full factors and $(1+\log^{(r)})^{1/4+\varepsilon}$), beating the super-polylogarithmic $\exp(c(\log\log(1/\delta))^2)$ barrier of naive $\mathbb{P}^2$ osculating reductions.
   - **Matching lower bound**: $`D_{\mathbb{S}^2}(\delta, A) \ge c_0 (1 + \log(1/\delta))^{1/4}`$ for all $\delta \in (0, 1/2)$ and $A \ge 1$, via an explicit step $2\delta$ parabolic grid embedding with strictly $\delta$-separated spherical projections.
   - **Ellipsoids**: Exact invariance $`D_{\mathcal{E}_Q}(\delta, A) = D_{\mathbb{S}^2}(\delta, A)`$ for $Q^{1/2}$-separated centers with affine slabs, and matching bounds up to $\kappa(Q)$-dependent constants for Euclidean $\delta$-separated centers and Euclidean slabs.

2. **Theorem 1.2 (Sharp cap-level Shannon-entropy decoupling)**:
   - On any chordal cap $N\Omega_{\rho_0}(e_3)$ with closed-ball packing multiplicity at most $M$ at radius $64A$ and cap radius $`\rho_0 \le \min(1/4,\; (6\sqrt{1+\log \lvert I \rvert})^{-1})`$,

```math
\Bigl\lVert \sum_{i \in I} f_i \Bigr\rVert_{L^4(\mathbb{R}^3)}^4 \le 2248 A^2 M^2 \bigl(1 + \mathcal{H}(q)\bigr) \Bigl(\sum_{i \in I} \lVert f_i \rVert_{L^4(\mathbb{R}^3)}^2\Bigr)^2.
```

   - Proved via three-dimensional variational reflections, an unconditional $3 \times 3$ Gram operator-norm bound, all chord-length $D$ spherical slab counting, and a convergent binomial power-series **radial self-bootstrap** $\mathcal{M}_{\mathrm{rad}} \le 8\rho_0^2 D^4 V$.

3. **Theorem 1.3 (Geometric rigidity and structural obstructions)**:
   - **(a) Local anisotropy identity**: Exact conservation $a I_x(a,b) + b I_y(a,b) \equiv 0$ and strict negativity $I_v(a,b) = I_x(a,b)(1 - (a/b)/\alpha) < 0$ for $1 < a/b < \alpha$, showing no constant linear perturbation preserves nonnegativity unless its pullback metric is conformal to the second fundamental form.
   - **(b) Full-sphere antipodal obstruction**: Conjugated wave packets on antipodal caps of radius $\rho = \frac{1}{8} N^{-1/2}$ yield $\mathcal{D} F(p) = -E_{B_+} + O(\rho^2 E_{B_+}) \le -c\log N$.
   - **(c) Single-ring pointwise negativity & radial tightness**: Centered vectors on any latitudinal ring satisfy $u_1 \cdot u_3 + u_2 \cdot u_4 = -2\sin^2\theta < 0$, and an explicit symmetric two-grid configuration proves $\mathcal{M}_{\mathrm{rad}} \ge c\rho_0^2(\log N)V$, confirming tightness of $\rho_0 \asymp (\log N)^{-1/2}$.

---

## Honest Verification Boundary (Tier 1 vs. Tier 2)

The Lean 4.36.0 project (`lean/`) builds solely against **Mathlib4** (`rev = fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `autoImplicit = false`, `relaxedAutoImplicit = false`, 0 errors, 0 warnings, 0 `sorry`, 0 custom axioms). All **53 substantive headline theorems** audited via `#print axioms` in `lean/SphereDecoupling.lean` depend strictly on `[propext, Classical.choice, Quot.sound]`.

| Tier | File / Component | Lines | Verified Scope |
|---|---|---:|---|
| **Tier 1 (Lean 4.36.0)** | `lean/SphereDecoupling/EntropyComparison.lean` | 1,002 | 3D simplex variation, entropy/purity/fourth-form Laplacians, 3D entropy comparison (Lemma 2.1) |
| **Tier 1 (Lean 4.36.0)** | `lean/SphereDecoupling/SphericalGeometry3D.lean` | 1,057 | 3D polarization, unconditional $3 \times 3$ Gram norm, chord identity, thin-rectangle cancellation (Lemmas 2.2-2.4 & 3.4) |
| **Tier 1 (Lean 4.36.0)** | `lean/SphereDecoupling/SlabCounting3D.lean` | 1,408 | Centroid variance bound, sharp chord elevation $`\lvert \hat{d}\cdot e_3 \rvert \le 1/4`$, local frame Lipschitz & slice diameter, all chord-length $D$ slab counting, marginalization (Lemmas 3.1-3.3) |
| **Tier 1 (Lean 4.36.0)** | `lean/SphereDecoupling/RadialBootstrapTheorem.lean` | 2,575 | Convergent binomial series $(1-u)^{-1/2}$, genuine measure-space $L^4(\mu)$ radial self-bootstrap, algebraic $2248 B^2 M^2$ closure given `hD_sup` |
| **Tier 1 (Lean 4.36.0)** | `lean/SphereDecoupling/IterationAndObstructions.lean` | 1,853 | Constant-1 coarse-scale inclusion, $e^{75}$ crossover, $L^*$ / 3-step / depth $r$ recursions (`iterLog`), step $2\delta$ grid ($A \ge 1$) & coprime rectangle count $\mathcal{N}_M$, complete geometric circle-rectangle rigidity (Theorem 1.3(c)(i)) |
| **Tier 1 (Lean 4.36.0)** | `lean/SphereDecoupling.lean` | 97 | Root entrypoint importing all 5 modules + `#print axioms` on 53 substantive headline theorems |
| **Tier 2 (Paper Proofs)** | `paper/main.tex` (Sections 4-5) | - | Plancherel & finite measurable Gram disintegration (Lemma 4.1), supremum-closure step deducing `hD_sup` over all Schwartz families & Schwartz mollification $f_{i,n} = \psi_n f_i$, bump disjointness & ellipsoid scaling, Gaussian integrals ($J > 0$) and wave-packet constructions in Theorem 1.3(a), (b), (c)(ii) |

Total Lean 4.36.0 formalization: **7,992 lines across 6 files** (pure Mathlib4, zero third-party repository dependencies).

---

## Repository Structure

```text
sphere-endpoint-decoupling/
├── paper/
│   ├── main.tex                         # Complete pure-ASCII amsart manuscript
│   └── sphere_endpoint_decoupling.md    # Concise research overview
├── lean/
│   ├── lean-toolchain                   # leanprover/lean4:v4.36.0
│   ├── lakefile.toml                    # Pure Mathlib4 build (autoImplicit = false)
│   ├── lake-manifest.json               # Locked Mathlib4 manifest
│   ├── SphereDecoupling.lean            # Root entrypoint & 53-theorem #print axioms audit
│   └── SphereDecoupling/
│       ├── EntropyComparison.lean
│       ├── SphericalGeometry3D.lean
│       ├── SlabCounting3D.lean
│       ├── RadialBootstrapTheorem.lean
│       └── IterationAndObstructions.lean
├── scripts/
│   ├── verify_sphere_decoupling.py      # Deterministic dual-litmus numerical suite (S1-S5, N1-N3)
│   └── verify_lean_audit.py             # End-to-end Lean, LaTeX, Markdown & privacy audit
├── .github/workflows/ci.yml             # Dual-job CI (Python audit/numerics + Lean 4 build/axioms)
├── LICENSE                              # MIT License
└── README.md
```

---

## Reproducing All Checks

### 1. Deterministic Dual-Litmus Numerical Verification
Requires Python 3 and `numpy` (no `scipy` dependency):
```bash
python scripts/verify_sphere_decoupling.py
```
Expected final line: `ALL_SPHERE_DECOUPLING_DUAL_LITMUS_CHECKS_PASSED`.

### 2. Lean 4.36.0 Build and Axiom Audit
Requires `elan` with `leanprover/lean4:v4.36.0`:
```bash
cd lean
lake exe cache get
lake build
lake env lean SphereDecoupling.lean
```

### 3. Full Automated Repository Audit
Runs static forbidden-token checks, live `lake build`, live `#print axioms` verification, pure-ASCII `pdfLaTeX` & reference-closure checks, Markdown hygiene checks, and privacy checks:
```bash
python scripts/verify_lean_audit.py
```
Expected final line: `ALL_REPOSITORY_AUDITS_PASSED`.
