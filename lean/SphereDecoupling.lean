module

public import SphereDecoupling.EntropyComparison
public import SphereDecoupling.SphericalGeometry3D
public import SphereDecoupling.SlabCounting3D
public import SphereDecoupling.IterationAndObstructions
public import SphereDecoupling.RadialBootstrapTheorem

@[expose] public section

namespace SphereDecoupling

/-!
# Sphere Endpoint Decoupling (`SphereDecoupling`)

Root entrypoint importing all five pure-Mathlib4 Lean 4.36.0 modules for
*Near-Sharp Endpoint l^2 L^4 Decoupling for the Two-Sphere via Three-Dimensional
Variational Reflections and Radial Self-Bootstrapping*:

1. `SphereDecoupling.EntropyComparison` — 3D simplex variation and entropy comparison (Lemma 2.1).
2. `SphereDecoupling.SphericalGeometry3D` — 3D spherical polarization, reflection splitting,
   unconditional 3x3 Gram operator-norm bound, chord identity, and thin-rectangle cancellation
   (Lemmas 2.2--2.4 & 3.4).
3. `SphereDecoupling.SlabCounting3D` — cap variance minimization, 3D local orthonormal frame
   Lipschitz bound, all-D spherical slab counting, and quadruple marginalization (Lemmas 3.1--3.3).
4. `SphereDecoupling.RadialBootstrapTheorem` — measure-space binomial power-series radial
   self-bootstrap and crowning Theorem 1.2 cap Shannon-entropy closure (Proposition 3.5 & Theorem 1.2).
5. `SphereDecoupling.IterationAndObstructions` — constant-1 coarse-scale iteration (Theorem 1.1(a)),
   step-2*delta grid embedding & coprime rectangle count (Theorem 1.1(b)), and geometric rigidity
   obstructions (Theorem 1.3).
-/

-- Module 1: EntropyComparison
#print axioms SphereDecoupling.lineVar_mem_simplex
#print axioms SphereDecoupling.shannonEntropy_nonneg
#print axioms SphereDecoupling.shannonEntropy_le_log_card
#print axioms SphereDecoupling.laplacian3_shannonEntropy
#print axioms SphereDecoupling.laplacian3_purity2
#print axioms SphereDecoupling.laplacian3_quadWeight
#print axioms SphereDecoupling.laplacian3_fourth_form
#print axioms SphereDecoupling.variational_entropy_comparison_3d_general
#print axioms SphereDecoupling.variational_entropy_comparison_3d
#print axioms SphereDecoupling.fourth_form_entropy_comparison_3d

-- Module 2: SphericalGeometry3D
#print axioms SphereDecoupling.sdot_refl3_split
#print axioms SphereDecoupling.spherical_pol_hv_bound
#print axioms SphereDecoupling.spherical_pol_mh_bound
#print axioms SphereDecoupling.spherical_pol_mv_bound
#print axioms SphereDecoupling.spherical_chord_identity_left
#print axioms SphereDecoupling.spherical_chord_identity_right
#print axioms SphereDecoupling.spherical_chord_prod_eq_phi_sq
#print axioms SphereDecoupling.spherical_phi_diff_le_two_B
#print axioms SphereDecoupling.reflection_diff_bilinear_bound
#print axioms SphereDecoupling.gram_3x3_bilinear_bound
#print axioms SphereDecoupling.thin_rectangle_reflection_bound
#print axioms SphereDecoupling.tilde_K_bound

-- Module 3: SlabCounting3D
#print axioms SphereDecoupling.centroid_variance_identity
#print axioms SphereDecoupling.variance_le_rho_sq_N_sq
#print axioms SphereDecoupling.chord_e3_component_le
#print axioms SphereDecoupling.localFrame_properties
#print axioms SphereDecoupling.spherical_slab_lipschitz
#print axioms SphereDecoupling.spherical_slab_slice_diam_le
#print axioms SphereDecoupling.spherical_slab_count_all_D
#print axioms SphereDecoupling.spherical_slab_weighted_count_all_D
#print axioms SphereDecoupling.marginalization_quadruple_bound
#print axioms SphereDecoupling.slab_I1_I2_bounds

-- Module 4: RadialBootstrapTheorem
#print axioms SphereDecoupling.centralBinom_series_eq_rpow
#print axioms SphereDecoupling.separable_mul_L2_bound
#print axioms SphereDecoupling.radial_term_m_L2_bound
#print axioms SphereDecoupling.radial_self_bootstrap_bound
#print axioms SphereDecoupling.spherical_gram_laplacian_lower_bound
#print axioms SphereDecoupling.spherical_cap_pre_bootstrap_entropy
#print axioms SphereDecoupling.spherical_cap_self_bootstrap_D4_closure
#print axioms SphereDecoupling.spherical_cap_entropy_bootstrap_theorem
#print axioms SphereDecoupling.spherical_cap_small_N_trivial

-- Module 5: IterationAndObstructions (substantive iteration, grid, and circle-rigidity theorems;
-- elementary algebraic helpers for Theorem 1.3(a)-(b) are excluded from the audited headline count)
#print axioms SphereDecoupling.coarse_cap_inclusion_invariant
#print axioms SphereDecoupling.stepScale_le_log_one_add
#print axioms SphereDecoupling.iterated_log_1step_polylog
#print axioms SphereDecoupling.iterated_log_3step_bound
#print axioms SphereDecoupling.iterated_log_Lstar_product_bound
#print axioms SphereDecoupling.iterated_log_depth_r_eps_bound
#print axioms SphereDecoupling.grid_radial_error_bound
#print axioms SphereDecoupling.grid_centers_delta_separated
#print axioms SphereDecoupling.grid_ball_subset_cap
#print axioms SphereDecoupling.grid_diff_bijection_rectangles
#print axioms SphereDecoupling.grid_rectangle_count_lower_bound
#print axioms SphereDecoupling.single_ring_nondeg_rect_pointwise_negativity

end SphereDecoupling
