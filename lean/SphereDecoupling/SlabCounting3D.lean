module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Algebra.Order.Floor.Ring

@[expose] public section

namespace SphereDecoupling

/-! ## Core 3D Euclidean primitives -/

/-- Standard inner product on `Fin 3 → ℝ`. -/
def cdot3 (u v : Fin 3 → ℝ) : ℝ :=
  ∑ ν : Fin 3, u ν * v ν

/-- Squared Euclidean norm on `Fin 3 → ℝ`. -/
def cnormSq3 (u : Fin 3 → ℝ) : ℝ :=
  cdot3 u u

/-- Euclidean norm on `Fin 3 → ℝ`. -/
noncomputable def cnorm3 (u : Fin 3 → ℝ) : ℝ :=
  Real.sqrt (cnormSq3 u)

/-- Standard third basis vector `e₃ = (0, 0, 1)`. -/
def e3Vec : Fin 3 → ℝ :=
  ![0, 0, 1]

/-- Standard 3D cross product on `Fin 3 → ℝ`. -/
def cross3 (u v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

lemma cdot3_expand (u v : Fin 3 → ℝ) :
    cdot3 u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  simp [cdot3, Fin.sum_univ_three]

lemma cnormSq3_expand (u : Fin 3 → ℝ) :
    cnormSq3 u = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
  simp [cnormSq3, cdot3_expand, sq]

lemma cdot3_comm (u v : Fin 3 → ℝ) : cdot3 u v = cdot3 v u := by
  simp [cdot3_expand]; ring

lemma cdot3_add_left (u v w : Fin 3 → ℝ) :
    cdot3 (u + v) w = cdot3 u w + cdot3 v w := by
  simp [cdot3_expand]; ring

lemma cdot3_add_right (u v w : Fin 3 → ℝ) :
    cdot3 u (v + w) = cdot3 u v + cdot3 u w := by
  simp [cdot3_expand]; ring

lemma cdot3_sub_left (u v w : Fin 3 → ℝ) :
    cdot3 (u - v) w = cdot3 u w - cdot3 v w := by
  simp [cdot3_expand]; ring

lemma cdot3_sub_right (u v w : Fin 3 → ℝ) :
    cdot3 u (v - w) = cdot3 u v - cdot3 u w := by
  simp [cdot3_expand]; ring

lemma cdot3_neg_right (u v : Fin 3 → ℝ) :
    cdot3 u (-v) = -cdot3 u v := by
  simp [cdot3_expand]; ring

lemma cdot3_smul_left (c : ℝ) (u v : Fin 3 → ℝ) :
    cdot3 (c • u) v = c * cdot3 u v := by
  simp [cdot3_expand]; ring

lemma cdot3_smul_right (c : ℝ) (u v : Fin 3 → ℝ) :
    cdot3 u (c • v) = c * cdot3 u v := by
  simp [cdot3_expand]; ring

lemma cdot3_e3Vec (u : Fin 3 → ℝ) : cdot3 u e3Vec = u 2 := by
  simp [cdot3_expand, e3Vec]

lemma cdot3_e3Vec_left (u : Fin 3 → ℝ) : cdot3 e3Vec u = u 2 := by
  simp [cdot3_expand, e3Vec]

lemma cnormSq3_nonneg (u : Fin 3 → ℝ) : 0 ≤ cnormSq3 u := by
  rw [cnormSq3_expand]; positivity

lemma cnorm3_nonneg (u : Fin 3 → ℝ) : 0 ≤ cnorm3 u :=
  Real.sqrt_nonneg _

lemma cnorm3_sq (u : Fin 3 → ℝ) : cnorm3 u ^ 2 = cnormSq3 u :=
  Real.sq_sqrt (cnormSq3_nonneg u)

lemma cnormSq3_add (u v : Fin 3 → ℝ) :
    cnormSq3 (u + v) = cnormSq3 u + 2 * cdot3 u v + cnormSq3 v := by
  simp [cnormSq3_expand, cdot3_expand]; ring

lemma cnormSq3_sub (u v : Fin 3 → ℝ) :
    cnormSq3 (u - v) = cnormSq3 u - 2 * cdot3 u v + cnormSq3 v := by
  simp [cnormSq3_expand, cdot3_expand]; ring

lemma cnormSq3_neg (u : Fin 3 → ℝ) : cnormSq3 (-u) = cnormSq3 u := by
  simp [cnormSq3_expand]

lemma cnorm3_neg (u : Fin 3 → ℝ) : cnorm3 (-u) = cnorm3 u := by
  simp [cnorm3, cnormSq3_neg]

lemma cnorm3_sub_comm (u v : Fin 3 → ℝ) : cnorm3 (u - v) = cnorm3 (v - u) := by
  rw [← cnorm3_neg (u - v), neg_sub]

lemma cnormSq3_smul (c : ℝ) (u : Fin 3 → ℝ) :
    cnormSq3 (c • u) = c ^ 2 * cnormSq3 u := by
  simp [cnormSq3_expand]; ring

lemma cnorm3_smul (c : ℝ) (u : Fin 3 → ℝ) :
    cnorm3 (c • u) = |c| * cnorm3 u := by
  rw [cnorm3, cnormSq3_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, cnorm3]

lemma cnormSq3_eq_zero_iff (u : Fin 3 → ℝ) : cnormSq3 u = 0 ↔ u = 0 := by
  constructor
  · intro h
    rw [cnormSq3_expand] at h
    funext ν
    fin_cases ν <;> simp <;> nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]
  · rintro rfl
    simp [cnormSq3_expand]

lemma cnorm3_pos_of_ne_zero {u : Fin 3 → ℝ} (hu : u ≠ 0) : 0 < cnorm3 u := by
  apply Real.sqrt_pos.mpr
  have hne : cnormSq3 u ≠ 0 := mt (cnormSq3_eq_zero_iff u).mp hu
  exact lt_of_le_of_ne (cnormSq3_nonneg u) hne.symm

lemma cdot3_sq_le (u v : Fin 3 → ℝ) :
    cdot3 u v ^ 2 ≤ cnormSq3 u * cnormSq3 v := by
  rw [cdot3_expand, cnormSq3_expand, cnormSq3_expand]
  nlinarith [sq_nonneg (u 0 * v 1 - u 1 * v 0),
    sq_nonneg (u 1 * v 2 - u 2 * v 1), sq_nonneg (u 2 * v 0 - u 0 * v 2)]

lemma abs_cdot3_le (u v : Fin 3 → ℝ) :
    |cdot3 u v| ≤ cnorm3 u * cnorm3 v := by
  have h1 : cdot3 u v ^ 2 ≤ (cnorm3 u * cnorm3 v) ^ 2 := by
    rw [mul_pow, cnorm3_sq, cnorm3_sq]
    exact cdot3_sq_le u v
  have h2 : 0 ≤ cnorm3 u * cnorm3 v := mul_nonneg (cnorm3_nonneg u) (cnorm3_nonneg v)
  nlinarith [sq_abs (cdot3 u v), abs_nonneg (cdot3 u v)]

lemma cnorm3_add_le (u v : Fin 3 → ℝ) :
    cnorm3 (u + v) ≤ cnorm3 u + cnorm3 v := by
  have h1 : cnorm3 (u + v) ^ 2 ≤ (cnorm3 u + cnorm3 v) ^ 2 := by
    rw [cnorm3_sq, cnormSq3_add]
    have hcs := abs_cdot3_le u v
    have hle : cdot3 u v ≤ cnorm3 u * cnorm3 v := le_trans (le_abs_self _) hcs
    nlinarith [cnorm3_sq u, cnorm3_sq v]
  nlinarith [cnorm3_nonneg (u + v), cnorm3_nonneg u, cnorm3_nonneg v]

lemma cnorm3_sub_le (u v w : Fin 3 → ℝ) :
    cnorm3 (u - w) ≤ cnorm3 (u - v) + cnorm3 (v - w) := by
  have h : u - w = (u - v) + (v - w) := by abel
  rw [h]
  exact cnorm3_add_le (u - v) (v - w)

/-! ## Part 1: Cap Variance Bound -/

/-- Exact centroid variance minimization identity for any probability distribution `q`
and any reference point `p : Fin 3 → ℝ`. -/
theorem centroid_variance_identity {ι : Type*} [Fintype ι]
    (b : ι → (Fin 3 → ℝ)) (q : ι → ℝ) (hq_sum : ∑ i : ι, q i = 1)
    (p : Fin 3 → ℝ) :
    let c : Fin 3 → ℝ := fun ν => ∑ i : ι, q i * b i ν
    ∑ i : ι, q i * cnormSq3 (b i - c) =
      ∑ i : ι, q i * cnormSq3 (b i - p) - cnormSq3 (c - p) := by
  intro c
  have hzero : ∀ ν : Fin 3, ∑ i : ι, q i * (b i ν - c ν) = 0 := by
    intro ν
    have h1 : ∑ i : ι, q i * (b i ν - c ν) =
        (∑ i : ι, q i * b i ν) - (∑ i : ι, q i) * c ν := by
      simp [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
    rw [h1, hq_sum, one_mul]
    simp [c]
  have hcross : ∑ i : ι, q i * cdot3 (b i - c) (c - p) = 0 := by
    have hexp : ∀ i : ι, q i * cdot3 (b i - c) (c - p) =
        ∑ ν : Fin 3, (q i * (b i ν - c ν)) * (c ν - p ν) := by
      intro i
      simp [cdot3, Finset.mul_sum, mul_assoc]
    simp_rw [hexp]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro ν _
    rw [← Finset.sum_mul, hzero ν, zero_mul]
  have hdecomp : ∑ i : ι, q i * cnormSq3 (b i - p) =
      (∑ i : ι, q i * cnormSq3 (b i - c)) +
      2 * (∑ i : ι, q i * cdot3 (b i - c) (c - p)) +
      (∑ i : ι, q i) * cnormSq3 (c - p) := by
    have hterm : ∀ i : ι, q i * cnormSq3 (b i - p) =
        q i * cnormSq3 (b i - c) +
        2 * (q i * cdot3 (b i - c) (c - p)) +
        q i * cnormSq3 (c - p) := by
      intro i
      have hsub : b i - p = (b i - c) + (c - p) := by abel
      rw [hsub, cnormSq3_add]
      ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [hdecomp, hcross, hq_sum]
  ring

/-- Cap variance bound: if every `b i` lies within radius `ρ₀ * N` of `N • e3Vec`,
then the centroid variance is at most `ρ₀ ^ 2 * N ^ 2`. -/
theorem variance_le_rho_sq_N_sq {ι : Type*} [Fintype ι]
    (b : ι → (Fin 3 → ℝ)) (q : ι → ℝ) (N ρ₀ : ℝ)
    (hq_nonneg : ∀ i : ι, 0 ≤ q i)
    (hq_sum : ∑ i : ι, q i = 1)
    (hb : ∀ i : ι, cnorm3 (b i - N • e3Vec) ≤ ρ₀ * N) :
    let c : Fin 3 → ℝ := fun ν => ∑ i : ι, q i * b i ν
    ∑ i : ι, q i * cnormSq3 (b i - c) ≤ ρ₀ ^ 2 * N ^ 2 := by
  intro c
  have hid := centroid_variance_identity b q hq_sum (N • e3Vec)
  dsimp only at hid
  have h1 : ∑ i : ι, q i * cnormSq3 (b i - c) ≤
      ∑ i : ι, q i * cnormSq3 (b i - N • e3Vec) := by
    linarith [hid, cnormSq3_nonneg (c - N • e3Vec)]
  have h2 : ∑ i : ι, q i * cnormSq3 (b i - N • e3Vec) ≤
      ∑ i : ι, q i * (ρ₀ ^ 2 * N ^ 2) := by
    apply Finset.sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (hq_nonneg i)
    rw [← cnorm3_sq]
    nlinarith [hb i, cnorm3_nonneg (b i - N • e3Vec)]
  have h3 : ∑ i : ι, q i * (ρ₀ ^ 2 * N ^ 2) = ρ₀ ^ 2 * N ^ 2 := by
    rw [← Finset.sum_mul, hq_sum, one_mul]
  linarith

/-- Pairwise squared distance sum equals twice the centroid variance. -/
theorem pairwise_sq_dist_eq_two_variance {ι : Type*} [Fintype ι]
    (b : ι → (Fin 3 → ℝ)) (q : ι → ℝ) (hq_sum : ∑ i : ι, q i = 1) :
    let c : Fin 3 → ℝ := fun ν => ∑ i : ι, q i * b i ν
    ∑ i : ι, ∑ j : ι, q i * q j * cnormSq3 (b i - b j) =
      2 * ∑ i : ι, q i * cnormSq3 (b i - c) := by
  intro c
  have hzero : ∀ ν : Fin 3, ∑ i : ι, q i * (b i ν - c ν) = 0 := by
    intro ν
    have h1 : ∑ i : ι, q i * (b i ν - c ν) =
        (∑ i : ι, q i * b i ν) - (∑ i : ι, q i) * c ν := by
      simp [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
    rw [h1, hq_sum, one_mul]
    simp [c]
  have hterm : ∀ i j : ι, q i * q j * cnormSq3 (b i - b j) =
      (q i * cnormSq3 (b i - c)) * q j +
      q i * (q j * cnormSq3 (b j - c)) -
      2 * (q i * q j * cdot3 (b i - c) (b j - c)) := by
    intro i j
    have hsub : b i - b j = (b i - c) - (b j - c) := by abel
    rw [hsub, cnormSq3_sub]
    ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hA : ∑ i : ι, ∑ j : ι, (q i * cnormSq3 (b i - c)) * q j =
      ∑ i : ι, q i * cnormSq3 (b i - c) := by
    simp_rw [← Finset.mul_sum, hq_sum, mul_one]
  have hB : ∑ i : ι, ∑ j : ι, q i * (q j * cnormSq3 (b j - c)) =
      ∑ j : ι, q j * cnormSq3 (b j - c) := by
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul, hq_sum, one_mul]
  have hC : ∑ i : ι, ∑ j : ι, 2 * (q i * q j * cdot3 (b i - c) (b j - c)) = 0 := by
    simp_rw [← Finset.mul_sum]
    have hinner : ∀ i : ι, ∑ j : ι, q i * q j * cdot3 (b i - c) (b j - c) = 0 := by
      intro i
      have hexp : ∀ j : ι, q i * q j * cdot3 (b i - c) (b j - c) =
          ∑ ν : Fin 3, (q i * (b i ν - c ν)) * (q j * (b j ν - c ν)) := by
        intro j
        simp [cdot3, Finset.mul_sum]
        congr 1; ext ν; ring
      simp_rw [hexp]
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro ν _
      rw [← Finset.mul_sum, hzero ν, mul_zero]
    simp [hinner]
  rw [hA, hB, hC]
  ring

/-! ## Part 2: 3D Local Orthonormal Frame & Spherical Slab Lipschitz Bound -/

/-- Local frame first unit vector along `d`. -/
noncomputable def frameE1 (d : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (cnorm3 d)⁻¹ • d

/-- Local frame second unit vector `cross3 e1 e3Vec / ‖cross3 e1 e3Vec‖`. -/
noncomputable def frameE2 (d : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (cnorm3 (cross3 (frameE1 d) e3Vec))⁻¹ • cross3 (frameE1 d) e3Vec

/-- Local frame third unit vector `cross3 e2 e1`. -/
noncomputable def frameE3 (d : Fin 3 → ℝ) : Fin 3 → ℝ :=
  cross3 (frameE2 d) (frameE1 d)

lemma cap_point_coords {N : ℝ} {y : Fin 3 → ℝ} (hN : 0 < N)
    (hsph : cnormSq3 y = N ^ 2)
    (hcap : cnorm3 (y - N • e3Vec) ≤ (1 / 4 : ℝ) * N) :
    (31 / 32 : ℝ) * N ≤ y 2 ∧ y 0 ^ 2 + y 1 ^ 2 ≤ (1 / 16 : ℝ) * N ^ 2 := by
  have hsq : cnormSq3 (y - N • e3Vec) ≤ (1 / 16 : ℝ) * N ^ 2 := by
    rw [← cnorm3_sq]
    nlinarith only [hcap, cnorm3_nonneg (y - N • e3Vec), hN]
  have hexp : cnormSq3 (y - N • e3Vec) = y 0 ^ 2 + y 1 ^ 2 + (y 2 - N) ^ 2 := by
    rw [cnormSq3_expand]
    change (y 0 - N * 0) ^ 2 + (y 1 - N * 0) ^ 2 + (y 2 - N * 1) ^ 2 = _
    ring
  have hsph' : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = N ^ 2 := by
    rwa [cnormSq3_expand] at hsph
  constructor
  · nlinarith only [hsq, hexp, hsph', hN]
  · nlinarith only [hsq, hexp, sq_nonneg (y 2 - N)]

lemma frameE1_normSq {d : Fin 3 → ℝ} (hd : d ≠ 0) :
    cnormSq3 (frameE1 d) = 1 := by
  have hpos : 0 < cnorm3 d := cnorm3_pos_of_ne_zero hd
  have hne : cnorm3 d ≠ 0 := ne_of_gt hpos
  rw [frameE1, cnormSq3_smul, ← cnorm3_sq]
  field_simp

lemma frameE1_norm {d : Fin 3 → ℝ} (hd : d ≠ 0) :
    cnorm3 (frameE1 d) = 1 := by
  rw [cnorm3, frameE1_normSq hd, Real.sqrt_one]

/-- Any nonzero chord `d = b₁ - b₂` between points on `N * Ω_{1/4}(e₃)` has
`|cdot3 (frameE1 d) e3Vec| ≤ 1 / 4`. -/
theorem chord_e3_component_le {N : ℝ} {b₁ b₂ : Fin 3 → ℝ} (hN : 0 < N)
    (hsph₁ : cnormSq3 b₁ = N ^ 2)
    (hsph₂ : cnormSq3 b₂ = N ^ 2)
    (hcap₁ : cnorm3 (b₁ - N • e3Vec) ≤ (1 / 4 : ℝ) * N)
    (hcap₂ : cnorm3 (b₂ - N • e3Vec) ≤ (1 / 4 : ℝ) * N)
    (hd : b₁ - b₂ ≠ 0) :
    |cdot3 (frameE1 (b₁ - b₂)) e3Vec| ≤ (1 / 4 : ℝ) := by
  set d := b₁ - b₂
  have hpos : 0 < cnorm3 d := cnorm3_pos_of_ne_zero hd
  have ⟨hz₁, hxy₁⟩ := cap_point_coords hN hsph₁ hcap₁
  have ⟨hz₂, hxy₂⟩ := cap_point_coords hN hsph₂ hcap₂
  have horth : cdot3 (b₁ + b₂) d = 0 := by
    have h1 : cdot3 (b₁ + b₂) (b₁ - b₂) = cnormSq3 b₁ - cnormSq3 b₂ := by
      simp [cdot3_expand, cnormSq3_expand]; ring
    rw [h1, hsph₁, hsph₂, sub_self]
  rw [cdot3_expand] at horth
  have hsum_z : (31 / 16 : ℝ) * N ≤ b₁ 2 + b₂ 2 := by linarith
  have hsum_xy : (b₁ 0 + b₂ 0) ^ 2 + (b₁ 1 + b₂ 1) ^ 2 ≤ (1 / 4 : ℝ) * N ^ 2 := by
    nlinarith only [hxy₁, hxy₂, sq_nonneg (b₁ 0 - b₂ 0), sq_nonneg (b₁ 1 - b₂ 1)]
  have hcs2 : ((b₁ 0 + b₂ 0) * d 0 + (b₁ 1 + b₂ 1) * d 1) ^ 2 ≤
      ((b₁ 0 + b₂ 0) ^ 2 + (b₁ 1 + b₂ 1) ^ 2) * (d 0 ^ 2 + d 1 ^ 2) := by
    nlinarith only [sq_nonneg ((b₁ 0 + b₂ 0) * d 1 - (b₁ 1 + b₂ 1) * d 0)]
  have heq_sq : ((b₁ 2 + b₂ 2) * d 2) ^ 2 =
      ((b₁ 0 + b₂ 0) * d 0 + (b₁ 1 + b₂ 1) * d 1) ^ 2 := by
    have hneg : (b₁ 2 + b₂ 2) * d 2 = -((b₁ 0 + b₂ 0) * d 0 + (b₁ 1 + b₂ 1) * d 1) := by
      simp only [Pi.add_apply] at horth
      linarith
    rw [hneg, neg_sq]
  have hd_sq : d 0 ^ 2 + d 1 ^ 2 = cnormSq3 d - d 2 ^ 2 := by
    rw [cnormSq3_expand]; ring
  have hstep1 : ((31 / 16 : ℝ) * N) ^ 2 * d 2 ^ 2 ≤ ((b₁ 2 + b₂ 2) * d 2) ^ 2 := by
    rw [mul_pow (b₁ 2 + b₂ 2) (d 2)]
    have hsq_le : ((31 / 16 : ℝ) * N) ^ 2 ≤ (b₁ 2 + b₂ 2) ^ 2 := by
      nlinarith only [hsum_z, hN]
    exact mul_le_mul_of_nonneg_right hsq_le (sq_nonneg (d 2))
  have hstep2 : ((b₁ 2 + b₂ 2) * d 2) ^ 2 ≤ (1 / 4 : ℝ) * N ^ 2 * (cnormSq3 d - d 2 ^ 2) := by
    rw [heq_sq, ← hd_sq]
    exact le_trans hcs2 (mul_le_mul_of_nonneg_right hsum_xy (by positivity))
  have hN2 : 0 < N ^ 2 := by positivity
  have hdz_sq : 16 * d 2 ^ 2 ≤ cnormSq3 d := by
    have hcomb : ((31 / 16 : ℝ) * N) ^ 2 * d 2 ^ 2 ≤
        (1 / 4 : ℝ) * N ^ 2 * (cnormSq3 d - d 2 ^ 2) := le_trans hstep1 hstep2
    have hmul : N ^ 2 * (16 * d 2 ^ 2) ≤ N ^ 2 * cnormSq3 d := by
      nlinarith only [hcomb, hN2, sq_nonneg (d 2)]
    exact le_of_mul_le_mul_left hmul hN2
  have he1_val : cdot3 (frameE1 d) e3Vec = (cnorm3 d)⁻¹ * d 2 := by
    rw [cdot3_e3Vec, frameE1, Pi.smul_apply, smul_eq_mul]
  rw [he1_val]
  have hsq_bound : ((cnorm3 d)⁻¹ * d 2) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
    rw [mul_pow, inv_pow, cnorm3_sq]
    have hpos_sq : 0 < cnormSq3 d := by
      rw [← cnorm3_sq]; positivity
    rw [inv_mul_le_iff₀ hpos_sq]
    linarith
  nlinarith only [hsq_bound, sq_abs ((cnorm3 d)⁻¹ * d 2), abs_nonneg ((cnorm3 d)⁻¹ * d 2)]

lemma cnormSq3_cross3_e3Vec (u : Fin 3 → ℝ) :
    cnormSq3 (cross3 u e3Vec) = u 0 ^ 2 + u 1 ^ 2 := by
  rw [cnormSq3_expand]
  change (u 1 * 1 - u 2 * 0) ^ 2 + (u 2 * 0 - u 0 * 1) ^ 2 + (u 0 * 0 - u 1 * 0) ^ 2 = _
  ring

/-- The local orthonormal frame `{frameE1 d, frameE2 d, frameE3 d}` is orthonormal,
satisfies Parseval's identity, and satisfies
`cdot3 (frameE3 d) e3Vec = cnorm3 (cross3 (frameE1 d) e3Vec) ≥ √(8/9) > 9/10`. -/
theorem localFrame_properties {d : Fin 3 → ℝ} (hd : d ≠ 0)
    (he1z : |cdot3 (frameE1 d) e3Vec| ≤ (1 / 4 : ℝ)) :
    let e1 := frameE1 d
    let e2 := frameE2 d
    let e3 := frameE3 d
    cnormSq3 e1 = 1 ∧ cnormSq3 e2 = 1 ∧ cnormSq3 e3 = 1 ∧
    cdot3 e1 e2 = 0 ∧ cdot3 e1 e3 = 0 ∧ cdot3 e2 e3 = 0 ∧
    cdot3 e2 e3Vec = 0 ∧
    cdot3 e3 e3Vec = cnorm3 (cross3 e1 e3Vec) ∧
    Real.sqrt (8 / 9) ≤ cnorm3 (cross3 e1 e3Vec) ∧
    (9 / 10 : ℝ) < cnorm3 (cross3 e1 e3Vec) ∧
    (∀ v : Fin 3 → ℝ, v = cdot3 v e1 • e1 + cdot3 v e2 • e2 + cdot3 v e3 • e3) ∧
    (∀ v : Fin 3 → ℝ, cnormSq3 v = cdot3 v e1 ^ 2 + cdot3 v e2 ^ 2 + cdot3 v e3 ^ 2) := by
  dsimp only
  set e1 := frameE1 d
  set e2 := frameE2 d
  set e3 := frameE3 d
  set r := cnorm3 (cross3 e1 e3Vec)
  have he1_sq : e1 0 ^ 2 + e1 1 ^ 2 + e1 2 ^ 2 = 1 := by
    have h := frameE1_normSq hd
    rwa [cnormSq3_expand] at h
  have he1z_sq : e1 2 ^ 2 ≤ 1 / 16 := by
    rw [cdot3_e3Vec] at he1z
    nlinarith only [he1z, sq_abs (e1 2), abs_nonneg (e1 2)]
  have hr_sq : r ^ 2 = e1 0 ^ 2 + e1 1 ^ 2 := by
    rw [cnorm3_sq, cnormSq3_cross3_e3Vec]
  have hr_e12 : r ^ 2 + e1 2 ^ 2 = 1 := by linarith
  have hr_sq_ge : (15 / 16 : ℝ) ≤ r ^ 2 := by linarith
  have hr_pos : 0 < r := by
    have h0 : 0 ≤ r := cnorm3_nonneg _
    nlinarith only [h0, hr_sq_ge]
  have hr_ne : r ≠ 0 := ne_of_gt hr_pos
  have he2_0 : e2 0 = r⁻¹ * e1 1 := by
    change r⁻¹ * (e1 1 * 1 - e1 2 * 0) = _
    ring
  have he2_1 : e2 1 = -(r⁻¹ * e1 0) := by
    change r⁻¹ * (e1 2 * 0 - e1 0 * 1) = _
    ring
  have he2_2 : e2 2 = 0 := by
    change r⁻¹ * (e1 0 * 0 - e1 1 * 0) = _
    ring
  have he3_0 : e3 0 = -(r⁻¹ * e1 0 * e1 2) := by
    change e2 1 * e1 2 - e2 2 * e1 1 = _
    rw [he2_1, he2_2]; ring
  have he3_1 : e3 1 = -(r⁻¹ * e1 1 * e1 2) := by
    change e2 2 * e1 0 - e2 0 * e1 2 = _
    rw [he2_0, he2_2]; ring
  have he3_2 : e3 2 = r := by
    change e2 0 * e1 1 - e2 1 * e1 0 = _
    rw [he2_0, he2_1]
    field_simp
    linarith
  have hnorm1 : cnormSq3 e1 = 1 := frameE1_normSq hd
  have hnorm2 : cnormSq3 e2 = 1 := by
    rw [cnormSq3_expand, he2_0, he2_1, he2_2]
    field_simp
    linarith
  have hnorm3 : cnormSq3 e3 = 1 := by
    rw [cnormSq3_expand, he3_0, he3_1, he3_2]
    field_simp
    linear_combination e1 2 ^ 2 * (-hr_sq) + r ^ 2 * hr_e12
  have hdot12 : cdot3 e1 e2 = 0 := by
    rw [cdot3_expand, he2_0, he2_1, he2_2]; ring
  have hdot13 : cdot3 e1 e3 = 0 := by
    rw [cdot3_expand, he3_0, he3_1, he3_2]
    field_simp
    linear_combination e1 2 * hr_sq
  have hdot23 : cdot3 e2 e3 = 0 := by
    rw [cdot3_expand, he2_0, he2_1, he2_2, he3_0, he3_1, he3_2]; ring
  have he2_e3 : cdot3 e2 e3Vec = 0 := by
    rw [cdot3_e3Vec, he2_2]
  have he3_e3 : cdot3 e3 e3Vec = r := by
    rw [cdot3_e3Vec, he3_2]
  have hr_ge_sqrt : Real.sqrt (8 / 9) ≤ r := by
    rw [← Real.sqrt_sq (le_of_lt hr_pos)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hr_gt_9_10 : (9 / 10 : ℝ) < r := by
    nlinarith only [hr_pos, hr_sq_ge]
  have hdecomp : ∀ v : Fin 3 → ℝ, v = cdot3 v e1 • e1 + cdot3 v e2 • e2 + cdot3 v e3 • e3 := by
    intro v
    funext ν
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [cdot3_expand v e1, cdot3_expand v e2, cdot3_expand v e3]
    fin_cases ν
    · simp only [Fin.zero_eta, Fin.isValue]
      rw [he2_0, he2_1, he2_2, he3_0, he3_1, he3_2]
      field_simp
      linear_combination -(v 0 * e1 0 ^ 2 + v 1 * e1 0 * e1 1) * hr_e12 + v 0 * hr_sq
    · simp only [Fin.mk_one, Fin.isValue]
      rw [he2_0, he2_1, he2_2, he3_0, he3_1, he3_2]
      field_simp
      linear_combination -(v 0 * e1 0 * e1 1 + v 1 * e1 1 ^ 2) * hr_e12 + v 1 * hr_sq
    · simp only [Fin.reduceFinMk, Fin.isValue]
      rw [he2_0, he2_1, he2_2, he3_0, he3_1, he3_2]
      field_simp
      linear_combination -(v 2 * r) * hr_e12
  have hparseval : ∀ v : Fin 3 → ℝ,
      cnormSq3 v = cdot3 v e1 ^ 2 + cdot3 v e2 ^ 2 + cdot3 v e3 ^ 2 := by
    intro v
    conv_lhs => rw [hdecomp v]
    simp only [cnormSq3, cdot3_add_left, cdot3_add_right, cdot3_smul_left, cdot3_smul_right]
    have hdot21 : cdot3 e2 e1 = 0 := by rw [cdot3_comm, hdot12]
    have hdot31 : cdot3 e3 e1 = 0 := by rw [cdot3_comm, hdot13]
    have hdot32 : cdot3 e3 e2 = 0 := by rw [cdot3_comm, hdot23]
    simp only [cnormSq3] at hnorm1 hnorm2 hnorm3
    rw [hnorm1, hnorm2, hnorm3, hdot12, hdot13, hdot23, hdot21, hdot31, hdot32]
    ring
  exact ⟨hnorm1, hnorm2, hnorm3, hdot12, hdot13, hdot23, he2_e3, he3_e3,
    hr_ge_sqrt, hr_gt_9_10, hdecomp, hparseval⟩

/-- Spherical slab Lipschitz bound: for any two points `y₁, y₂` on `N * Ω_{1/4}(e₃)` and
any local frame determined by a nonzero chord `b₁ - b₂` on `N * Ω_{1/4}(e₃)`,
`|dw| ≤ |ds| + |dt|`. -/
theorem spherical_slab_lipschitz {N : ℝ} {b₁ b₂ y₁ y₂ : Fin 3 → ℝ} (hN : 0 < N)
    (hsph_b1 : cnormSq3 b₁ = N ^ 2)
    (hsph_b2 : cnormSq3 b₂ = N ^ 2)
    (hcap_b1 : cnorm3 (b₁ - N • e3Vec) ≤ (1 / 4 : ℝ) * N)
    (hcap_b2 : cnorm3 (b₂ - N • e3Vec) ≤ (1 / 4 : ℝ) * N)
    (hd : b₁ - b₂ ≠ 0)
    (hsph_y1 : cnormSq3 y₁ = N ^ 2)
    (hsph_y2 : cnormSq3 y₂ = N ^ 2)
    (hcap_y1 : cnorm3 (y₁ - N • e3Vec) ≤ (1 / 4 : ℝ) * N)
    (hcap_y2 : cnorm3 (y₂ - N • e3Vec) ≤ (1 / 4 : ℝ) * N) :
    let e1 := frameE1 (b₁ - b₂)
    let e2 := frameE2 (b₁ - b₂)
    let e3_loc := frameE3 (b₁ - b₂)
    |cdot3 (y₁ - y₂) e3_loc| ≤ |cdot3 (y₁ - y₂) e1| + |cdot3 (y₁ - y₂) e2| := by
  dsimp only
  set e1 := frameE1 (b₁ - b₂)
  set e2 := frameE2 (b₁ - b₂)
  set e3_loc := frameE3 (b₁ - b₂)
  have he1z := chord_e3_component_le hN hsph_b1 hsph_b2 hcap_b1 hcap_b2 hd
  have ⟨hnorm1, hnorm2, hnorm3, _, _, _, he2_e3, he3_e3, _, hr_gt, hdecomp, _⟩ :=
    localFrame_properties hd he1z
  set ds := cdot3 (y₁ - y₂) e1
  set dt := cdot3 (y₁ - y₂) e2
  set dw := cdot3 (y₁ - y₂) e3_loc
  have horth : cdot3 (y₁ + y₂) (y₁ - y₂) = 0 := by
    have h : cdot3 (y₁ + y₂) (y₁ - y₂) = cnormSq3 y₁ - cnormSq3 y₂ := by
      simp [cdot3_expand, cnormSq3_expand]; ring
    rw [h, hsph_y1, hsph_y2, sub_self]
  have hlin : ds * cdot3 (y₁ + y₂) e1 + dt * cdot3 (y₁ + y₂) e2 + dw * cdot3 (y₁ + y₂) e3_loc = 0 := by
    have hdec := hdecomp (y₁ - y₂)
    have h1 := horth
    conv_lhs at h1 => rw [hdec]
    simp only [cdot3_add_right, cdot3_smul_right] at h1
    exact h1
  set δ := (y₁ - N • e3Vec) + (y₂ - N • e3Vec)
  have hm_eq : y₁ + y₂ = (2 * N) • e3Vec + δ := by
    ext ν
    simp [δ, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hδ_le : cnorm3 δ ≤ (1 / 2 : ℝ) * N := by
    calc cnorm3 δ
        ≤ cnorm3 (y₁ - N • e3Vec) + cnorm3 (y₂ - N • e3Vec) := cnorm3_add_le _ _
      _ ≤ (1 / 4 : ℝ) * N + (1 / 4 : ℝ) * N := add_le_add hcap_y1 hcap_y2
      _ = (1 / 2 : ℝ) * N := by ring
  have hcn1 : cnorm3 e1 = 1 := by rw [cnorm3, hnorm1, Real.sqrt_one]
  have hcn2 : cnorm3 e2 = 1 := by rw [cnorm3, hnorm2, Real.sqrt_one]
  have hcn3 : cnorm3 e3_loc = 1 := by rw [cnorm3, hnorm3, Real.sqrt_one]
  have hδ1 : |cdot3 δ e1| ≤ (1 / 2 : ℝ) * N := by
    calc |cdot3 δ e1| ≤ cnorm3 δ * cnorm3 e1 := abs_cdot3_le δ e1
      _ = cnorm3 δ := by rw [hcn1, mul_one]
      _ ≤ (1 / 2 : ℝ) * N := hδ_le
  have hδ2 : |cdot3 δ e2| ≤ (1 / 2 : ℝ) * N := by
    calc |cdot3 δ e2| ≤ cnorm3 δ * cnorm3 e2 := abs_cdot3_le δ e2
      _ = cnorm3 δ := by rw [hcn2, mul_one]
      _ ≤ (1 / 2 : ℝ) * N := hδ_le
  have hδ3 : |cdot3 δ e3_loc| ≤ (1 / 2 : ℝ) * N := by
    calc |cdot3 δ e3_loc| ≤ cnorm3 δ * cnorm3 e3_loc := abs_cdot3_le δ e3_loc
      _ = cnorm3 δ := by rw [hcn3, mul_one]
      _ ≤ (1 / 2 : ℝ) * N := hδ_le
  have hm3 : (13 / 10 : ℝ) * N ≤ cdot3 (y₁ + y₂) e3_loc := by
    rw [hm_eq, cdot3_add_left, cdot3_smul_left, cdot3_comm e3Vec e3_loc, he3_e3]
    have hδ3' : -((1 / 2 : ℝ) * N) ≤ cdot3 δ e3_loc := (abs_le.mp hδ3).1
    nlinarith only [hN, hr_gt, hδ3']
  have hm1 : |cdot3 (y₁ + y₂) e1| ≤ N := by
    rw [hm_eq, cdot3_add_left, cdot3_smul_left, cdot3_comm e3Vec e1]
    have htri := abs_add_le (2 * N * cdot3 e1 e3Vec) (cdot3 δ e1)
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * N)] at htri
    nlinarith only [htri, he1z, hδ1, hN]
  have hm2 : |cdot3 (y₁ + y₂) e2| ≤ (1 / 2 : ℝ) * N := by
    rw [hm_eq, cdot3_add_left, cdot3_smul_left, cdot3_comm e3Vec e2, he2_e3, mul_zero, zero_add]
    exact hδ2
  have hdw_eq : dw * cdot3 (y₁ + y₂) e3_loc =
      -(ds * cdot3 (y₁ + y₂) e1 + dt * cdot3 (y₁ + y₂) e2) := by linarith
  have habs : |dw| * cdot3 (y₁ + y₂) e3_loc ≤
      |ds| * |cdot3 (y₁ + y₂) e1| + |dt| * |cdot3 (y₁ + y₂) e2| := by
    have h1 : |dw * cdot3 (y₁ + y₂) e3_loc| = |dw| * cdot3 (y₁ + y₂) e3_loc := by
      rw [abs_mul, abs_of_pos (by nlinarith only [hm3, hN] : 0 < cdot3 (y₁ + y₂) e3_loc)]
    rw [← h1, hdw_eq, abs_neg]
    calc |ds * cdot3 (y₁ + y₂) e1 + dt * cdot3 (y₁ + y₂) e2|
        ≤ |ds * cdot3 (y₁ + y₂) e1| + |dt * cdot3 (y₁ + y₂) e2| := abs_add_le _ _
      _ = |ds| * |cdot3 (y₁ + y₂) e1| + |dt| * |cdot3 (y₁ + y₂) e2| := by rw [abs_mul, abs_mul]
  have hfinal : (13 / 10 : ℝ) * N * |dw| ≤ N * |ds| + (1 / 2 : ℝ) * N * |dt| := by
    nlinarith only [habs, hm3, hm1, hm2, abs_nonneg dw, abs_nonneg ds, abs_nonneg dt]
  nlinarith only [hfinal, hN, abs_nonneg dw, abs_nonneg ds, abs_nonneg dt]

/-- Slice 3D diameter bound: if `|ds| ≤ 8 * B` and `|dt| ≤ 1` with `B ≥ 1`, then
`cnorm3 (y₁ - y₂) ≤ 14 * B`. -/
theorem spherical_slab_slice_diam_le {N B : ℝ} {b₁ b₂ y₁ y₂ : Fin 3 → ℝ}
    (hN : 0 < N) (hB : 1 ≤ B)
    (hsph_b1 : cnormSq3 b₁ = N ^ 2)
    (hsph_b2 : cnormSq3 b₂ = N ^ 2)
    (hcap_b1 : cnorm3 (b₁ - N • e3Vec) ≤ (1 / 4 : ℝ) * N)
    (hcap_b2 : cnorm3 (b₂ - N • e3Vec) ≤ (1 / 4 : ℝ) * N)
    (hd : b₁ - b₂ ≠ 0)
    (hsph_y1 : cnormSq3 y₁ = N ^ 2)
    (hsph_y2 : cnormSq3 y₂ = N ^ 2)
    (hcap_y1 : cnorm3 (y₁ - N • e3Vec) ≤ (1 / 4 : ℝ) * N)
    (hcap_y2 : cnorm3 (y₂ - N • e3Vec) ≤ (1 / 4 : ℝ) * N)
    (hds : |cdot3 (y₁ - y₂) (frameE1 (b₁ - b₂))| ≤ 8 * B)
    (hdt : |cdot3 (y₁ - y₂) (frameE2 (b₁ - b₂))| ≤ 1) :
    cnorm3 (y₁ - y₂) ≤ 14 * B := by
  have he1z := chord_e3_component_le hN hsph_b1 hsph_b2 hcap_b1 hcap_b2 hd
  have ⟨_, _, _, _, _, _, _, _, _, _, _, hparseval⟩ := localFrame_properties hd he1z
  have hlip := spherical_slab_lipschitz hN hsph_b1 hsph_b2 hcap_b1 hcap_b2 hd
    hsph_y1 hsph_y2 hcap_y1 hcap_y2
  dsimp only at hlip
  set ds := cdot3 (y₁ - y₂) (frameE1 (b₁ - b₂))
  set dt := cdot3 (y₁ - y₂) (frameE2 (b₁ - b₂))
  set dw := cdot3 (y₁ - y₂) (frameE3 (b₁ - b₂))
  have hdw : |dw| ≤ 9 * B := by linarith
  have hsq : cnormSq3 (y₁ - y₂) ≤ (14 * B) ^ 2 := by
    rw [hparseval (y₁ - y₂)]
    have hds2 : ds ^ 2 ≤ (8 * B) ^ 2 := by
      nlinarith only [hds, sq_abs ds, abs_nonneg ds, hB]
    have hdt2 : dt ^ 2 ≤ 1 ^ 2 := by
      nlinarith only [hdt, sq_abs dt, abs_nonneg dt]
    have hdw2 : dw ^ 2 ≤ (9 * B) ^ 2 := by
      nlinarith only [hdw, sq_abs dw, abs_nonneg dw, hB]
    nlinarith only [hds2, hdt2, hdw2, hB]
  rw [cnorm3]
  calc Real.sqrt (cnormSq3 (y₁ - y₂))
      ≤ Real.sqrt ((14 * B) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = 14 * B := Real.sqrt_sq (by linarith)

/-! ## Part 3: 3D Spherical Slab Counting Lemma (all `D`) -/

/-- Admissible quadruple predicate for Lai–Xu's decoupling geometry. -/
def AdmissibleQuad {ι : Type*} (b : ι → (Fin 3 → ℝ)) (B : ℝ) (i j k l : ι) : Prop :=
  ∃ h v : Fin 3 → ℝ,
    cnorm3 (h - (b i - b j)) ≤ B ∧
    cnorm3 (h - (b k - b l)) ≤ B ∧
    cnorm3 (v - (b i - b k)) ≤ B ∧
    cnorm3 (v - (b j - b l)) ≤ B ∧
    |cdot3 h v| ≤ 2 * B

/-- Long-horizontal admissible quadruple predicate. -/
def AdmissibleLong {ι : Type*} (b : ι → (Fin 3 → ℝ)) (B : ℝ) (i j k l : ι) : Prop :=
  AdmissibleQuad b B i j k l ∧
  max (cnorm3 (b i - b j)) (cnorm3 (b k - b l)) ≥
    max (cnorm3 (b i - b k)) (cnorm3 (b j - b l))

lemma admissibleQuad_symm {ι : Type*} (b : ι → (Fin 3 → ℝ)) (B : ℝ) (i j k l : ι) :
    AdmissibleQuad b B i j k l ↔ AdmissibleQuad b B k l i j := by
  constructor
  · rintro ⟨h, v, h1, h2, h3, h4, h5⟩
    refine ⟨h, -v, h2, h1, ?_, ?_, ?_⟩
    · have heq : -v - (b k - b i) = -(v - (b i - b k)) := by abel
      rw [heq, cnorm3_neg]; exact h3
    · have heq : -v - (b l - b j) = -(v - (b j - b l)) := by abel
      rw [heq, cnorm3_neg]; exact h4
    · rw [cdot3_neg_right, abs_neg]; exact h5
  · rintro ⟨h, v, h1, h2, h3, h4, h5⟩
    refine ⟨h, -v, h2, h1, ?_, ?_, ?_⟩
    · have heq : -v - (b i - b k) = -(v - (b k - b i)) := by abel
      rw [heq, cnorm3_neg]; exact h3
    · have heq : -v - (b j - b l) = -(v - (b l - b j)) := by abel
      rw [heq, cnorm3_neg]; exact h4
    · rw [cdot3_neg_right, abs_neg]; exact h5

lemma admissibleLong_symm {ι : Type*} (b : ι → (Fin 3 → ℝ)) (B : ℝ) (i j k l : ι) :
    AdmissibleLong b B i j k l ↔ AdmissibleLong b B k l i j := by
  unfold AdmissibleLong
  rw [admissibleQuad_symm]
  have h1 : max (cnorm3 (b k - b l)) (cnorm3 (b i - b j)) =
      max (cnorm3 (b i - b j)) (cnorm3 (b k - b l)) := max_comm _ _
  have h2 : max (cnorm3 (b k - b i)) (cnorm3 (b l - b j)) =
      max (cnorm3 (b i - b k)) (cnorm3 (b j - b l)) := by
    rw [cnorm3_sub_comm (b k) (b i), cnorm3_sub_comm (b l) (b j)]
  rw [h1, h2]

lemma admissibleQuad_bl_near {ι : Type*} {b : ι → (Fin 3 → ℝ)} {B : ℝ} {i j k l : ι}
    (h : AdmissibleQuad b B i j k l) :
    cnorm3 (b l - (b k - (b i - b j))) ≤ 2 * B := by
  rcases h with ⟨u, _, hu1, hu2, _, _, _⟩
  have heq : b l - (b k - (b i - b j)) = (-(u - (b i - b j))) + (u - (b k - b l)) := by abel
  rw [heq]
  calc cnorm3 (-(u - (b i - b j)) + (u - (b k - b l)))
      ≤ cnorm3 (-(u - (b i - b j))) + cnorm3 (u - (b k - b l)) := cnorm3_add_le _ _
    _ = cnorm3 (u - (b i - b j)) + cnorm3 (u - (b k - b l)) := by rw [cnorm3_neg]
    _ ≤ B + B := add_le_add hu1 hu2
    _ = 2 * B := by ring

lemma admissibleLong_bk_dist {ι : Type*} {b : ι → (Fin 3 → ℝ)} {B : ℝ} {i j k l : ι}
    (h : AdmissibleLong b B i j k l) :
    cnorm3 (b k - b i) ≤ cnorm3 (b i - b j) + 2 * B := by
  rcases h with ⟨⟨u, _, hu1, hu2, _, _, _⟩, hlong⟩
  have hB0 : 0 ≤ B := le_trans (cnorm3_nonneg _) hu1
  have hkl : cnorm3 (b k - b l) ≤ cnorm3 (b i - b j) + 2 * B := by
    have heq : b k - b l = (b i - b j) + (-(u - (b k - b l)) + (u - (b i - b j))) := by abel
    rw [heq]
    calc cnorm3 ((b i - b j) + (-(u - (b k - b l)) + (u - (b i - b j))))
        ≤ cnorm3 (b i - b j) + cnorm3 (-(u - (b k - b l)) + (u - (b i - b j))) := cnorm3_add_le _ _
      _ ≤ cnorm3 (b i - b j) + (cnorm3 (-(u - (b k - b l))) + cnorm3 (u - (b i - b j))) := by
          linarith [cnorm3_add_le (-(u - (b k - b l))) (u - (b i - b j))]
      _ = cnorm3 (b i - b j) + (cnorm3 (u - (b k - b l)) + cnorm3 (u - (b i - b j))) := by
          rw [cnorm3_neg]
      _ ≤ cnorm3 (b i - b j) + (B + B) := by linarith [hu1, hu2]
      _ = cnorm3 (b i - b j) + 2 * B := by ring
  have hmax : max (cnorm3 (b i - b j)) (cnorm3 (b k - b l)) ≤ cnorm3 (b i - b j) + 2 * B :=
    max_le (by linarith) hkl
  have hik : cnorm3 (b i - b k) ≤ max (cnorm3 (b i - b k)) (cnorm3 (b j - b l)) := le_max_left _ _
  rw [cnorm3_sub_comm]
  exact le_trans hik (le_trans hlong hmax)

lemma admissibleLong_slab_coords {ι : Type*} {b : ι → (Fin 3 → ℝ)} {N B : ℝ} {i j k l : ι}
    (hN : 0 < N) (hB : 1 ≤ B)
    (hsph_i : cnormSq3 (b i) = N ^ 2) (hsph_j : cnormSq3 (b j) = N ^ 2)
    (hcap_i : cnorm3 (b i - N • e3Vec) ≤ (1 / 4 : ℝ) * N)
    (hcap_j : cnorm3 (b j - N • e3Vec) ≤ (1 / 4 : ℝ) * N)
    (hD_gt : 4 * B < cnorm3 (b i - b j))
    (hadm : AdmissibleLong b B i j k l) :
    |cdot3 (b k - b i) (frameE1 (b i - b j))| ≤ 4 * B ∧
    |cdot3 (b k - b i) (frameE2 (b i - b j))| ≤ 2 * cnorm3 (b i - b j) := by
  set d := b i - b j
  set D := cnorm3 d
  have hD_pos : 0 < D := by linarith
  have hd_ne : d ≠ 0 := by
    intro h0
    have : D = 0 := by simp [D, h0, cnorm3, cnormSq3_expand]
    linarith
  have hbk_dist : cnorm3 (b k - b i) ≤ D + 2 * B := admissibleLong_bk_dist hadm
  have hik_dist : cnorm3 (b i - b k) ≤ D + 2 * B := by rwa [cnorm3_sub_comm]
  rcases hadm with ⟨⟨h, v, hh1, _, hv1, _, hhv⟩, _⟩
  constructor
  · have h_norm : cnorm3 h ≤ D + B := by
      have heq : h = (h - d) + d := by abel
      have htri := cnorm3_add_le (h - d) d
      rw [← heq] at htri
      linarith
    have hsplit : cdot3 (b i - b k) d =
        cdot3 h v + cdot3 (b i - b k) (d - h) + cdot3 ((b i - b k) - v) h := by
      rw [cdot3_sub_right (b i - b k) d h, cdot3_sub_left (b i - b k) v h, cdot3_comm h v]
      ring
    have ht1 : |cdot3 (b i - b k) (d - h)| ≤ (D + 2 * B) * B := by
      calc |cdot3 (b i - b k) (d - h)|
          ≤ cnorm3 (b i - b k) * cnorm3 (d - h) := abs_cdot3_le _ _
        _ = cnorm3 (b i - b k) * cnorm3 (h - d) := by rw [cnorm3_sub_comm d h]
        _ ≤ (D + 2 * B) * B := mul_le_mul hik_dist hh1 (cnorm3_nonneg _) (by linarith)
    have ht2 : |cdot3 ((b i - b k) - v) h| ≤ B * (D + B) := by
      calc |cdot3 ((b i - b k) - v) h|
          ≤ cnorm3 ((b i - b k) - v) * cnorm3 h := abs_cdot3_le _ _
        _ = cnorm3 (v - (b i - b k)) * cnorm3 h := by rw [cnorm3_sub_comm (b i - b k) v]
        _ ≤ B * (D + B) := mul_le_mul hv1 h_norm (cnorm3_nonneg _) (by linarith)
    have hdot_le : |cdot3 (b i - b k) d| ≤ 4 * B * D := by
      have htri1 : |cdot3 (b i - b k) d| ≤
          |cdot3 h v| + |cdot3 (b i - b k) (d - h)| + |cdot3 ((b i - b k) - v) h| := by
        rw [hsplit]
        linarith [abs_add_le (cdot3 h v + cdot3 (b i - b k) (d - h)) (cdot3 ((b i - b k) - v) h),
          abs_add_le (cdot3 h v) (cdot3 (b i - b k) (d - h))]
      nlinarith only [htri1, hhv, ht1, ht2, hB, hD_gt]
    have he1_eq : cdot3 (b k - b i) (frameE1 d) = -(D⁻¹ * cdot3 (b i - b k) d) := by
      have hsub : b k - b i = -(b i - b k) := by abel
      rw [hsub, frameE1, cdot3_smul_right, cdot3_comm, cdot3_neg_right, cdot3_comm]
      ring
    rw [he1_eq, abs_neg, abs_mul, abs_of_pos (inv_pos.mpr hD_pos)]
    rw [inv_mul_le_iff₀ hD_pos]
    linarith
  · have he1z := chord_e3_component_le hN hsph_i hsph_j hcap_i hcap_j hd_ne
    have ⟨_, hnorm2, _, _, _, _, _, _, _, _, _, _⟩ := localFrame_properties hd_ne he1z
    have hcn2 : cnorm3 (frameE2 d) = 1 := by rw [cnorm3, hnorm2, Real.sqrt_one]
    calc |cdot3 (b k - b i) (frameE2 d)|
        ≤ cnorm3 (b k - b i) * cnorm3 (frameE2 d) := abs_cdot3_le _ _
      _ = cnorm3 (b k - b i) := by rw [hcn2, mul_one]
      _ ≤ D + 2 * B := hbk_dist
      _ ≤ 2 * D := by linarith

open scoped Classical in
/-- 3D Spherical Slab Counting Lemma covering BOTH `D ≤ 4 * B` and `D > 4 * B`. -/
theorem spherical_slab_count_all_D {ι : Type*} [Fintype ι]
    (b : ι → (Fin 3 → ℝ)) (N B M : ℝ)
    (hN : 0 < N) (hB : 1 ≤ B) (hM : 1 ≤ M)
    (hb_sphere : ∀ k : ι, cnormSq3 (b k) = N ^ 2)
    (hb_cap : ∀ k : ι, cnorm3 (b k - N • e3Vec) ≤ (1 / 4 : ℝ) * N)
    (hpack : ∀ y : Fin 3 → ℝ,
      ((Finset.univ.filter (fun k : ι => cnorm3 (b k - y) ≤ 64 * B)).card : ℝ) ≤ M)
    (i j : ι) :
    ((Finset.univ.filter (fun p : ι × ι => AdmissibleLong b B i j p.1 p.2)).card : ℝ) ≤
      6 * M ^ 2 * (1 + cnorm3 (b i - b j)) := by
  set D := cnorm3 (b i - b j)
  have hD_nonneg : 0 ≤ D := cnorm3_nonneg _
  set S : Finset (ι × ι) := Finset.univ.filter (fun p : ι × ι => AdmissibleLong b B i j p.1 p.2)
  set K : Finset ι := Finset.univ.filter (fun k : ι => ∃ l : ι, AdmissibleLong b B i j k l)
  -- Step 1: For every k ∈ K, there are at most M choices of l, so S.card ≤ K.card * M.
  have hS_le_KM : (S.card : ℝ) ≤ (K.card : ℝ) * M := by
    have hsub : S ⊆ K.biUnion (fun k =>
        (Finset.univ.filter (fun l : ι => AdmissibleLong b B i j k l)).image (fun l => (k, l))) := by
      intro p hp
      rw [Finset.mem_filter] at hp
      rw [Finset.mem_biUnion]
      refine ⟨p.1, ?_, ?_⟩
      · rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, p.2, hp.2⟩
      · rw [Finset.mem_image]
        refine ⟨p.2, ?_, rfl⟩
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, hp.2⟩
    have hcard_nat : S.card ≤ ∑ k ∈ K,
        (Finset.univ.filter (fun l : ι => AdmissibleLong b B i j k l)).card := by
      calc S.card
          ≤ (K.biUnion (fun k =>
              (Finset.univ.filter (fun l : ι => AdmissibleLong b B i j k l)).image
                (fun l => (k, l)))).card := Finset.card_le_card hsub
        _ ≤ ∑ k ∈ K,
              ((Finset.univ.filter (fun l : ι => AdmissibleLong b B i j k l)).image
                (fun l => (k, l))).card := Finset.card_biUnion_le
        _ ≤ ∑ k ∈ K,
              (Finset.univ.filter (fun l : ι => AdmissibleLong b B i j k l)).card := by
            apply Finset.sum_le_sum
            intro k _
            exact Finset.card_image_le
    have hcard_real : (S.card : ℝ) ≤ ∑ k ∈ K,
        ((Finset.univ.filter (fun l : ι => AdmissibleLong b B i j k l)).card : ℝ) := by
      exact_mod_cast hcard_nat
    have hl_bound : ∀ k ∈ K,
        ((Finset.univ.filter (fun l : ι => AdmissibleLong b B i j k l)).card : ℝ) ≤ M := by
      intro k _
      have hsub_l : Finset.univ.filter (fun l : ι => AdmissibleLong b B i j k l) ⊆
          Finset.univ.filter (fun l : ι => cnorm3 (b l - (b k - (b i - b j))) ≤ 64 * B) := by
        intro l hl
        rw [Finset.mem_filter] at hl ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        have hnear := admissibleQuad_bl_near hl.2.1
        linarith
      have hle : ((Finset.univ.filter (fun l : ι => AdmissibleLong b B i j k l)).card : ℝ) ≤
          ((Finset.univ.filter (fun l : ι =>
            cnorm3 (b l - (b k - (b i - b j))) ≤ 64 * B)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub_l
      exact le_trans hle (hpack (b k - (b i - b j)))
    calc (S.card : ℝ)
        ≤ ∑ k ∈ K, ((Finset.univ.filter (fun l : ι => AdmissibleLong b B i j k l)).card : ℝ) :=
          hcard_real
      _ ≤ ∑ _k ∈ K, M := Finset.sum_le_sum hl_bound
      _ = (K.card : ℝ) * M := by simp
  -- Step 2: Bound K.card in both cases D ≤ 4 * B and D > 4 * B.
  by_cases hD : D ≤ 4 * B
  · have hK_sub : K ⊆ Finset.univ.filter (fun k : ι => cnorm3 (b k - b i) ≤ 64 * B) := by
      intro k hk
      rw [Finset.mem_filter] at hk ⊢
      rcases hk.2 with ⟨l, hadm⟩
      refine ⟨Finset.mem_univ _, ?_⟩
      have hdist := admissibleLong_bk_dist hadm
      linarith
    have hK_le : (K.card : ℝ) ≤ M := by
      have h1 : (K.card : ℝ) ≤
          ((Finset.univ.filter (fun k : ι => cnorm3 (b k - b i) ≤ 64 * B)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hK_sub
      exact le_trans h1 (hpack (b i))
    have hSM2 : (S.card : ℝ) ≤ M ^ 2 := by
      calc (S.card : ℝ) ≤ (K.card : ℝ) * M := hS_le_KM
        _ ≤ M * M := mul_le_mul_of_nonneg_right hK_le (by linarith)
        _ = M ^ 2 := by ring
    nlinarith only [hSM2, hD_nonneg, sq_nonneg M]
  · push Not at hD
    set d := b i - b j
    have hd_ne : d ≠ 0 := by
      intro h0
      have : D = 0 := by simp [D, d, h0, cnorm3, cnormSq3_expand]
      linarith
    set m : ℕ := Nat.ceil (4 * D) + 1
    let slice : Fin m → Finset ι := fun n =>
      K.filter (fun k => Nat.floor (cdot3 (b k - b i) (frameE2 d) + 2 * D) = n.val)
    have hK_cover : K ⊆ Finset.univ.biUnion slice := by
      intro k hk
      rw [Finset.mem_filter] at hk
      rcases hk.2 with ⟨l, hadm⟩
      have ⟨_, ht⟩ := admissibleLong_slab_coords hN hB (hb_sphere i) (hb_sphere j)
        (hb_cap i) (hb_cap j) hD hadm
      have ht_le : cdot3 (b k - b i) (frameE2 d) + 2 * D ≤ (Nat.ceil (4 * D) : ℝ) := by
        linarith [(abs_le.mp ht).2, Nat.le_ceil (4 * D)]
      have hfl_lt : Nat.floor (cdot3 (b k - b i) (frameE2 d) + 2 * D) < m := by
        have hfl_le : Nat.floor (cdot3 (b k - b i) (frameE2 d) + 2 * D) ≤ Nat.ceil (4 * D) := by
          simpa [Nat.floor_natCast] using Nat.floor_mono ht_le
        omega
      rw [Finset.mem_biUnion]
      refine ⟨⟨Nat.floor (cdot3 (b k - b i) (frameE2 d) + 2 * D), hfl_lt⟩, Finset.mem_univ _, ?_⟩
      rw [Finset.mem_filter]
      refine ⟨?_, rfl⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, l, hadm⟩
    have hslice_le : ∀ n : Fin m, ((slice n).card : ℝ) ≤ M := by
      intro n
      rcases (slice n).eq_empty_or_nonempty with hemp | ⟨k₀, hk₀⟩
      · rw [hemp]; simp; linarith
      · have hk₀_mem := hk₀
        rw [Finset.mem_filter] at hk₀_mem
        rcases hk₀_mem with ⟨hk₀K, hfl₀⟩
        rw [Finset.mem_filter] at hk₀K
        rcases hk₀K.2 with ⟨l₀, hadm₀⟩
        have ⟨hs₀, ht₀⟩ := admissibleLong_slab_coords hN hB (hb_sphere i) (hb_sphere j)
          (hb_cap i) (hb_cap j) hD hadm₀
        have hsub_n : slice n ⊆
            Finset.univ.filter (fun k : ι => cnorm3 (b k - b k₀) ≤ 64 * B) := by
          intro k hk
          rw [Finset.mem_filter] at hk ⊢
          rcases hk with ⟨hkK, hfl⟩
          rw [Finset.mem_filter] at hkK
          rcases hkK.2 with ⟨l, hadm⟩
          have ⟨hs, ht⟩ := admissibleLong_slab_coords hN hB (hb_sphere i) (hb_sphere j)
            (hb_cap i) (hb_cap j) hD hadm
          have hds : |cdot3 (b k - b k₀) (frameE1 d)| ≤ 8 * B := by
            have heq : cdot3 (b k - b k₀) (frameE1 d) =
                cdot3 (b k - b i) (frameE1 d) - cdot3 (b k₀ - b i) (frameE1 d) := by
              have hsub : b k - b k₀ = (b k - b i) - (b k₀ - b i) := by abel
              rw [hsub, cdot3_sub_left]
            rw [heq]
            calc |cdot3 (b k - b i) (frameE1 d) - cdot3 (b k₀ - b i) (frameE1 d)|
                ≤ |cdot3 (b k - b i) (frameE1 d)| + |cdot3 (b k₀ - b i) (frameE1 d)| :=
                  abs_sub _ _
              _ ≤ 4 * B + 4 * B := add_le_add hs hs₀
              _ = 8 * B := by ring
          have hdt : |cdot3 (b k - b k₀) (frameE2 d)| ≤ 1 := by
            have heq : cdot3 (b k - b k₀) (frameE2 d) =
                (cdot3 (b k - b i) (frameE2 d) + 2 * D) -
                (cdot3 (b k₀ - b i) (frameE2 d) + 2 * D) := by
              have hsub : b k - b k₀ = (b k - b i) - (b k₀ - b i) := by abel
              rw [hsub, cdot3_sub_left]
              ring
            have h1_lo : (n.val : ℝ) ≤ cdot3 (b k - b i) (frameE2 d) + 2 * D := by
              rw [← hfl]
              exact Nat.floor_le (by linarith [(abs_le.mp ht).1])
            have h1_hi : cdot3 (b k - b i) (frameE2 d) + 2 * D < (n.val : ℝ) + 1 := by
              rw [← hfl]
              exact Nat.lt_floor_add_one _
            have h0_lo : (n.val : ℝ) ≤ cdot3 (b k₀ - b i) (frameE2 d) + 2 * D := by
              rw [← hfl₀]
              exact Nat.floor_le (by linarith [(abs_le.mp ht₀).1])
            have h0_hi : cdot3 (b k₀ - b i) (frameE2 d) + 2 * D < (n.val : ℝ) + 1 := by
              rw [← hfl₀]
              exact Nat.lt_floor_add_one _
            rw [heq, abs_le]
            constructor <;> linarith
          have hdiam := spherical_slab_slice_diam_le hN hB (hb_sphere i) (hb_sphere j)
            (hb_cap i) (hb_cap j) hd_ne (hb_sphere k) (hb_sphere k₀)
            (hb_cap k) (hb_cap k₀) hds hdt
          refine ⟨Finset.mem_univ _, ?_⟩
          linarith
        have hle : ((slice n).card : ℝ) ≤
            ((Finset.univ.filter (fun k : ι => cnorm3 (b k - b k₀) ≤ 64 * B)).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub_n
        exact le_trans hle (hpack (b k₀))
    have hK_nat : K.card ≤ ∑ n : Fin m, (slice n).card :=
      le_trans (Finset.card_le_card hK_cover) Finset.card_biUnion_le
    have hK_real : (K.card : ℝ) ≤ (m : ℝ) * M := by
      have h1 : (K.card : ℝ) ≤ ∑ n : Fin m, ((slice n).card : ℝ) := by exact_mod_cast hK_nat
      calc (K.card : ℝ)
          ≤ ∑ n : Fin m, ((slice n).card : ℝ) := h1
        _ ≤ ∑ _n : Fin m, M := Finset.sum_le_sum (fun n _ => hslice_le n)
        _ = (m : ℝ) * M := by simp
    have hm_le : (m : ℝ) ≤ 6 * (1 + D) := by
      have hceil : (Nat.ceil (4 * D) : ℝ) < 4 * D + 1 := Nat.ceil_lt_add_one (by linarith)
      have hm_cast : (m : ℝ) = (Nat.ceil (4 * D) : ℝ) + 1 := by simp [m]
      linarith
    calc (S.card : ℝ)
        ≤ (K.card : ℝ) * M := hS_le_KM
      _ ≤ ((m : ℝ) * M) * M := mul_le_mul_of_nonneg_right hK_real (by linarith)
      _ = (m : ℝ) * M ^ 2 := by ring
      _ ≤ (6 * (1 + D)) * M ^ 2 := mul_le_mul_of_nonneg_right hm_le (sq_nonneg M)
      _ = 6 * M ^ 2 * (1 + D) := by ring

open scoped Classical in
/-- Weighted 3D Spherical Slab Counting Lemma covering BOTH `D ≤ 4 * B` and `D > 4 * B`. -/
theorem spherical_slab_weighted_count_all_D {ι : Type*} [Fintype ι]
    (b : ι → (Fin 3 → ℝ)) (N B M : ℝ)
    (hN : 0 < N) (hB : 1 ≤ B) (hM : 1 ≤ M)
    (hb_sphere : ∀ k : ι, cnormSq3 (b k) = N ^ 2)
    (hb_cap : ∀ k : ι, cnorm3 (b k - N • e3Vec) ≤ (1 / 4 : ℝ) * N)
    (hpack : ∀ y : Fin 3 → ℝ,
      ((Finset.univ.filter (fun k : ι => cnorm3 (b k - y) ≤ 64 * B)).card : ℝ) ≤ M)
    (i j : ι) :
    ∑ p : ι × ι,
      (if AdmissibleLong b B i j p.1 p.2 then
        ((if max (cnorm3 (b i - b p.1)) (cnorm3 (b j - b p.2)) ≤ 4 * B then (1 : ℝ) else 0) +
          1 / (1 + max (cnorm3 (b i - b j)) (cnorm3 (b p.1 - b p.2))))
      else 0) ≤ 7 * M ^ 2 := by
  have hsplit :
      (∑ p : ι × ι,
        (if AdmissibleLong b B i j p.1 p.2 then
          ((if max (cnorm3 (b i - b p.1)) (cnorm3 (b j - b p.2)) ≤ 4 * B then (1 : ℝ) else 0) +
            1 / (1 + max (cnorm3 (b i - b j)) (cnorm3 (b p.1 - b p.2))))
        else 0)) =
      (∑ p : ι × ι,
        if AdmissibleLong b B i j p.1 p.2 ∧
            max (cnorm3 (b i - b p.1)) (cnorm3 (b j - b p.2)) ≤ 4 * B
        then (1 : ℝ) else 0) +
      (∑ p : ι × ι,
        if AdmissibleLong b B i j p.1 p.2
        then 1 / (1 + max (cnorm3 (b i - b j)) (cnorm3 (b p.1 - b p.2))) else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _
    by_cases h1 : AdmissibleLong b B i j p.1 p.2 <;>
      by_cases h2 : max (cnorm3 (b i - b p.1)) (cnorm3 (b j - b p.2)) ≤ 4 * B <;>
      simp [h1, h2]
  rw [hsplit]
  -- Term 1 ≤ M^2
  have hT1 : (∑ p : ι × ι,
      if AdmissibleLong b B i j p.1 p.2 ∧
          max (cnorm3 (b i - b p.1)) (cnorm3 (b j - b p.2)) ≤ 4 * B
      then (1 : ℝ) else 0) ≤ M ^ 2 := by
    set Bi := Finset.univ.filter (fun k : ι => cnorm3 (b k - b i) ≤ 64 * B)
    set Bj := Finset.univ.filter (fun l : ι => cnorm3 (b l - b j) ≤ 64 * B)
    have hle1 : (∑ p : ι × ι,
        if AdmissibleLong b B i j p.1 p.2 ∧
            max (cnorm3 (b i - b p.1)) (cnorm3 (b j - b p.2)) ≤ 4 * B
        then (1 : ℝ) else 0) ≤
        ((Bi ×ˢ Bj).card : ℝ) := by
      have hcard_eq : (∑ p : ι × ι,
          if AdmissibleLong b B i j p.1 p.2 ∧
              max (cnorm3 (b i - b p.1)) (cnorm3 (b j - b p.2)) ≤ 4 * B
          then (1 : ℝ) else 0) =
          ((Finset.univ.filter (fun p : ι × ι =>
            AdmissibleLong b B i j p.1 p.2 ∧
            max (cnorm3 (b i - b p.1)) (cnorm3 (b j - b p.2)) ≤ 4 * B)).card : ℝ) := by
        simp [Finset.sum_boole]
      rw [hcard_eq]
      have hsub : Finset.univ.filter (fun p : ι × ι =>
          AdmissibleLong b B i j p.1 p.2 ∧
          max (cnorm3 (b i - b p.1)) (cnorm3 (b j - b p.2)) ≤ 4 * B) ⊆ Bi ×ˢ Bj := by
        intro p hp
        rw [Finset.mem_filter] at hp
        rw [Finset.mem_product]
        have hmax := hp.2.2
        have hp1 : cnorm3 (b p.1 - b i) ≤ 64 * B := by
          rw [cnorm3_sub_comm]
          have : cnorm3 (b i - b p.1) ≤ 4 * B := le_trans (le_max_left _ _) hmax
          linarith
        have hp2 : cnorm3 (b p.2 - b j) ≤ 64 * B := by
          rw [cnorm3_sub_comm]
          have : cnorm3 (b j - b p.2) ≤ 4 * B := le_trans (le_max_right _ _) hmax
          linarith
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp2⟩⟩
      exact_mod_cast Finset.card_le_card hsub
    have hBi : (Bi.card : ℝ) ≤ M := hpack (b i)
    have hBj : (Bj.card : ℝ) ≤ M := hpack (b j)
    have hprod : ((Bi ×ˢ Bj).card : ℝ) = (Bi.card : ℝ) * (Bj.card : ℝ) := by
      rw [Finset.card_product]; push_cast; rfl
    calc (∑ p : ι × ι,
          if AdmissibleLong b B i j p.1 p.2 ∧
              max (cnorm3 (b i - b p.1)) (cnorm3 (b j - b p.2)) ≤ 4 * B
          then (1 : ℝ) else 0)
        ≤ ((Bi ×ˢ Bj).card : ℝ) := hle1
      _ = (Bi.card : ℝ) * (Bj.card : ℝ) := hprod
      _ ≤ M * M := mul_le_mul hBi hBj (Nat.cast_nonneg _) (by linarith)
      _ = M ^ 2 := by ring
  -- Term 2 ≤ 6 * M^2
  have hT2 : (∑ p : ι × ι,
      if AdmissibleLong b B i j p.1 p.2
      then 1 / (1 + max (cnorm3 (b i - b j)) (cnorm3 (b p.1 - b p.2))) else 0) ≤ 6 * M ^ 2 := by
    set D := cnorm3 (b i - b j)
    have hD1_pos : 0 < 1 + D := by linarith [cnorm3_nonneg (b i - b j)]
    have hle_pt : ∀ p : ι × ι,
        (if AdmissibleLong b B i j p.1 p.2
          then 1 / (1 + max D (cnorm3 (b p.1 - b p.2))) else 0) ≤
        (if AdmissibleLong b B i j p.1 p.2 then 1 / (1 + D) else 0) := by
      intro p
      by_cases hp : AdmissibleLong b B i j p.1 p.2
      · simp only [hp, ↓reduceIte]
        exact one_div_le_one_div_of_le hD1_pos
          (by linarith [le_max_left D (cnorm3 (b p.1 - b p.2))])
      · simp [hp]
    have hsum_le : (∑ p : ι × ι,
          if AdmissibleLong b B i j p.1 p.2
          then 1 / (1 + max D (cnorm3 (b p.1 - b p.2))) else 0) ≤
        ∑ p : ι × ι, if AdmissibleLong b B i j p.1 p.2 then 1 / (1 + D) else 0 :=
      Finset.sum_le_sum (fun p _ => hle_pt p)
    have hsum_eq : (∑ p : ι × ι, if AdmissibleLong b B i j p.1 p.2 then 1 / (1 + D) else 0) =
        ((Finset.univ.filter (fun p : ι × ι => AdmissibleLong b B i j p.1 p.2)).card : ℝ) *
          (1 / (1 + D)) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcnt := spherical_slab_count_all_D b N B M hN hB hM hb_sphere hb_cap hpack i j
    calc (∑ p : ι × ι,
          if AdmissibleLong b B i j p.1 p.2
          then 1 / (1 + max D (cnorm3 (b p.1 - b p.2))) else 0)
        ≤ ∑ p : ι × ι, if AdmissibleLong b B i j p.1 p.2 then 1 / (1 + D) else 0 := hsum_le
      _ = ((Finset.univ.filter (fun p : ι × ι => AdmissibleLong b B i j p.1 p.2)).card : ℝ) *
            (1 / (1 + D)) := hsum_eq
      _ ≤ (6 * M ^ 2 * (1 + D)) * (1 / (1 + D)) :=
          mul_le_mul_of_nonneg_right hcnt (by positivity)
      _ = 6 * M ^ 2 := by field_simp
  linarith

/-! ## Part 4: Quadruple Marginalization Lemma & `I₁`, `I₂` Bounds -/

lemma sqrt_mul_le_avg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (x * y) ≤ (x + y) / 2 := by
  have hsq : Real.sqrt (x * y) ^ 2 ≤ ((x + y) / 2) ^ 2 := by
    rw [Real.sq_sqrt (mul_nonneg hx hy)]
    nlinarith only [sq_nonneg (x - y)]
  nlinarith only [hsq, Real.sqrt_nonneg (x * y), hx, hy]

/-- Lai–Xu quadruple marginalization lemma (unweighted): for symmetric nonnegative `a`
with row-sum bound `∑ k, ∑ l, a i j k l ≤ u i j`,
`∑ i j k l, √(q_i q_j q_k q_l) a_{ijkl} ≤ ∑ i j, q_i q_j u_{ij}`. -/
theorem marginalization_quadruple_bound {ι : Type*} [Fintype ι]
    (q : ι → ℝ) (a : ι → ι → ι → ι → ℝ) (u : ι → ι → ℝ)
    (hq : ∀ i : ι, 0 ≤ q i)
    (ha_nonneg : ∀ i j k l : ι, 0 ≤ a i j k l)
    (ha_symm : ∀ i j k l : ι, a i j k l = a k l i j)
    (hrow : ∀ i j : ι, ∑ k : ι, ∑ l : ι, a i j k l ≤ u i j) :
    ∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι,
      Real.sqrt (q i * q j * q k * q l) * a i j k l ≤
    ∑ i : ι, ∑ j : ι, q i * q j * u i j := by
  have hpt : ∀ i j k l : ι,
      Real.sqrt (q i * q j * q k * q l) * a i j k l ≤
      (q i * q j / 2) * a i j k l + (q k * q l / 2) * a i j k l := by
    intro i j k l
    have hmul : q i * q j * q k * q l = (q i * q j) * (q k * q l) := by ring
    rw [hmul]
    have ham := sqrt_mul_le_avg (mul_nonneg (hq i) (hq j)) (mul_nonneg (hq k) (hq l))
    have hle := mul_le_mul_of_nonneg_right ham (ha_nonneg i j k l)
    linarith
  have hsum_le :
      (∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι, Real.sqrt (q i * q j * q k * q l) * a i j k l) ≤
      (∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι, (q i * q j / 2) * a i j k l) +
      (∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι, (q k * q l / 2) * a i j k l) := by
    simp_rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => hpt i j k l
  have hswap :
      (∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι, (q k * q l / 2) * a i j k l) =
      (∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι, (q i * q j / 2) * a i j k l) := by
    calc (∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι, (q k * q l / 2) * a i j k l)
        = ∑ p : ι × ι, ∑ r : ι × ι, (q r.1 * q r.2 / 2) * a p.1 p.2 r.1 r.2 := by
          simp [Fintype.sum_prod_type]
      _ = ∑ r : ι × ι, ∑ p : ι × ι, (q r.1 * q r.2 / 2) * a p.1 p.2 r.1 r.2 := Finset.sum_comm
      _ = ∑ r : ι × ι, ∑ p : ι × ι, (q r.1 * q r.2 / 2) * a r.1 r.2 p.1 p.2 := by
          simp_rw [ha_symm]
      _ = ∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι, (q i * q j / 2) * a i j k l := by
          simp [Fintype.sum_prod_type]
  have hcomb :
      (∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι, (q i * q j / 2) * a i j k l) +
      (∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι, (q k * q l / 2) * a i j k l) =
      ∑ i : ι, ∑ j : ι, q i * q j * (∑ k : ι, ∑ l : ι, a i j k l) := by
    rw [hswap]
    simp_rw [← Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    ring
  calc (∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι, Real.sqrt (q i * q j * q k * q l) * a i j k l)
      ≤ ∑ i : ι, ∑ j : ι, q i * q j * (∑ k : ι, ∑ l : ι, a i j k l) := by
        linarith [hsum_le, hcomb]
    _ ≤ ∑ i : ι, ∑ j : ι, q i * q j * u i j := by
        apply Finset.sum_le_sum; intro i _
        apply Finset.sum_le_sum; intro j _
        exact mul_le_mul_of_nonneg_left (hrow i j) (mul_nonneg (hq i) (hq j))

/-- Lai–Xu quadruple marginalization lemma (weighted with `‖x_i‖ ‖x_l‖`): for symmetric
nonnegative `β` with row-sum bound `∑ k, ∑ l, β i j k l ≤ v i j`,
`∑ i j k l, √(q_i q_j q_k q_l) β_{ijkl} ‖x_i‖ ‖x_l‖ ≤ ∑ i j, q_i q_j ((‖x_i‖² + ‖x_j‖²)/2) v_{ij}`. -/
theorem marginalization_quadruple_weighted_bound {ι : Type*} [Fintype ι]
    (q : ι → ℝ) (x : ι → (Fin 3 → ℝ))
    (β : ι → ι → ι → ι → ℝ) (v : ι → ι → ℝ)
    (hq : ∀ i : ι, 0 ≤ q i)
    (hβ_nonneg : ∀ i j k l : ι, 0 ≤ β i j k l)
    (hβ_symm : ∀ i j k l : ι, β i j k l = β k l i j)
    (hrow : ∀ i j : ι, ∑ k : ι, ∑ l : ι, β i j k l ≤ v i j) :
    ∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι,
      Real.sqrt (q i * q j * q k * q l) * β i j k l * cnorm3 (x i) * cnorm3 (x l) ≤
    ∑ i : ι, ∑ j : ι, q i * q j * ((cnormSq3 (x i) + cnormSq3 (x j)) / 2) * v i j := by
  have hpt : ∀ i j k l : ι,
      Real.sqrt (q i * q j * q k * q l) * β i j k l * cnorm3 (x i) * cnorm3 (x l) ≤
      (q i * q j * cnormSq3 (x i) / 2) * β i j k l +
      (q k * q l * cnormSq3 (x l) / 2) * β i j k l := by
    intro i j k l
    set A := q i * q j * cnormSq3 (x i)
    set B := q k * q l * cnormSq3 (x l)
    have hA : 0 ≤ A := mul_nonneg (mul_nonneg (hq i) (hq j)) (cnormSq3_nonneg (x i))
    have hB : 0 ≤ B := mul_nonneg (mul_nonneg (hq k) (hq l)) (cnormSq3_nonneg (x l))
    have hq4 : 0 ≤ q i * q j * q k * q l :=
      mul_nonneg (mul_nonneg (mul_nonneg (hq i) (hq j)) (hq k)) (hq l)
    set L := Real.sqrt (q i * q j * q k * q l) * cnorm3 (x i) * cnorm3 (x l)
    have hL0 : 0 ≤ L :=
      mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (cnorm3_nonneg _)) (cnorm3_nonneg _)
    have hLsq : L ^ 2 = A * B := by
      simp only [L, A, B]
      rw [mul_pow, mul_pow, Real.sq_sqrt hq4, cnorm3_sq, cnorm3_sq]
      ring
    have hL_le : L ≤ (A + B) / 2 := by
      have hsq : L ^ 2 ≤ ((A + B) / 2) ^ 2 := by
        rw [hLsq]; nlinarith only [sq_nonneg (A - B)]
      nlinarith only [hsq, hL0, hA, hB]
    have hmul := mul_le_mul_of_nonneg_right hL_le (hβ_nonneg i j k l)
    have hrew : Real.sqrt (q i * q j * q k * q l) * β i j k l * cnorm3 (x i) * cnorm3 (x l) =
        L * β i j k l := by simp only [L]; ring
    rw [hrew]
    linarith
  have hsum_le :
      (∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι,
        Real.sqrt (q i * q j * q k * q l) * β i j k l * cnorm3 (x i) * cnorm3 (x l)) ≤
      (∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι, (q i * q j * cnormSq3 (x i) / 2) * β i j k l) +
      (∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι, (q k * q l * cnormSq3 (x l) / 2) * β i j k l) := by
    simp_rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => hpt i j k l
  have hswap :
      (∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι, (q k * q l * cnormSq3 (x l) / 2) * β i j k l) =
      (∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι, (q i * q j * cnormSq3 (x j) / 2) * β i j k l) := by
    calc (∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι, (q k * q l * cnormSq3 (x l) / 2) * β i j k l)
        = ∑ p : ι × ι, ∑ r : ι × ι,
            (q r.1 * q r.2 * cnormSq3 (x r.2) / 2) * β p.1 p.2 r.1 r.2 := by
          simp [Fintype.sum_prod_type]
      _ = ∑ r : ι × ι, ∑ p : ι × ι,
            (q r.1 * q r.2 * cnormSq3 (x r.2) / 2) * β p.1 p.2 r.1 r.2 := Finset.sum_comm
      _ = ∑ r : ι × ι, ∑ p : ι × ι,
            (q r.1 * q r.2 * cnormSq3 (x r.2) / 2) * β r.1 r.2 p.1 p.2 := by
          simp_rw [hβ_symm]
      _ = ∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι, (q i * q j * cnormSq3 (x j) / 2) * β i j k l := by
          simp [Fintype.sum_prod_type]
  have hcomb :
      (∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι, (q i * q j * cnormSq3 (x i) / 2) * β i j k l) +
      (∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι, (q k * q l * cnormSq3 (x l) / 2) * β i j k l) =
      ∑ i : ι, ∑ j : ι, q i * q j * ((cnormSq3 (x i) + cnormSq3 (x j)) / 2) *
        (∑ k : ι, ∑ l : ι, β i j k l) := by
    rw [hswap]
    simp_rw [← Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    ring
  calc (∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι,
        Real.sqrt (q i * q j * q k * q l) * β i j k l * cnorm3 (x i) * cnorm3 (x l))
      ≤ ∑ i : ι, ∑ j : ι, q i * q j * ((cnormSq3 (x i) + cnormSq3 (x j)) / 2) *
          (∑ k : ι, ∑ l : ι, β i j k l) := by linarith [hsum_le, hcomb]
    _ ≤ ∑ i : ι, ∑ j : ι, q i * q j * ((cnormSq3 (x i) + cnormSq3 (x j)) / 2) * v i j := by
        apply Finset.sum_le_sum; intro i _
        apply Finset.sum_le_sum; intro j _
        have hfac : 0 ≤ q i * q j * ((cnormSq3 (x i) + cnormSq3 (x j)) / 2) :=
          mul_nonneg (mul_nonneg (hq i) (hq j))
            (by linarith [cnormSq3_nonneg (x i), cnormSq3_nonneg (x j)])
        exact mul_le_mul_of_nonneg_left (hrow i j) hfac

open scoped Classical in
/-- `I₁` slab bound: `I₁ ≤ 6 * M ^ 2 * (2 + V)`. -/
theorem slab_I1_bound {ι : Type*} [Fintype ι]
    (b : ι → (Fin 3 → ℝ)) (q : ι → ℝ) (N B M : ℝ)
    (hN : 0 < N) (hB : 1 ≤ B) (hM : 1 ≤ M)
    (hq_nonneg : ∀ i : ι, 0 ≤ q i)
    (hq_sum : ∑ i : ι, q i = 1)
    (hb_sphere : ∀ k : ι, cnormSq3 (b k) = N ^ 2)
    (hb_cap : ∀ k : ι, cnorm3 (b k - N • e3Vec) ≤ (1 / 4 : ℝ) * N)
    (hpack : ∀ y : Fin 3 → ℝ,
      ((Finset.univ.filter (fun k : ι => cnorm3 (b k - y) ≤ 64 * B)).card : ℝ) ≤ M) :
    let c : Fin 3 → ℝ := fun ν => ∑ i : ι, q i * b i ν
    let V : ℝ := ∑ i : ι, q i * cnormSq3 (b i - c)
    ∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι,
      Real.sqrt (q i * q j * q k * q l) * (if AdmissibleLong b B i j k l then (1 : ℝ) else 0) ≤
    6 * M ^ 2 * (2 + V) := by
  dsimp only
  set c : Fin 3 → ℝ := fun ν => ∑ i : ι, q i * b i ν
  set V : ℝ := ∑ i : ι, q i * cnormSq3 (b i - c)
  let a : ι → ι → ι → ι → ℝ := fun i j k l => if AdmissibleLong b B i j k l then 1 else 0
  let u : ι → ι → ℝ := fun i j => 6 * M ^ 2 * (1 + cnorm3 (b i - b j))
  have ha_nonneg : ∀ i j k l : ι, 0 ≤ a i j k l := by
    intro i j k l; simp only [a]; split_ifs <;> norm_num
  have ha_symm : ∀ i j k l : ι, a i j k l = a k l i j := by
    intro i j k l; simp only [a, admissibleLong_symm]
  have hrow : ∀ i j : ι, ∑ k : ι, ∑ l : ι, a i j k l ≤ u i j := by
    intro i j
    have heq : (∑ k : ι, ∑ l : ι, a i j k l) =
        ((Finset.univ.filter (fun p : ι × ι => AdmissibleLong b B i j p.1 p.2)).card : ℝ) := by
      have h1 : (∑ k : ι, ∑ l : ι, a i j k l) =
          ∑ p : ι × ι, if AdmissibleLong b B i j p.1 p.2 then (1 : ℝ) else 0 := by
        exact (Fintype.sum_prod_type (fun p : ι × ι =>
          if AdmissibleLong b B i j p.1 p.2 then (1 : ℝ) else 0)).symm
      rw [h1]
      simp [Finset.sum_boole]
    rw [heq]
    exact spherical_slab_count_all_D b N B M hN hB hM hb_sphere hb_cap hpack i j
  have hmarg := marginalization_quadruple_bound q a u hq_nonneg ha_nonneg ha_symm hrow
  have hpair := pairwise_sq_dist_eq_two_variance b q hq_sum
  dsimp only at hpair
  have hlin_bound : ∑ i : ι, ∑ j : ι, q i * q j * (1 + cnorm3 (b i - b j)) ≤ 2 + V := by
    have hpt : ∀ i j : ι,
        q i * q j * (1 + cnorm3 (b i - b j)) ≤
        q i * q j * 2 + (1 / 2 : ℝ) * (q i * q j * cnormSq3 (b i - b j)) := by
      intro i j
      have h1 : cnorm3 (b i - b j) ≤ 1 + (1 / 2 : ℝ) * cnormSq3 (b i - b j) := by
        rw [← cnorm3_sq]
        nlinarith only [sq_nonneg (cnorm3 (b i - b j) - 1)]
      have hqij : 0 ≤ q i * q j := mul_nonneg (hq_nonneg i) (hq_nonneg j)
      nlinarith only [h1, hqij]
    have hsum1 : (∑ i : ι, ∑ j : ι, q i * q j * (1 + cnorm3 (b i - b j))) ≤
        (∑ i : ι, ∑ j : ι, q i * q j * 2) +
        (1 / 2 : ℝ) * (∑ i : ι, ∑ j : ι, q i * q j * cnormSq3 (b i - b j)) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpt i j
    have hconst : ∑ i : ι, ∑ j : ι, q i * q j * 2 = 2 := by
      have h1 : ∑ i : ι, ∑ j : ι, q i * q j * 2 = (∑ i : ι, q i) * (∑ j : ι, q j) * 2 := by
        simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
      rw [h1, hq_sum]; ring
    rw [hconst, hpair] at hsum1
    linarith
  have hu_eq : ∑ i : ι, ∑ j : ι, q i * q j * u i j =
      6 * M ^ 2 * ∑ i : ι, ∑ j : ι, q i * q j * (1 + cnorm3 (b i - b j)) := by
    simp only [u, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    ring
  calc (∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι,
        Real.sqrt (q i * q j * q k * q l) * a i j k l)
      ≤ ∑ i : ι, ∑ j : ι, q i * q j * u i j := hmarg
    _ = 6 * M ^ 2 * ∑ i : ι, ∑ j : ι, q i * q j * (1 + cnorm3 (b i - b j)) := hu_eq
    _ ≤ 6 * M ^ 2 * (2 + V) := mul_le_mul_of_nonneg_left hlin_bound (by positivity)

open scoped Classical in
/-- `I₂` slab bound: `I₂ ≤ 7 * M ^ 2 * V`. -/
theorem slab_I2_bound {ι : Type*} [Fintype ι]
    (b : ι → (Fin 3 → ℝ)) (q : ι → ℝ) (N B M : ℝ)
    (hN : 0 < N) (hB : 1 ≤ B) (hM : 1 ≤ M)
    (hq_nonneg : ∀ i : ι, 0 ≤ q i)
    (hq_sum : ∑ i : ι, q i = 1)
    (hb_sphere : ∀ k : ι, cnormSq3 (b k) = N ^ 2)
    (hb_cap : ∀ k : ι, cnorm3 (b k - N • e3Vec) ≤ (1 / 4 : ℝ) * N)
    (hpack : ∀ y : Fin 3 → ℝ,
      ((Finset.univ.filter (fun k : ι => cnorm3 (b k - y) ≤ 64 * B)).card : ℝ) ≤ M) :
    let c : Fin 3 → ℝ := fun ν => ∑ i : ι, q i * b i ν
    let V : ℝ := ∑ i : ι, q i * cnormSq3 (b i - c)
    ∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι,
      Real.sqrt (q i * q j * q k * q l) *
        (if AdmissibleLong b B i j k l then
          ((if max (cnorm3 (b i - b k)) (cnorm3 (b j - b l)) ≤ 4 * B then (1 : ℝ) else 0) +
            1 / (1 + max (cnorm3 (b i - b j)) (cnorm3 (b k - b l))))
        else 0) *
        cnorm3 (b i - c) * cnorm3 (b l - c) ≤
    7 * M ^ 2 * V := by
  dsimp only
  set c : Fin 3 → ℝ := fun ν => ∑ i : ι, q i * b i ν
  set V : ℝ := ∑ i : ι, q i * cnormSq3 (b i - c)
  let β : ι → ι → ι → ι → ℝ := fun i j k l =>
    if AdmissibleLong b B i j k l then
      ((if max (cnorm3 (b i - b k)) (cnorm3 (b j - b l)) ≤ 4 * B then (1 : ℝ) else 0) +
        1 / (1 + max (cnorm3 (b i - b j)) (cnorm3 (b k - b l))))
    else 0
  have hβ_nonneg : ∀ i j k l : ι, 0 ≤ β i j k l := by
    intro i j k l
    simp only [β]
    split_ifs
    · have hpos : 0 ≤ 1 + max (cnorm3 (b i - b j)) (cnorm3 (b k - b l)) := by
        linarith [le_max_left (cnorm3 (b i - b j)) (cnorm3 (b k - b l)),
          cnorm3_nonneg (b i - b j)]
      positivity
    · have hpos : 0 ≤ 1 + max (cnorm3 (b i - b j)) (cnorm3 (b k - b l)) := by
        linarith [le_max_left (cnorm3 (b i - b j)) (cnorm3 (b k - b l)),
          cnorm3_nonneg (b i - b j)]
      positivity
    · norm_num
  have hβ_symm : ∀ i j k l : ι, β i j k l = β k l i j := by
    intro i j k l
    simp only [β]
    have h1 : AdmissibleLong b B i j k l ↔ AdmissibleLong b B k l i j :=
      admissibleLong_symm b B i j k l
    have h2 : max (cnorm3 (b k - b i)) (cnorm3 (b l - b j)) =
        max (cnorm3 (b i - b k)) (cnorm3 (b j - b l)) := by
      rw [cnorm3_sub_comm (b k) (b i), cnorm3_sub_comm (b l) (b j)]
    have h3 : max (cnorm3 (b k - b l)) (cnorm3 (b i - b j)) =
        max (cnorm3 (b i - b j)) (cnorm3 (b k - b l)) := max_comm _ _
    simp only [h1, h2, h3]
  have hrow : ∀ i j : ι, ∑ k : ι, ∑ l : ι, β i j k l ≤ 7 * M ^ 2 := by
    intro i j
    have heq : (∑ k : ι, ∑ l : ι, β i j k l) =
        ∑ p : ι × ι, β i j p.1 p.2 := by simp [Fintype.sum_prod_type]
    rw [heq]
    exact spherical_slab_weighted_count_all_D b N B M hN hB hM hb_sphere hb_cap hpack i j
  have hmarg := marginalization_quadruple_weighted_bound q (fun i => b i - c) β
    (fun _ _ => 7 * M ^ 2) hq_nonneg hβ_nonneg hβ_symm hrow
  have hrhs : ∑ i : ι, ∑ j : ι,
      q i * q j * ((cnormSq3 (b i - c) + cnormSq3 (b j - c)) / 2) * (7 * M ^ 2) =
      7 * M ^ 2 * V := by
    have hsplit : ∑ i : ι, ∑ j : ι,
        q i * q j * ((cnormSq3 (b i - c) + cnormSq3 (b j - c)) / 2) * (7 * M ^ 2) =
        (7 * M ^ 2 / 2) * ((∑ i : ι, ∑ j : ι, (q i * cnormSq3 (b i - c)) * q j) +
          (∑ i : ι, ∑ j : ι, q i * (q j * cnormSq3 (b j - c)))) := by
      rw [mul_add]
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      ring
    have hA : ∑ i : ι, ∑ j : ι, (q i * cnormSq3 (b i - c)) * q j = V := by
      simp_rw [← Finset.mul_sum, hq_sum, mul_one]; rfl
    have hB' : ∑ i : ι, ∑ j : ι, q i * (q j * cnormSq3 (b j - c)) = V := by
      simp_rw [← Finset.mul_sum]
      rw [← Finset.sum_mul, hq_sum, one_mul]
    rw [hsplit, hA, hB']
    ring
  linarith

open scoped Classical in
/-- Combined `I₁` and `I₂` slab bounds. -/
theorem slab_I1_I2_bounds {ι : Type*} [Fintype ι]
    (b : ι → (Fin 3 → ℝ)) (q : ι → ℝ) (N B M : ℝ)
    (hN : 0 < N) (hB : 1 ≤ B) (hM : 1 ≤ M)
    (hq_nonneg : ∀ i : ι, 0 ≤ q i)
    (hq_sum : ∑ i : ι, q i = 1)
    (hb_sphere : ∀ k : ι, cnormSq3 (b k) = N ^ 2)
    (hb_cap : ∀ k : ι, cnorm3 (b k - N • e3Vec) ≤ (1 / 4 : ℝ) * N)
    (hpack : ∀ y : Fin 3 → ℝ,
      ((Finset.univ.filter (fun k : ι => cnorm3 (b k - y) ≤ 64 * B)).card : ℝ) ≤ M) :
    let c : Fin 3 → ℝ := fun ν => ∑ i : ι, q i * b i ν
    let V : ℝ := ∑ i : ι, q i * cnormSq3 (b i - c)
    (∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι,
      Real.sqrt (q i * q j * q k * q l) *
        (if AdmissibleLong b B i j k l then (1 : ℝ) else 0) ≤
      6 * M ^ 2 * (2 + V)) ∧
    (∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι,
      Real.sqrt (q i * q j * q k * q l) *
        (if AdmissibleLong b B i j k l then
          ((if max (cnorm3 (b i - b k)) (cnorm3 (b j - b l)) ≤ 4 * B then (1 : ℝ) else 0) +
            1 / (1 + max (cnorm3 (b i - b j)) (cnorm3 (b k - b l))))
        else 0) *
        cnorm3 (b i - c) * cnorm3 (b l - c) ≤
      7 * M ^ 2 * V) :=
  ⟨slab_I1_bound b q N B M hN hB hM hq_nonneg hq_sum hb_sphere hb_cap hpack,
   slab_I2_bound b q N B M hN hB hM hq_nonneg hq_sum hb_sphere hb_cap hpack⟩

end SphereDecoupling
