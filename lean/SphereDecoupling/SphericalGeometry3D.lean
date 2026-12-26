module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace SphereDecoupling

noncomputable section

/-! ## Core 3D Euclidean definitions (`Fin 3 → ℝ`) -/

def sdot (u v : Fin 3 → ℝ) : ℝ := ∑ ν : Fin 3, u ν * v ν

def snormSq (u : Fin 3 → ℝ) : ℝ := sdot u u

def snorm (u : Fin 3 → ℝ) : ℝ := Real.sqrt (snormSq u)

def refl3 (h x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  if snormSq h = 0 then x
  else fun ν => (2 * sdot h x / snormSq h) * h ν - x ν

def projPerp3 (h x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  if snormSq h = 0 then 0
  else fun ν => x ν - (sdot h x / snormSq h) * h ν

def phiVal (c M : Fin 3 → ℝ) : ℝ := sdot (M - c) M / snorm M

/-! ## Section 1: Basic 3D vector algebra & reflection splitting -/

lemma sdot_expand (u v : Fin 3 → ℝ) :
    sdot u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  simp [sdot, Fin.sum_univ_three]

lemma snormSq_expand (u : Fin 3 → ℝ) :
    snormSq u = u 0 * u 0 + u 1 * u 1 + u 2 * u 2 := by
  simp [snormSq, sdot, Fin.sum_univ_three]

lemma sdot_comm (u v : Fin 3 → ℝ) : sdot u v = sdot v u := by
  simp only [sdot_expand]; ring

lemma sdot_zero_left (v : Fin 3 → ℝ) : sdot 0 v = 0 := by
  simp [sdot_expand]

lemma sdot_zero_right (u : Fin 3 → ℝ) : sdot u 0 = 0 := by
  simp [sdot_expand]

lemma sdot_add_left (u v w : Fin 3 → ℝ) : sdot (u + v) w = sdot u w + sdot v w := by
  simp only [sdot_expand, Pi.add_apply]; ring

lemma sdot_add_right (u v w : Fin 3 → ℝ) : sdot u (v + w) = sdot u v + sdot u w := by
  simp only [sdot_expand, Pi.add_apply]; ring

lemma sdot_sub_left (u v w : Fin 3 → ℝ) : sdot (u - v) w = sdot u w - sdot v w := by
  simp only [sdot_expand, Pi.sub_apply]; ring

lemma sdot_sub_right (u v w : Fin 3 → ℝ) : sdot u (v - w) = sdot u v - sdot u w := by
  simp only [sdot_expand, Pi.sub_apply]; ring

lemma sdot_smul_left (a : ℝ) (u v : Fin 3 → ℝ) : sdot (a • u) v = a * sdot u v := by
  simp only [sdot_expand, Pi.smul_apply, smul_eq_mul]; ring

lemma sdot_smul_right (a : ℝ) (u v : Fin 3 → ℝ) : sdot u (a • v) = a * sdot u v := by
  simp only [sdot_expand, Pi.smul_apply, smul_eq_mul]; ring

lemma sdot_neg_left (u v : Fin 3 → ℝ) : sdot (-u) v = -sdot u v := by
  simp only [sdot_expand, Pi.neg_apply]; ring

lemma sdot_neg_right (u v : Fin 3 → ℝ) : sdot u (-v) = -sdot u v := by
  simp only [sdot_expand, Pi.neg_apply]; ring

lemma snormSq_nonneg (u : Fin 3 → ℝ) : 0 ≤ snormSq u := by
  rw [snormSq_expand]
  nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]

lemma snorm_nonneg (u : Fin 3 → ℝ) : 0 ≤ snorm u := Real.sqrt_nonneg _

lemma sq_snorm (u : Fin 3 → ℝ) : (snorm u) ^ 2 = snormSq u :=
  Real.sq_sqrt (snormSq_nonneg u)

lemma snormSq_zero : snormSq 0 = 0 := by
  simp [snormSq_expand]

lemma snorm_zero : snorm 0 = 0 := by
  simp [snorm, snormSq_zero]

lemma snormSq_eq_zero_iff (u : Fin 3 → ℝ) : snormSq u = 0 ↔ u = 0 := by
  constructor
  · intro h
    rw [snormSq_expand] at h
    have h0 : u 0 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]
    have h1 : u 1 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]
    have h2 : u 2 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]
    ext ν
    fin_cases ν
    · exact h0
    · exact h1
    · exact h2
  · rintro rfl; exact snormSq_zero

lemma snorm_eq_zero_iff (u : Fin 3 → ℝ) : snorm u = 0 ↔ u = 0 := by
  rw [snorm, Real.sqrt_eq_zero (snormSq_nonneg u), snormSq_eq_zero_iff]

lemma snormSq_pos_of_snorm_pos {u : Fin 3 → ℝ} (hu : 0 < snorm u) : 0 < snormSq u := by
  rw [← sq_snorm]
  positivity

lemma snormSq_smul (a : ℝ) (u : Fin 3 → ℝ) : snormSq (a • u) = a ^ 2 * snormSq u := by
  simp only [snormSq_expand, Pi.smul_apply, smul_eq_mul]; ring

lemma snorm_smul (a : ℝ) (u : Fin 3 → ℝ) : snorm (a • u) = |a| * snorm u := by
  rw [snorm, snormSq_smul, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq_eq_abs, ← snorm]

lemma snormSq_unit {u : Fin 3 → ℝ} (hu : 0 < snorm u) :
    snormSq ((snorm u)⁻¹ • u) = 1 := by
  rw [snormSq_smul, ← sq_snorm]
  have hne : snorm u ≠ 0 := ne_of_gt hu
  field_simp

lemma snorm_unit {u : Fin 3 → ℝ} (hu : 0 < snorm u) :
    snorm ((snorm u)⁻¹ • u) = 1 := by
  rw [snorm, snormSq_unit hu, Real.sqrt_one]

lemma snormSq_neg (u : Fin 3 → ℝ) : snormSq (-u) = snormSq u := by
  simp only [snormSq_expand, Pi.neg_apply]; ring

lemma snorm_neg (u : Fin 3 → ℝ) : snorm (-u) = snorm u := by
  simp only [snorm, snormSq_neg]

lemma snormSq_sub_comm (u v : Fin 3 → ℝ) : snormSq (u - v) = snormSq (v - u) := by
  simp only [snormSq_expand, Pi.sub_apply]; ring

lemma snorm_sub_comm (u v : Fin 3 → ℝ) : snorm (u - v) = snorm (v - u) := by
  simp only [snorm, snormSq_sub_comm]

lemma snormSq_add (u v : Fin 3 → ℝ) :
    snormSq (u + v) = snormSq u + 2 * sdot u v + snormSq v := by
  simp only [snormSq_expand, sdot_expand, Pi.add_apply]; ring

lemma snormSq_sub (u v : Fin 3 → ℝ) :
    snormSq (u - v) = snormSq u - 2 * sdot u v + snormSq v := by
  simp only [snormSq_expand, sdot_expand, Pi.sub_apply]; ring

lemma sdot_sq_le_snormSq_mul (u v : Fin 3 → ℝ) :
    (sdot u v) ^ 2 ≤ snormSq u * snormSq v := by
  rw [sdot_expand, snormSq_expand, snormSq_expand]
  nlinarith [sq_nonneg (u 0 * v 1 - u 1 * v 0),
    sq_nonneg (u 0 * v 2 - u 2 * v 0),
    sq_nonneg (u 1 * v 2 - u 2 * v 1)]

theorem snorm_sdot_le (u v : Fin 3 → ℝ) : |sdot u v| ≤ snorm u * snorm v := by
  have h1 : |sdot u v| = Real.sqrt ((sdot u v) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
  rw [h1, snorm, snorm, ← Real.sqrt_mul (snormSq_nonneg u)]
  exact Real.sqrt_le_sqrt (sdot_sq_le_snormSq_mul u v)

lemma snorm_add_le (u v : Fin 3 → ℝ) : snorm (u + v) ≤ snorm u + snorm v := by
  have hnonneg : 0 ≤ snorm u + snorm v := add_nonneg (snorm_nonneg u) (snorm_nonneg v)
  rw [← Real.sqrt_sq hnonneg, snorm]
  apply Real.sqrt_le_sqrt
  have hcs : sdot u v ≤ snorm u * snorm v := (le_abs_self _).trans (snorm_sdot_le u v)
  rw [snormSq_add]
  nlinarith [sq_snorm u, sq_snorm v]

lemma snorm_sub_le_add (u v : Fin 3 → ℝ) : snorm (u - v) ≤ snorm u + snorm v := by
  simpa [sub_eq_add_neg, snorm_neg] using snorm_add_le u (-v)

lemma abs_snorm_sub_le (u v : Fin 3 → ℝ) : |snorm u - snorm v| ≤ snorm (u - v) := by
  rw [abs_le]
  have h1 : snorm u ≤ snorm (u - v) + snorm v := by
    have := snorm_add_le (u - v) v
    simpa [sub_add_cancel] using this
  have h2 : snorm v ≤ snorm (v - u) + snorm u := by
    have := snorm_add_le (v - u) u
    simpa [sub_add_cancel] using this
  rw [snorm_sub_comm] at h2
  constructor <;> linarith

lemma refl3_of_ne_zero {h : Fin 3 → ℝ} (hh : snormSq h ≠ 0) (x : Fin 3 → ℝ) :
    refl3 h x = (2 * sdot h x / snormSq h) • h - x := by
  ext ν
  simp [refl3, hh]

lemma projPerp3_of_ne_zero {h : Fin 3 → ℝ} (hh : snormSq h ≠ 0) (x : Fin 3 → ℝ) :
    projPerp3 h x = x - (sdot h x / snormSq h) • h := by
  ext ν
  simp [projPerp3, hh]

theorem sdot_refl3_split (h x y : Fin 3 → ℝ) :
    sdot x y = sdot x (refl3 h y) + 2 * sdot (projPerp3 h x) (projPerp3 h y) := by
  by_cases hh : snormSq h = 0
  · simp [refl3, projPerp3, hh, sdot_zero_left]
  · rw [refl3_of_ne_zero hh, projPerp3_of_ne_zero hh, projPerp3_of_ne_zero hh]
    simp only [sdot_sub_left, sdot_sub_right, sdot_smul_left, sdot_smul_right]
    have hself : sdot h h = snormSq h := rfl
    rw [hself, sdot_comm x h]
    field_simp
    ring

lemma snormSq_refl3 (h x : Fin 3 → ℝ) : snormSq (refl3 h x) = snormSq x := by
  by_cases hh : snormSq h = 0
  · simp [refl3, hh]
  · rw [refl3_of_ne_zero hh, snormSq_sub, snormSq_smul, sdot_smul_left]
    field_simp
    ring

theorem snorm_refl3 (h x : Fin 3 → ℝ) : snorm (refl3 h x) = snorm x := by
  simp only [snorm, snormSq_refl3]

lemma snormSq_projPerp3_le (h x : Fin 3 → ℝ) : snormSq (projPerp3 h x) ≤ snormSq x := by
  by_cases hh : snormSq h = 0
  · simp [projPerp3, hh, snormSq_zero, snormSq_nonneg]
  · have hpos : 0 < snormSq h := lt_of_le_of_ne (snormSq_nonneg h) (Ne.symm hh)
    rw [projPerp3_of_ne_zero hh, snormSq_sub, snormSq_smul, sdot_smul_right, sdot_comm x h]
    have hdiff :
        snormSq x - (snormSq x - 2 * (sdot h x / snormSq h * sdot h x) +
          (sdot h x / snormSq h) ^ 2 * snormSq h) = (sdot h x) ^ 2 / snormSq h := by
      field_simp
      ring
    have hnn : 0 ≤ (sdot h x) ^ 2 / snormSq h := div_nonneg (sq_nonneg _) (le_of_lt hpos)
    linarith

theorem snorm_projPerp3_le (h x : Fin 3 → ℝ) : snorm (projPerp3 h x) ≤ snorm x :=
  Real.sqrt_le_sqrt (snormSq_projPerp3_le h x)

theorem projPerp3_sub_self (h d : Fin 3 → ℝ) : projPerp3 h d = projPerp3 h (d - h) := by
  by_cases hh : snormSq h = 0
  · simp [projPerp3, hh]
  · ext ν
    simp only [projPerp3, hh, ↓reduceIte, Pi.sub_apply, sdot_sub_right]
    have hhh : sdot h h = snormSq h := rfl
    rw [hhh]
    field_simp
    ring

/-! ## Section 2: Exact 3D Spherical Polarization Identities -/

theorem spherical_pol_hv (z₁ z₂ z₃ z₄ : Fin 3 → ℝ) (N : ℝ)
    (heq : z₁ - z₂ = z₃ - z₄) :
    2 * sdot (z₁ - z₂) (z₁ - z₃) =
      (snormSq z₁ - N ^ 2) - (snormSq z₂ - N ^ 2) -
      (snormSq z₃ - N ^ 2) + (snormSq z₄ - N ^ 2) := by
  have h0 : z₁ 0 - z₂ 0 = z₃ 0 - z₄ 0 := congr_fun heq 0
  have h1 : z₁ 1 - z₂ 1 = z₃ 1 - z₄ 1 := congr_fun heq 1
  have h2 : z₁ 2 - z₂ 2 = z₃ 2 - z₄ 2 := congr_fun heq 2
  have hz40 : z₄ 0 = z₂ 0 + z₃ 0 - z₁ 0 := by linarith
  have hz41 : z₄ 1 = z₂ 1 + z₃ 1 - z₁ 1 := by linarith
  have hz42 : z₄ 2 = z₂ 2 + z₃ 2 - z₁ 2 := by linarith
  simp only [sdot_expand, snormSq_expand, Pi.sub_apply, hz40, hz41, hz42]
  ring

theorem spherical_pol_hv_bound (z₁ z₂ z₃ z₄ : Fin 3 → ℝ) (N B : ℝ)
    (heq : z₁ - z₂ = z₃ - z₄)
    (h1 : |snormSq z₁ - N ^ 2| ≤ B) (h2 : |snormSq z₂ - N ^ 2| ≤ B)
    (h3 : |snormSq z₃ - N ^ 2| ≤ B) (h4 : |snormSq z₄ - N ^ 2| ≤ B) :
    |sdot (z₁ - z₂) (z₁ - z₃)| ≤ 2 * B := by
  have hid := spherical_pol_hv z₁ z₂ z₃ z₄ N heq
  rw [abs_le] at h1 h2 h3 h4 ⊢
  constructor <;> linarith

theorem spherical_pol_mh (z₁ z₂ z₃ z₄ : Fin 3 → ℝ) (N : ℝ)
    (heq : z₁ - z₂ = z₃ - z₄) :
    4 * sdot (((1 : ℝ) / 2) • (z₁ + z₄)) (z₁ - z₂) =
      (snormSq z₁ - N ^ 2) - (snormSq z₂ - N ^ 2) +
      (snormSq z₃ - N ^ 2) - (snormSq z₄ - N ^ 2) := by
  have h0 : z₁ 0 - z₂ 0 = z₃ 0 - z₄ 0 := congr_fun heq 0
  have h1 : z₁ 1 - z₂ 1 = z₃ 1 - z₄ 1 := congr_fun heq 1
  have h2 : z₁ 2 - z₂ 2 = z₃ 2 - z₄ 2 := congr_fun heq 2
  have hz40 : z₄ 0 = z₂ 0 + z₃ 0 - z₁ 0 := by linarith
  have hz41 : z₄ 1 = z₂ 1 + z₃ 1 - z₁ 1 := by linarith
  have hz42 : z₄ 2 = z₂ 2 + z₃ 2 - z₁ 2 := by linarith
  simp only [sdot_expand, snormSq_expand, Pi.smul_apply, Pi.add_apply, Pi.sub_apply,
    smul_eq_mul, hz40, hz41, hz42]
  ring

theorem spherical_pol_mh_bound (z₁ z₂ z₃ z₄ : Fin 3 → ℝ) (N B : ℝ)
    (heq : z₁ - z₂ = z₃ - z₄)
    (h1 : |snormSq z₁ - N ^ 2| ≤ B) (h2 : |snormSq z₂ - N ^ 2| ≤ B)
    (h3 : |snormSq z₃ - N ^ 2| ≤ B) (h4 : |snormSq z₄ - N ^ 2| ≤ B) :
    |sdot (((1 : ℝ) / 2) • (z₁ + z₄)) (z₁ - z₂)| ≤ B := by
  have hid := spherical_pol_mh z₁ z₂ z₃ z₄ N heq
  rw [abs_le] at h1 h2 h3 h4 ⊢
  constructor <;> linarith

theorem spherical_pol_mv (z₁ z₂ z₃ z₄ : Fin 3 → ℝ) (N : ℝ)
    (heq : z₁ - z₂ = z₃ - z₄) :
    4 * sdot (((1 : ℝ) / 2) • (z₁ + z₄)) (z₁ - z₃) =
      (snormSq z₁ - N ^ 2) + (snormSq z₂ - N ^ 2) -
      (snormSq z₃ - N ^ 2) - (snormSq z₄ - N ^ 2) := by
  have h0 : z₁ 0 - z₂ 0 = z₃ 0 - z₄ 0 := congr_fun heq 0
  have h1 : z₁ 1 - z₂ 1 = z₃ 1 - z₄ 1 := congr_fun heq 1
  have h2 : z₁ 2 - z₂ 2 = z₃ 2 - z₄ 2 := congr_fun heq 2
  have hz40 : z₄ 0 = z₂ 0 + z₃ 0 - z₁ 0 := by linarith
  have hz41 : z₄ 1 = z₂ 1 + z₃ 1 - z₁ 1 := by linarith
  have hz42 : z₄ 2 = z₂ 2 + z₃ 2 - z₁ 2 := by linarith
  simp only [sdot_expand, snormSq_expand, Pi.smul_apply, Pi.add_apply, Pi.sub_apply,
    smul_eq_mul, hz40, hz41, hz42]
  ring

theorem spherical_pol_mv_bound (z₁ z₂ z₃ z₄ : Fin 3 → ℝ) (N B : ℝ)
    (heq : z₁ - z₂ = z₃ - z₄)
    (h1 : |snormSq z₁ - N ^ 2| ≤ B) (h2 : |snormSq z₂ - N ^ 2| ≤ B)
    (h3 : |snormSq z₃ - N ^ 2| ≤ B) (h4 : |snormSq z₄ - N ^ 2| ≤ B) :
    |sdot (((1 : ℝ) / 2) • (z₁ + z₄)) (z₁ - z₃)| ≤ B := by
  have hid := spherical_pol_mv z₁ z₂ z₃ z₄ N heq
  rw [abs_le] at h1 h2 h3 h4 ⊢
  constructor <;> linarith

/-! ## Section 3: Exact Spherical Chord Identity & Midpoint Properties -/

theorem spherical_chord_identity_left (bᵢ bₗ c : Fin 3 → ℝ) (N : ℝ)
    (hbᵢ : snormSq bᵢ = N ^ 2) :
    2 * sdot (bᵢ - c) (((1 : ℝ) / 2) • (bᵢ + bₗ)) =
      sdot (bᵢ - c) (bₗ - c) + (N ^ 2 - snormSq c) := by
  rw [sdot_smul_right, sdot_sub_left, sdot_add_right, sdot_add_right,
    sdot_sub_left, sdot_sub_right, sdot_sub_right]
  have hbi : sdot bᵢ bᵢ = N ^ 2 := hbᵢ
  have hcc : sdot c c = snormSq c := rfl
  rw [hbi, hcc, sdot_comm c bᵢ, sdot_comm c bₗ]
  ring

theorem spherical_chord_identity_right (bᵢ bₗ c : Fin 3 → ℝ) (N : ℝ)
    (hbₗ : snormSq bₗ = N ^ 2) :
    2 * sdot (bₗ - c) (((1 : ℝ) / 2) • (bᵢ + bₗ)) =
      sdot (bᵢ - c) (bₗ - c) + (N ^ 2 - snormSq c) := by
  rw [add_comm bᵢ bₗ, sdot_comm (bᵢ - c) (bₗ - c)]
  exact spherical_chord_identity_left bₗ bᵢ c N hbₗ

theorem spherical_midpoint_norm_sq (bᵢ bₗ : Fin 3 → ℝ) (N : ℝ)
    (hbᵢ : snormSq bᵢ = N ^ 2) (hbₗ : snormSq bₗ = N ^ 2) :
    snormSq (((1 : ℝ) / 2) • (bᵢ + bₗ)) = N ^ 2 - snormSq (bᵢ - bₗ) / 4 := by
  rw [snormSq_smul, snormSq_add, snormSq_sub, hbᵢ, hbₗ]
  ring

theorem spherical_midpoint_norm_ge (bᵢ bₗ : Fin 3 → ℝ) (N ρ₀ : ℝ)
    (hN : 0 ≤ N) (hρ0 : 0 ≤ ρ₀) (hρ1 : ρ₀ ≤ 1 / 4)
    (hbᵢ : snormSq bᵢ = N ^ 2) (hbₗ : snormSq bₗ = N ^ 2)
    (hdist : snorm (bᵢ - bₗ) ≤ 2 * ρ₀ * N) :
    N / 2 ≤ snorm (((1 : ℝ) / 2) • (bᵢ + bₗ)) := by
  have hsq : snormSq (bᵢ - bₗ) ≤ (2 * ρ₀ * N) ^ 2 := by
    rw [← sq_snorm]
    exact pow_le_pow_left₀ (snorm_nonneg _) hdist 2
  have hmid := spherical_midpoint_norm_sq bᵢ bₗ N hbᵢ hbₗ
  have hge : (N / 2) ^ 2 ≤ snormSq (((1 : ℝ) / 2) • (bᵢ + bₗ)) := by
    rw [hmid]
    have hρsq : ρ₀ ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := pow_le_pow_left₀ hρ0 hρ1 2
    nlinarith [sq_nonneg N]
  rw [← Real.sqrt_sq (by linarith : 0 ≤ N / 2), snorm]
  exact Real.sqrt_le_sqrt hge

theorem spherical_phi_eq_norm_sub (c M : Fin 3 → ℝ) :
    phiVal c M = snorm M - sdot c M / snorm M := by
  unfold phiVal
  by_cases hM : snorm M = 0
  · simp [hM]
  · rw [sdot_sub_left]
    have hMM : sdot M M = (snorm M) ^ 2 := (sq_snorm M).symm
    rw [hMM]
    field_simp

theorem spherical_chord_dot_eq_phi_left (bᵢ bₗ c : Fin 3 → ℝ) (N : ℝ)
    (hbᵢ : snormSq bᵢ = N ^ 2) (hbₗ : snormSq bₗ = N ^ 2) :
    sdot (bᵢ - c) ((snorm (((1 : ℝ) / 2) • (bᵢ + bₗ)))⁻¹ • (((1 : ℝ) / 2) • (bᵢ + bₗ))) =
      phiVal c (((1 : ℝ) / 2) • (bᵢ + bₗ)) := by
  set M := ((1 : ℝ) / 2) • (bᵢ + bₗ)
  unfold phiVal
  rw [sdot_smul_right, inv_mul_eq_div]
  congr 1
  have hdiff : sdot (bᵢ - c) M = sdot (M - c) M := by
    simp only [M, sdot_sub_left, sdot_smul_left, sdot_smul_right, sdot_add_left, sdot_add_right]
    have h1 : sdot bᵢ bᵢ = N ^ 2 := hbᵢ
    have h2 : sdot bₗ bₗ = N ^ 2 := hbₗ
    rw [h1, h2, sdot_comm bₗ bᵢ]
    ring
  exact hdiff

theorem spherical_chord_dot_eq_phi_right (bᵢ bₗ c : Fin 3 → ℝ) (N : ℝ)
    (hbᵢ : snormSq bᵢ = N ^ 2) (hbₗ : snormSq bₗ = N ^ 2) :
    sdot (bₗ - c) ((snorm (((1 : ℝ) / 2) • (bᵢ + bₗ)))⁻¹ • (((1 : ℝ) / 2) • (bᵢ + bₗ))) =
      phiVal c (((1 : ℝ) / 2) • (bᵢ + bₗ)) := by
  rw [add_comm bᵢ bₗ]
  exact spherical_chord_dot_eq_phi_left bₗ bᵢ c N hbₗ hbᵢ

theorem spherical_chord_prod_eq_phi_sq (bᵢ bₗ c : Fin 3 → ℝ) (N : ℝ)
    (hbᵢ : snormSq bᵢ = N ^ 2) (hbₗ : snormSq bₗ = N ^ 2) :
    let M := ((1 : ℝ) / 2) • (bᵢ + bₗ)
    sdot (bᵢ - c) ((snorm M)⁻¹ • M) * sdot (bₗ - c) ((snorm M)⁻¹ • M) = (phiVal c M) ^ 2 := by
  intro M
  rw [spherical_chord_dot_eq_phi_left bᵢ bₗ c N hbᵢ hbₗ,
    spherical_chord_dot_eq_phi_right bᵢ bₗ c N hbᵢ hbₗ, sq]

lemma spherical_unit_diff_le (M₁ M₂ : Fin 3 → ℝ)
    (h1 : 0 < snorm M₁) (h2 : 0 < snorm M₂) :
    snorm ((snorm M₁)⁻¹ • M₁ - (snorm M₂)⁻¹ • M₂) ≤
      2 * snorm (M₁ - M₂) / (snorm M₁ + snorm M₂) := by
  set r₁ := snorm M₁
  set r₂ := snorm M₂
  set u₁ := r₁⁻¹ • M₁
  set u₂ := r₂⁻¹ • M₂
  have hr12 : 0 < r₁ + r₂ := add_pos h1 h2
  have hRHS_nn : 0 ≤ 2 * snorm (M₁ - M₂) / (r₁ + r₂) :=
    div_nonneg (mul_nonneg (by norm_num) (snorm_nonneg _)) (le_of_lt hr12)
  rw [← Real.sqrt_sq hRHS_nn, snorm]
  apply Real.sqrt_le_sqrt
  have hu1 : snormSq u₁ = 1 := snormSq_unit h1
  have hu2 : snormSq u₂ = 1 := snormSq_unit h2
  have ht : -1 ≤ sdot u₁ u₂ := by
    have hcs := snorm_sdot_le u₁ u₂
    rw [snorm_unit h1, snorm_unit h2, mul_one] at hcs
    exact (abs_le.mp hcs).1
  have hdot : sdot M₁ M₂ = r₁ * r₂ * sdot u₁ u₂ := by
    simp only [u₁, u₂, sdot_smul_left, sdot_smul_right]
    have h1ne : r₁ ≠ 0 := ne_of_gt h1
    have h2ne : r₂ ≠ 0 := ne_of_gt h2
    field_simp
  have hid :
      4 * snormSq (M₁ - M₂) - (r₁ + r₂) ^ 2 * snormSq (u₁ - u₂) =
        2 * (1 + sdot u₁ u₂) * (r₁ - r₂) ^ 2 := by
    rw [snormSq_sub M₁ M₂, snormSq_sub u₁ u₂, hu1, hu2, ← sq_snorm M₁, ← sq_snorm M₂, hdot]
    ring
  have hnn : 0 ≤ 4 * snormSq (M₁ - M₂) - (r₁ + r₂) ^ 2 * snormSq (u₁ - u₂) := by
    rw [hid]
    have h1t : 0 ≤ 1 + sdot u₁ u₂ := by linarith
    positivity
  rw [div_pow, mul_pow, sq_snorm]
  rw [le_div_iff₀ (pow_pos hr12 2)]
  nlinarith

theorem spherical_phi_diff_le_two_B (M₁ M₂ c : Fin 3 → ℝ) (N B : ℝ)
    (hN : 0 < N)
    (hM1 : N / 2 ≤ snorm M₁) (hM2 : N / 2 ≤ snorm M₂)
    (hdiff : snorm (M₁ - M₂) ≤ B)
    (hmid : snorm (c - ((1 : ℝ) / 2) • (M₁ + M₂)) ≤ N / 2) :
    |phiVal c M₁ - phiVal c M₂| ≤ 2 * B := by
  have h1pos : 0 < snorm M₁ := by linarith
  have h2pos : 0 < snorm M₂ := by linarith
  set r₁ := snorm M₁
  set r₂ := snorm M₂
  set u₁ := r₁⁻¹ • M₁
  set u₂ := r₂⁻¹ • M₂
  have hM1u : sdot M₁ u₁ = r₁ := by
    rw [sdot_smul_right]
    have : sdot M₁ M₁ = r₁ ^ 2 := (sq_snorm M₁).symm
    rw [this]
    have hne : r₁ ≠ 0 := ne_of_gt h1pos
    field_simp
  have hM2u : sdot M₂ u₂ = r₂ := by
    rw [sdot_smul_right]
    have : sdot M₂ M₂ = r₂ ^ 2 := (sq_snorm M₂).symm
    rw [this]
    have hne : r₂ ≠ 0 := ne_of_gt h2pos
    field_simp
  have hM1u2 : sdot M₁ u₂ = r₁ * sdot u₁ u₂ := by
    have hM1eq : M₁ = r₁ • u₁ := by
      simp only [u₁, smul_smul, mul_inv_cancel₀ (ne_of_gt h1pos), one_smul]
    conv_lhs => rw [hM1eq]
    rw [sdot_smul_left]
  have hM2u1 : sdot M₂ u₁ = r₂ * sdot u₁ u₂ := by
    have hM2eq : M₂ = r₂ • u₂ := by
      simp only [u₂, smul_smul, mul_inv_cancel₀ (ne_of_gt h2pos), one_smul]
    conv_lhs => rw [hM2eq]
    rw [sdot_smul_left, sdot_comm]
  have hident :
      phiVal c M₁ - phiVal c M₂ =
        (1 / 2 : ℝ) * (r₁ - r₂) * (1 + sdot u₁ u₂) -
          sdot (c - ((1 : ℝ) / 2) • (M₁ + M₂)) (u₁ - u₂) := by
    rw [spherical_phi_eq_norm_sub c M₁, spherical_phi_eq_norm_sub c M₂]
    have hc1 : sdot c M₁ / r₁ = sdot c u₁ := by
      rw [sdot_smul_right, inv_mul_eq_div]
    have hc2 : sdot c M₂ / r₂ = sdot c u₂ := by
      rw [sdot_smul_right, inv_mul_eq_div]
    rw [hc1, hc2, sdot_sub_left c, sdot_sub_right c, sdot_smul_left ((1 : ℝ) / 2),
      sdot_add_left M₁ M₂, sdot_sub_right M₁, sdot_sub_right M₂, hM1u, hM2u, hM1u2, hM2u1]
    ring
  rw [hident]
  have hu_cs : |sdot u₁ u₂| ≤ 1 := by
    have := snorm_sdot_le u₁ u₂
    rwa [snorm_unit h1pos, snorm_unit h2pos, mul_one] at this
  have h1t_nn : 0 ≤ 1 + sdot u₁ u₂ := by linarith [(abs_le.mp hu_cs).1]
  have h1t_le : 1 + sdot u₁ u₂ ≤ 2 := by linarith [(abs_le.mp hu_cs).2]
  have hterm1 : |(1 / 2 : ℝ) * (r₁ - r₂) * (1 + sdot u₁ u₂)| ≤ B := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), abs_of_nonneg h1t_nn]
    have hr_diff : |r₁ - r₂| ≤ B := (abs_snorm_sub_le M₁ M₂).trans hdiff
    nlinarith [abs_nonneg (r₁ - r₂)]
  have hudiff : snorm (u₁ - u₂) ≤ 2 * B / N := by
    have h1 := spherical_unit_diff_le M₁ M₂ h1pos h2pos
    have hsum : N ≤ r₁ + r₂ := by linarith
    have hstep1 : 2 * snorm (M₁ - M₂) / (r₁ + r₂) ≤ 2 * B / (r₁ + r₂) :=
      div_le_div_of_nonneg_right (by linarith) (by linarith)
    have hB_nn : 0 ≤ B := le_trans (snorm_nonneg _) hdiff
    have hstep2 : 2 * B / (r₁ + r₂) ≤ 2 * B / N :=
      div_le_div_of_nonneg_left (by linarith) hN hsum
    exact h1.trans (hstep1.trans hstep2)
  have hterm2 : |sdot (c - ((1 : ℝ) / 2) • (M₁ + M₂)) (u₁ - u₂)| ≤ B := by
    have hcs := snorm_sdot_le (c - ((1 : ℝ) / 2) • (M₁ + M₂)) (u₁ - u₂)
    have hmul :
        snorm (c - ((1 : ℝ) / 2) • (M₁ + M₂)) * snorm (u₁ - u₂) ≤ (N / 2) * (2 * B / N) :=
      mul_le_mul hmid hudiff (snorm_nonneg _) (by linarith)
    have hsimp : (N / 2) * (2 * B / N) = B := by field_simp
    linarith
  calc |(1 / 2 : ℝ) * (r₁ - r₂) * (1 + sdot u₁ u₂) -
          sdot (c - ((1 : ℝ) / 2) • (M₁ + M₂)) (u₁ - u₂)|
      ≤ |(1 / 2 : ℝ) * (r₁ - r₂) * (1 + sdot u₁ u₂)| +
          |sdot (c - ((1 : ℝ) / 2) • (M₁ + M₂)) (u₁ - u₂)| := abs_sub _ _
    _ ≤ B + B := add_le_add hterm1 hterm2
    _ = 2 * B := by ring

/-! ## Section 4: 3D Reflection Operator Norm Bounds & Unconditional 3x3 Gram Norm Lemma -/

lemma refl3_eq_unit {h : Fin 3 → ℝ} (hh : 0 < snorm h) (y : Fin 3 → ℝ) :
    refl3 h y = (2 * sdot ((snorm h)⁻¹ • h) y) • ((snorm h)⁻¹ • h) - y := by
  have hsq_pos : 0 < snormSq h := snormSq_pos_of_snorm_pos hh
  have hsq_ne : snormSq h ≠ 0 := ne_of_gt hsq_pos
  have hne : snorm h ≠ 0 := ne_of_gt hh
  rw [refl3_of_ne_zero hsq_ne, sdot_smul_left, smul_smul]
  congr 1
  congr 1
  rw [← sq_snorm]
  field_simp

lemma gram_det3_identity (u w y : Fin 3 → ℝ) :
    (snormSq u * snormSq w - (sdot u w) ^ 2) * snormSq y -
      (snormSq u * (sdot w y) ^ 2 + snormSq w * (sdot u y) ^ 2 -
        2 * sdot u w * sdot u y * sdot w y) =
      (u 0 * (w 1 * y 2 - w 2 * y 1) - u 1 * (w 0 * y 2 - w 2 * y 0) +
        u 2 * (w 0 * y 1 - w 1 * y 0)) ^ 2 := by
  simp only [snormSq_expand, sdot_expand]
  ring

lemma unit_proj_diff_normSq_le (u w y : Fin 3 → ℝ)
    (hu : snormSq u = 1) (hw : snormSq w = 1) :
    snormSq ((sdot u y) • u - (sdot w y) • w) ≤ (1 - (sdot u w) ^ 2) * snormSq y := by
  have hgram := gram_det3_identity u w y
  rw [hu, hw] at hgram
  have hexp :
      snormSq ((sdot u y) • u - (sdot w y) • w) =
        (sdot u y) ^ 2 + (sdot w y) ^ 2 - 2 * sdot u w * sdot u y * sdot w y := by
    rw [snormSq_sub, snormSq_smul, snormSq_smul, sdot_smul_left, sdot_smul_right, hu, hw]
    ring
  rw [hexp]
  nlinarith [sq_nonneg (u 0 * (w 1 * y 2 - w 2 * y 1) - u 1 * (w 0 * y 2 - w 2 * y 0) +
    u 2 * (w 0 * y 1 - w 1 * y 0))]

lemma one_sub_unit_sdot_sq_le (h d : Fin 3 → ℝ)
    (hh : 0 < snorm h) (hd : 0 < snorm d) :
    1 - (sdot ((snorm h)⁻¹ • h) ((snorm d)⁻¹ • d)) ^ 2 ≤ snormSq (h - d) / snormSq d := by
  have hhsq : 0 < snormSq h := snormSq_pos_of_snorm_pos hh
  have hdsq : 0 < snormSq d := snormSq_pos_of_snorm_pos hd
  rw [sdot_smul_left, sdot_smul_right]
  have hprod : ((snorm h)⁻¹ * ((snorm d)⁻¹ * sdot h d)) ^ 2 =
      (sdot h d) ^ 2 / (snormSq h * snormSq d) := by
    rw [← sq_snorm h, ← sq_snorm d]
    have h1 : snorm h ≠ 0 := ne_of_gt hh
    have h2 : snorm d ≠ 0 := ne_of_gt hd
    field_simp
  rw [hprod]
  have hdiff :
      snormSq (h - d) / snormSq d - (1 - (sdot h d) ^ 2 / (snormSq h * snormSq d)) =
        (snormSq h - sdot h d) ^ 2 / (snormSq h * snormSq d) := by
    rw [snormSq_sub]
    have h1 : snormSq h ≠ 0 := ne_of_gt hhsq
    have h2 : snormSq d ≠ 0 := ne_of_gt hdsq
    field_simp
    ring
  have hnn : 0 ≤ (snormSq h - sdot h d) ^ 2 / (snormSq h * snormSq d) := by positivity
  linarith

lemma snorm_refl3_sub_le (h d y : Fin 3 → ℝ) (B : ℝ)
    (hd : 0 < snorm d) (hh : 0 < snorm h) (hdiff : snorm (h - d) ≤ B) :
    snorm (refl3 h y - refl3 d y) ≤ (2 * B / snorm d) * snorm y := by
  set u := (snorm h)⁻¹ • h
  set w := (snorm d)⁻¹ • d
  have hvec : refl3 h y - refl3 d y = (2 : ℝ) • ((sdot u y) • u - (sdot w y) • w) := by
    rw [refl3_eq_unit hh y, refl3_eq_unit hd y]
    ext ν
    simp only [u, w, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hvec, snorm_smul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hB_nn : 0 ≤ B := le_trans (snorm_nonneg _) hdiff
  have hstep1 : snormSq ((sdot u y) • u - (sdot w y) • w) ≤ (B / snorm d) ^ 2 * snormSq y := by
    have ha := unit_proj_diff_normSq_le u w y (snormSq_unit hh) (snormSq_unit hd)
    have hb := one_sub_unit_sdot_sq_le h d hh hd
    have hc : snormSq (h - d) / snormSq d ≤ (B / snorm d) ^ 2 := by
      rw [div_pow, sq_snorm d, ← sq_snorm (h - d)]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (snorm_nonneg _) hdiff 2)
        (le_of_lt (snormSq_pos_of_snorm_pos hd))
    exact ha.trans (mul_le_mul_of_nonneg_right (hb.trans hc) (snormSq_nonneg y))
  have hstep2 : snorm ((sdot u y) • u - (sdot w y) • w) ≤ (B / snorm d) * snorm y := by
    have hRHS_nn : 0 ≤ (B / snorm d) * snorm y :=
      mul_nonneg (div_nonneg hB_nn (le_of_lt hd)) (snorm_nonneg y)
    rw [← Real.sqrt_sq hRHS_nn, snorm]
    apply Real.sqrt_le_sqrt
    rw [mul_pow, sq_snorm]
    exact hstep1
  have hmul : 2 * ((B / snorm d) * snorm y) = (2 * B / snorm d) * snorm y := by ring
  linarith

theorem reflection_diff_bilinear_bound (h d x y : Fin 3 → ℝ) (B : ℝ)
    (hd : 0 < snorm d) (hh : 0 < snorm h) (hdiff : snorm (h - d) ≤ B) :
    |sdot x (refl3 h y - refl3 d y)| ≤ (2 * B / snorm d) * snorm x * snorm y := by
  have hcs := snorm_sdot_le x (refl3 h y - refl3 d y)
  have hnorm := snorm_refl3_sub_le h d y B hd hh hdiff
  have hmul := mul_le_mul_of_nonneg_left hnorm (snorm_nonneg x)
  linarith

/-- Symmetric 3D Gram operator `y ↦ (u·y)u + (v·y)v + (w·y)w - y`. -/
def gramOp3 (u v w y : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (sdot u y) • u + (sdot v y) • v + (sdot w y) • w - y

private lemma gram_quad_bound (a b c : ℝ) (z : Fin 3 → ℝ) :
    |2 * a * z 0 * z 1 + 2 * b * z 1 * z 2 + 2 * c * z 0 * z 2| ≤
      (|a| + |b| + |c|) * snormSq z := by
  rw [snormSq_expand]
  have h01 : 2 * |z 0| * |z 1| ≤ z 0 * z 0 + z 1 * z 1 := by
    nlinarith [sq_nonneg (|z 0| - |z 1|), sq_abs (z 0), sq_abs (z 1)]
  have h12 : 2 * |z 1| * |z 2| ≤ z 1 * z 1 + z 2 * z 2 := by
    nlinarith [sq_nonneg (|z 1| - |z 2|), sq_abs (z 1), sq_abs (z 2)]
  have h02 : 2 * |z 0| * |z 2| ≤ z 0 * z 0 + z 2 * z 2 := by
    nlinarith [sq_nonneg (|z 0| - |z 2|), sq_abs (z 0), sq_abs (z 2)]
  have htri :
      |2 * a * z 0 * z 1 + 2 * b * z 1 * z 2 + 2 * c * z 0 * z 2| ≤
        |a| * (2 * |z 0| * |z 1|) + |b| * (2 * |z 1| * |z 2|) +
          |c| * (2 * |z 0| * |z 2|) := by
    have h1 := abs_add_le (2 * a * z 0 * z 1 + 2 * b * z 1 * z 2) (2 * c * z 0 * z 2)
    have h2 := abs_add_le (2 * a * z 0 * z 1) (2 * b * z 1 * z 2)
    have h3 : |2 * a * z 0 * z 1| + |2 * b * z 1 * z 2| + |2 * c * z 0 * z 2| =
        |a| * (2 * |z 0| * |z 1|) + |b| * (2 * |z 1| * |z 2|) +
          |c| * (2 * |z 0| * |z 2|) := by
      simp only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    linarith
  have hterm :
      |a| * (2 * |z 0| * |z 1|) + |b| * (2 * |z 1| * |z 2|) + |c| * (2 * |z 0| * |z 2|) ≤
        |a| * (z 0 * z 0 + z 1 * z 1) + |b| * (z 1 * z 1 + z 2 * z 2) +
          |c| * (z 0 * z 0 + z 2 * z 2) := by
    gcongr
  have hfinal :
      |a| * (z 0 * z 0 + z 1 * z 1) + |b| * (z 1 * z 1 + z 2 * z 2) +
          |c| * (z 0 * z 0 + z 2 * z 2) ≤
        (|a| + |b| + |c|) * (z 0 * z 0 + z 1 * z 1 + z 2 * z 2) := by
    nlinarith [abs_nonneg a, abs_nonneg b, abs_nonneg c,
      mul_self_nonneg (z 0), mul_self_nonneg (z 1), mul_self_nonneg (z 2)]
  exact htri.trans (hterm.trans hfinal)

private lemma snormSq_ofLp_eq_norm_sq (v : EuclideanSpace ℝ (Fin 3)) :
    snormSq (WithLp.ofLp v) = ‖v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, snormSq_expand, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  ring

private lemma inner_toLp_eq_sdot (a : EuclideanSpace ℝ (Fin 3)) (b : Fin 3 → ℝ) :
    inner ℝ a (WithLp.toLp 2 b) = sdot (WithLp.ofLp a) b := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, sdot, Fin.sum_univ_three]
  ring

theorem gram_3x3_bilinear_bound (u v w x y : Fin 3 → ℝ)
    (hu : snormSq u = 1) (hv : snormSq v = 1) (hw : snormSq w = 1) :
    |sdot x (gramOp3 u v w y)| ≤
      (|sdot u v| + |sdot v w| + |sdot u w|) * snorm x * snorm y := by
  set s := |sdot u v| + |sdot v w| + |sdot u w|
  have hs_nn : 0 ≤ s := by positivity
  let B : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j =>
      match j with
      | ⟨0, _⟩ => u i
      | ⟨1, _⟩ => v i
      | ⟨2, _⟩ => w i
  let M1 : Matrix (Fin 3) (Fin 3) ℝ := B * B.transpose
  let M2 : Matrix (Fin 3) (Fin 3) ℝ := B.transpose * B
  have hM1 : M1.IsHermitian := by
    show (B * B.transpose).conjTranspose = B * B.transpose
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hM2 : M2.IsHermitian := by
    show (B.transpose * B).conjTranspose = B.transpose * B
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hM1_mulVec : ∀ z : Fin 3 → ℝ, M1.mulVec z = (sdot u z) • u + (sdot v z) • v + (sdot w z) • w := by
    intro z
    ext i
    simp only [M1, B, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.of_apply, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sdot_expand]
    ring
  have hM2_quad : ∀ z : Fin 3 → ℝ,
      sdot z (M2.mulVec z) - snormSq z =
        2 * sdot u v * z 0 * z 1 + 2 * sdot v w * z 1 * z 2 + 2 * sdot u w * z 0 * z 2 := by
    intro z
    have hM2_00 : M2 0 0 = 1 := by
      simpa [M2, B, Matrix.mul_apply, Matrix.transpose_apply, snormSq_expand, Fin.sum_univ_three] using hu
    have hM2_11 : M2 1 1 = 1 := by
      simpa [M2, B, Matrix.mul_apply, Matrix.transpose_apply, snormSq_expand, Fin.sum_univ_three] using hv
    have hM2_22 : M2 2 2 = 1 := by
      simpa [M2, B, Matrix.mul_apply, Matrix.transpose_apply, snormSq_expand, Fin.sum_univ_three] using hw
    have hM2_01 : M2 0 1 = sdot u v := by
      simp [M2, B, Matrix.mul_apply, sdot_expand, Fin.sum_univ_three]
    have hM2_10 : M2 1 0 = sdot u v := by
      simp [M2, B, Matrix.mul_apply, sdot_expand, Fin.sum_univ_three]; ring
    have hM2_12 : M2 1 2 = sdot v w := by
      simp [M2, B, Matrix.mul_apply, sdot_expand, Fin.sum_univ_three]
    have hM2_21 : M2 2 1 = sdot v w := by
      simp [M2, B, Matrix.mul_apply, sdot_expand, Fin.sum_univ_three]; ring
    have hM2_02 : M2 0 2 = sdot u w := by
      simp [M2, B, Matrix.mul_apply, sdot_expand, Fin.sum_univ_three]
    have hM2_20 : M2 2 0 = sdot u w := by
      simp [M2, B, Matrix.mul_apply, sdot_expand, Fin.sum_univ_three]; ring
    simp only [sdot_expand, snormSq_expand, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      hM2_00, hM2_11, hM2_22, hM2_01, hM2_10, hM2_12, hM2_21, hM2_02, hM2_20]
    ring
  have heig_eq : hM1.eigenvalues = hM2.eigenvalues :=
    (hM1.eigenvalues_eq_eigenvalues_iff hM2).mpr (Matrix.charpoly_mul_comm B B.transpose)
  have heig_bound : ∀ i : Fin 3, |hM1.eigenvalues i - 1| ≤ s := by
    intro i
    rw [heig_eq]
    set z : Fin 3 → ℝ := WithLp.ofLp (hM2.eigenvectorBasis i)
    have hz_sq : snormSq z = 1 := by
      rw [snormSq_ofLp_eq_norm_sq, hM2.eigenvectorBasis.orthonormal.1 i, one_pow]
    have hev : hM2.eigenvalues i = sdot z (M2.mulVec z) := by
      have := hM2.eigenvalues_eq i
      simpa [z, star_trivial, dotProduct, sdot] using this
    rw [hev, ← hz_sq, hM2_quad z]
    simpa [s, hz_sq] using gram_quad_bound (sdot u v) (sdot v w) (sdot u w) z
  let e : Fin 3 → Fin 3 → ℝ := fun i => WithLp.ofLp (hM1.eigenvectorBasis i)
  have hy_decomp : y = ∑ i : Fin 3, (sdot (e i) y) • e i := by
    have hrepr := hM1.eigenvectorBasis.sum_repr' (WithLp.toLp 2 y)
    have hfun := congr_arg WithLp.ofLp hrepr
    ext ν
    have hν := congr_fun hfun ν
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, inner_toLp_eq_sdot] at hν
    exact hν.symm
  have hgram_decomp :
      gramOp3 u v w y = ∑ i : Fin 3, ((hM1.eigenvalues i - 1) * sdot (e i) y) • e i := by
    have hA : gramOp3 u v w y = M1.mulVec y - y := by
      rw [gramOp3, hM1_mulVec]
    rw [hA]
    conv_lhs => rw [hy_decomp]
    rw [Matrix.mulVec_sum]
    have hterm : ∀ i : Fin 3,
        M1.mulVec ((sdot (e i) y) • e i) = (hM1.eigenvalues i * sdot (e i) y) • e i := by
      intro i
      rw [Matrix.mulVec_smul, hM1.mulVec_eigenvectorBasis i, smul_smul, mul_comm]
    simp_rw [hterm]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ext ν
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hsdot_decomp :
      sdot x (gramOp3 u v w y) =
        ∑ i : Fin 3, (hM1.eigenvalues i - 1) * sdot (e i) x * sdot (e i) y := by
    rw [hgram_decomp]
    simp only [Fin.sum_univ_three, sdot_add_right, sdot_smul_right]
    rw [sdot_comm x (e 0), sdot_comm x (e 1), sdot_comm x (e 2)]
    ring
  let cx : Fin 3 → ℝ := fun i => |sdot (e i) x|
  let cy : Fin 3 → ℝ := fun i => |sdot (e i) y|
  have hcx_sq : snormSq cx = snormSq x := by
    have hparseval := hM1.eigenvectorBasis.repr.norm_map (WithLp.toLp 2 x)
    have hsq : ‖hM1.eigenvectorBasis.repr (WithLp.toLp 2 x)‖ ^ 2 = ‖WithLp.toLp 2 x‖ ^ 2 := by
      rw [hparseval]
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hsq
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, OrthonormalBasis.repr_apply_apply,
      inner_toLp_eq_sdot] at hsq
    simp only [sq] at hsq
    rw [snormSq_expand, snormSq_expand]
    simp only [cx, e, abs_mul_abs_self]
    exact hsq
  have hcy_sq : snormSq cy = snormSq y := by
    have hparseval := hM1.eigenvectorBasis.repr.norm_map (WithLp.toLp 2 y)
    have hsq : ‖hM1.eigenvectorBasis.repr (WithLp.toLp 2 y)‖ ^ 2 = ‖WithLp.toLp 2 y‖ ^ 2 := by
      rw [hparseval]
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hsq
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, OrthonormalBasis.repr_apply_apply,
      inner_toLp_eq_sdot] at hsq
    simp only [sq] at hsq
    rw [snormSq_expand, snormSq_expand]
    simp only [cy, e, abs_mul_abs_self]
    exact hsq
  have hcx_norm : snorm cx = snorm x := by simp only [snorm, hcx_sq]
  have hcy_norm : snorm cy = snorm y := by simp only [snorm, hcy_sq]
  have hcs_c : sdot cx cy ≤ snorm x * snorm y := by
    have h1 := (le_abs_self (sdot cx cy)).trans (snorm_sdot_le cx cy)
    rwa [hcx_norm, hcy_norm] at h1
  calc |sdot x (gramOp3 u v w y)|
      = |∑ i : Fin 3, (hM1.eigenvalues i - 1) * sdot (e i) x * sdot (e i) y| := by
        rw [hsdot_decomp]
    _ ≤ ∑ i : Fin 3, |(hM1.eigenvalues i - 1) * sdot (e i) x * sdot (e i) y| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin 3, s * (cx i * cy i) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [abs_mul, abs_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_right (heig_bound i) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    _ = s * sdot cx cy := by
        rw [← Finset.mul_sum]; rfl
    _ ≤ s * (snorm x * snorm y) := mul_le_mul_of_nonneg_left hcs_c hs_nn
    _ = s * snorm x * snorm y := by ring

/-! ## Thin-Rectangle Dot-Product Bounds & Crowning Exports -/

lemma dot_vhat_dhat_bound (h d v : Fin 3 → ℝ) (B : ℝ)
    (hB : 1 ≤ B) (hd_pos : 0 < snorm d)
    (hv_ge : 3 * B ≤ snorm v) (hhd : snorm (h - d) ≤ B) (hhv : |sdot h v| ≤ 2 * B) :
    |sdot ((snorm v)⁻¹ • v) ((snorm d)⁻¹ • d)| ≤ (5 / 3 : ℝ) * B / snorm d := by
  have hv_pos : 0 < snorm v := by linarith
  have hdecomp : sdot v d = sdot h v - sdot v (h - d) := by
    rw [sdot_sub_right, sdot_comm h v]; ring
  have hnum : |sdot v d| ≤ 2 * B + snorm v * B := by
    rw [hdecomp]
    have h1 := abs_sub (sdot h v) (sdot v (h - d))
    have h2 : |sdot v (h - d)| ≤ snorm v * B :=
      (snorm_sdot_le v (h - d)).trans (mul_le_mul_of_nonneg_left hhd (snorm_nonneg v))
    linarith
  have h1 : |sdot ((snorm v)⁻¹ • v) ((snorm d)⁻¹ • d)| = |sdot v d| / (snorm v * snorm d) := by
    rw [sdot_smul_left, sdot_smul_right, abs_mul, abs_mul,
      abs_of_pos (inv_pos.mpr hv_pos), abs_of_pos (inv_pos.mpr hd_pos)]
    field_simp
  rw [h1, div_le_div_iff₀ (mul_pos hv_pos hd_pos) hd_pos]
  nlinarith [mul_pos hv_pos hd_pos]

lemma dot_vhat_Mhat_bound (v m M : Fin 3 → ℝ) (B D N : ℝ)
    (hB : 1 ≤ B) (hD_pos : 0 < D) (hDN : D ≤ N / 2) (hMN : N / 2 ≤ snorm M)
    (hv_ge : 3 * B ≤ snorm v) (hmM : snorm (M - m) ≤ B / 2) (hmv : |sdot m v| ≤ B) :
    |sdot ((snorm v)⁻¹ • v) ((snorm M)⁻¹ • M)| ≤ (5 / 6 : ℝ) * B / D := by
  have hv_pos : 0 < snorm v := by linarith
  have hM_pos : 0 < snorm M := by linarith
  have hDM : D ≤ snorm M := hDN.trans hMN
  have hdecomp : sdot v M = sdot m v + sdot v (M - m) := by
    rw [sdot_sub_right, sdot_comm m v]; ring
  have hnum : |sdot v M| ≤ B + snorm v * (B / 2) := by
    rw [hdecomp]
    have h1 := abs_add_le (sdot m v) (sdot v (M - m))
    have h2 : |sdot v (M - m)| ≤ snorm v * (B / 2) :=
      (snorm_sdot_le v (M - m)).trans (mul_le_mul_of_nonneg_left hmM (snorm_nonneg v))
    linarith
  have h1 : |sdot ((snorm v)⁻¹ • v) ((snorm M)⁻¹ • M)| = |sdot v M| / (snorm v * snorm M) := by
    rw [sdot_smul_left, sdot_smul_right, abs_mul, abs_mul,
      abs_of_pos (inv_pos.mpr hv_pos), abs_of_pos (inv_pos.mpr hM_pos)]
    field_simp
  rw [h1, div_le_div_iff₀ (mul_pos hv_pos hM_pos) hD_pos]
  have h3le : 3 ≤ snorm v := by linarith
  have hstep : |sdot v M| ≤ (5 / 6 : ℝ) * B * snorm v := by nlinarith
  nlinarith [mul_nonneg (by positivity : 0 ≤ (5 / 6 : ℝ) * B) (le_of_lt hv_pos)]

lemma dot_dhat_Mhat_bound (h d m M : Fin 3 → ℝ) (B N : ℝ)
    (hB : 1 ≤ B) (hd_gt : 2 * B < snorm d) (hDN : snorm d ≤ N / 2) (hMN : N / 2 ≤ snorm M)
    (hhd : snorm (h - d) ≤ B) (hmM : snorm (M - m) ≤ B / 2) (hmh : |sdot m h| ≤ B) :
    |sdot ((snorm d)⁻¹ • d) ((snorm M)⁻¹ • M)| ≤ (9 / 4 : ℝ) * B / snorm d := by
  have hd_pos : 0 < snorm d := by linarith
  have hM_pos : 0 < snorm M := by linarith
  have hDM : snorm d ≤ snorm M := hDN.trans hMN
  have hM_gt2 : 2 < snorm M := by linarith
  have hh_le : snorm h ≤ (3 / 2 : ℝ) * snorm d := by
    have htri := snorm_add_le (h - d) d
    have heq : (h - d) + d = h := sub_add_cancel h d
    rw [heq] at htri
    linarith
  have hdecomp : sdot d M = sdot m h + sdot h (M - m) - sdot (h - d) M := by
    rw [sdot_sub_right, sdot_sub_left, sdot_comm m h]; ring
  have hnum : |sdot d M| ≤ B + snorm h * (B / 2) + B * snorm M := by
    rw [hdecomp]
    have h1 := abs_sub (sdot m h + sdot h (M - m)) (sdot (h - d) M)
    have h2 := abs_add_le (sdot m h) (sdot h (M - m))
    have h3 : |sdot h (M - m)| ≤ snorm h * (B / 2) :=
      (snorm_sdot_le h (M - m)).trans (mul_le_mul_of_nonneg_left hmM (snorm_nonneg h))
    have h4 : |sdot (h - d) M| ≤ B * snorm M :=
      (snorm_sdot_le (h - d) M).trans (mul_le_mul_of_nonneg_right hhd (snorm_nonneg M))
    linarith
  have h1 : |sdot ((snorm d)⁻¹ • d) ((snorm M)⁻¹ • M)| = |sdot d M| / (snorm d * snorm M) := by
    rw [sdot_smul_left, sdot_smul_right, abs_mul, abs_mul,
      abs_of_pos (inv_pos.mpr hd_pos), abs_of_pos (inv_pos.mpr hM_pos)]
    field_simp
  rw [h1, div_le_div_iff₀ (mul_pos hd_pos hM_pos) hd_pos]
  have hterm1 : B * snorm d ≤ (1 / 2 : ℝ) * B * snorm d * snorm M := by
    have hBd : 0 < B * snorm d := mul_pos (by linarith) hd_pos
    nlinarith
  have hterm2 : snorm h * (B / 2) * snorm d ≤ (3 / 4 : ℝ) * B * snorm d * snorm M := by
    have hB_pos : 0 < B := by linarith
    have ha : snorm h * (B / 2) ≤ (3 / 4 : ℝ) * B * snorm d := by nlinarith
    have hb : (3 / 4 : ℝ) * B * snorm d * snorm d ≤ (3 / 4 : ℝ) * B * snorm d * snorm M := by
      nlinarith
    nlinarith
  have hterm3 : B * snorm M * snorm d = B * snorm d * snorm M := by ring
  nlinarith

theorem thin_rectangle_E2_bound (h v d m M x y : Fin 3 → ℝ) (r R N B : ℝ)
    (hB : 1 ≤ B) (hr : 4 * B < r) (hR : r ≤ R)
    (hD_ge : R - 2 * B ≤ snorm d) (hD_le : snorm d ≤ N / 2)
    (hM_ge : N / 2 ≤ snorm M) (hv_ge : r - B ≤ snorm v)
    (hhd : snorm (h - d) ≤ B) (hmM : snorm (M - m) ≤ B / 2)
    (hhv : |sdot h v| ≤ 2 * B) (hmh : |sdot m h| ≤ B) (hmv : |sdot m v| ≤ B) :
    let M_hat := (snorm M)⁻¹ • M
    |sdot x (refl3 v y + refl3 d y + (2 * sdot M_hat y) • M_hat)| ≤
      ((19 / 2 : ℝ) * B / snorm d) * snorm x * snorm y := by
  intro M_hat
  have hd_gt : 2 * B < snorm d := by linarith
  have hd_pos : 0 < snorm d := by linarith
  have hv_3B : 3 * B ≤ snorm v := by linarith
  have hv_pos : 0 < snorm v := by linarith
  have hM_pos : 0 < snorm M := by linarith
  set v_hat := (snorm v)⁻¹ • v
  set d_hat := (snorm d)⁻¹ • d
  have hvec :
      refl3 v y + refl3 d y + (2 * sdot M_hat y) • M_hat =
        (2 : ℝ) • gramOp3 v_hat d_hat M_hat y := by
    rw [refl3_eq_unit hv_pos y, refl3_eq_unit hd_pos y, gramOp3]
    ext ν
    simp only [v_hat, d_hat, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hvec, sdot_smul_right, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hgram := gram_3x3_bilinear_bound v_hat d_hat M_hat x y
    (snormSq_unit hv_pos) (snormSq_unit hd_pos) (snormSq_unit hM_pos)
  have hvd : |sdot v_hat d_hat| ≤ (5 / 3 : ℝ) * B / snorm d :=
    dot_vhat_dhat_bound h d v B hB hd_pos hv_3B hhd hhv
  have hdm : |sdot d_hat M_hat| ≤ (9 / 4 : ℝ) * B / snorm d :=
    dot_dhat_Mhat_bound h d m M B N hB hd_gt hD_le hM_ge hhd hmM hmh
  have hvm : |sdot v_hat M_hat| ≤ (5 / 6 : ℝ) * B / snorm d :=
    dot_vhat_Mhat_bound v m M B (snorm d) N hB hd_pos hD_le hM_ge hv_3B hmM hmv
  have hsum :
      |sdot v_hat d_hat| + |sdot d_hat M_hat| + |sdot v_hat M_hat| ≤ (19 / 4 : ℝ) * B / snorm d := by
    have hfrac :
        (5 / 3 : ℝ) * B / snorm d + (9 / 4 : ℝ) * B / snorm d + (5 / 6 : ℝ) * B / snorm d =
          (19 / 4 : ℝ) * B / snorm d := by ring
    linarith
  have hstep :
      2 * |sdot x (gramOp3 v_hat d_hat M_hat y)| ≤
        2 * (((19 / 4 : ℝ) * B / snorm d) * snorm x * snorm y) := by
    have h1 := mul_le_mul_of_nonneg_left hgram (by norm_num : (0 : ℝ) ≤ 2)
    have h2 :
        (|sdot v_hat d_hat| + |sdot d_hat M_hat| + |sdot v_hat M_hat|) * snorm x * snorm y ≤
          ((19 / 4 : ℝ) * B / snorm d) * snorm x * snorm y :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hsum (snorm_nonneg x)) (snorm_nonneg y)
    linarith
  have hmul2 :
      2 * (((19 / 4 : ℝ) * B / snorm d) * snorm x * snorm y) =
        ((19 / 2 : ℝ) * B / snorm d) * snorm x * snorm y := by ring
  linarith

/-- Combined 3D reflection kernel `K~ = x · (S_h y + S_v y + 2 (M̂·y) M̂)`. -/
def tildeK (h v M x y : Fin 3 → ℝ) : ℝ :=
  let M_hat := (snorm M)⁻¹ • M
  sdot x (refl3 h y + refl3 v y + (2 * sdot M_hat y) • M_hat)

lemma tildeK_eq (h v M x y : Fin 3 → ℝ) :
    let M_hat := (snorm M)⁻¹ • M
    tildeK h v M x y =
      sdot x (refl3 h y) + sdot x (refl3 v y) + 2 * sdot x M_hat * sdot y M_hat := by
  intro M_hat
  simp only [tildeK]
  rw [sdot_add_right, sdot_add_right, sdot_smul_right, sdot_comm ((snorm M)⁻¹ • M) y]
  change sdot x (refl3 h y) + sdot x (refl3 v y) + 2 * sdot y M_hat * sdot x M_hat =
    sdot x (refl3 h y) + sdot x (refl3 v y) + 2 * sdot x M_hat * sdot y M_hat
  ring

theorem thin_rectangle_reflection_bound (h v d m M x y : Fin 3 → ℝ) (r R N B : ℝ)
    (hB : 1 ≤ B) (hr : 4 * B < r) (hR : r ≤ R)
    (hD_ge : R - 2 * B ≤ snorm d) (hD_le : snorm d ≤ N / 2)
    (hM_ge : N / 2 ≤ snorm M) (hv_ge : r - B ≤ snorm v)
    (hhd : snorm (h - d) ≤ B) (hmM : snorm (M - m) ≤ B / 2)
    (hhv : |sdot h v| ≤ 2 * B) (hmh : |sdot m h| ≤ B) (hmv : |sdot m v| ≤ B) :
    |tildeK h v M x y| ≤ (23 / 2 : ℝ) * B / snorm d * snorm x * snorm y ∧
      |tildeK h v M x y| ≤ (35 * B / (1 + R)) * snorm x * snorm y := by
  have hd_gt : 2 * B < snorm d := by linarith
  have hd_pos : 0 < snorm d := by linarith
  have hh_pos : 0 < snorm h := by
    have htri := abs_snorm_sub_le h d
    have hge := (abs_le.mp htri).1
    linarith
  set M_hat := (snorm M)⁻¹ • M
  have hsplit :
      tildeK h v M x y =
        sdot x (refl3 h y - refl3 d y) +
          sdot x (refl3 v y + refl3 d y + (2 * sdot M_hat y) • M_hat) := by
    rw [tildeK, ← sdot_add_right]
    congr 1
    ext ν
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  have hE1 := reflection_diff_bilinear_bound h d x y B hd_pos hh_pos hhd
  have hE2 := thin_rectangle_E2_bound h v d m M x y r R N B hB hr hR hD_ge hD_le hM_ge hv_ge
    hhd hmM hhv hmh hmv
  have h23 : |tildeK h v M x y| ≤ (23 / 2 : ℝ) * B / snorm d * snorm x * snorm y := by
    rw [hsplit]
    have htri := abs_add_le (sdot x (refl3 h y - refl3 d y))
      (sdot x (refl3 v y + refl3 d y + (2 * sdot M_hat y) • M_hat))
    have hadd :
        (2 * B / snorm d) * snorm x * snorm y +
            ((19 / 2 : ℝ) * B / snorm d) * snorm x * snorm y =
          (23 / 2 : ℝ) * B / snorm d * snorm x * snorm y := by ring
    linarith
  refine ⟨h23, ?_⟩
  have hR_gt : 4 < R := by linarith
  have h1R_pos : 0 < 1 + R := by linarith
  have hcoeff : (23 / 2 : ℝ) * B / snorm d ≤ 35 * B / (1 + R) := by
    rw [div_le_div_iff₀ hd_pos h1R_pos]
    have hD_half : R / 2 < snorm d := by linarith
    have h1R_le : 1 + R < (5 / 2 : ℝ) * snorm d := by linarith
    nlinarith
  have hstep := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hcoeff (snorm_nonneg x)) (snorm_nonneg y)
  exact h23.trans hstep

lemma tildeK_trivial_bound (h v M x y : Fin 3 → ℝ) (hM : 0 < snorm M) :
    |tildeK h v M x y| ≤ 4 * snorm x * snorm y := by
  set M_hat := (snorm M)⁻¹ • M
  rw [tildeK_eq]
  have h1 : |sdot x (refl3 h y)| ≤ snorm x * snorm y := by
    simpa [snorm_refl3] using snorm_sdot_le x (refl3 h y)
  have h2 : |sdot x (refl3 v y)| ≤ snorm x * snorm y := by
    simpa [snorm_refl3] using snorm_sdot_le x (refl3 v y)
  have h3 : |2 * sdot x M_hat * sdot y M_hat| ≤ 2 * snorm x * snorm y := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hMu : snorm M_hat = 1 := snorm_unit hM
    have hx : |sdot x M_hat| ≤ snorm x := by
      simpa [hMu] using snorm_sdot_le x M_hat
    have hy : |sdot y M_hat| ≤ snorm y := by
      simpa [hMu] using snorm_sdot_le y M_hat
    have hmul := mul_le_mul hx hy (abs_nonneg _) (snorm_nonneg x)
    linarith
  have htri1 := abs_add_le (sdot x (refl3 h y) + sdot x (refl3 v y))
    (2 * sdot x M_hat * sdot y M_hat)
  have htri2 := abs_add_le (sdot x (refl3 h y)) (sdot x (refl3 v y))
  linarith

theorem tilde_K_bound (h v d m M xᵢ xₗ : Fin 3 → ℝ) (r R N B : ℝ)
    (hB : 1 ≤ B) (hR_nn : 0 ≤ R) (hR : r ≤ R)
    (hD_ge : R - 2 * B ≤ snorm d) (hD_le : snorm d ≤ N / 2)
    (hN : 4 * B ≤ N) (hM_ge : N / 2 ≤ snorm M) (hv_ge : r - B ≤ snorm v)
    (hhd : snorm (h - d) ≤ B) (hmM : snorm (M - m) ≤ B / 2)
    (hhv : |sdot h v| ≤ 2 * B) (hmh : |sdot m h| ≤ B) (hmv : |sdot m v| ≤ B) :
    |tildeK h v M xᵢ xₗ| ≤
      35 * B * ((if r ≤ 4 * B then (1 : ℝ) else 0) + 1 / (1 + R)) * snorm xᵢ * snorm xₗ := by
  by_cases hr : r ≤ 4 * B
  · simp only [hr, ↓reduceIte]
    have hM_pos : 0 < snorm M := by linarith
    have htriv := tildeK_trivial_bound h v M xᵢ xₗ hM_pos
    have h1R_nn : 0 ≤ 1 / (1 + R) := div_nonneg (by norm_num) (by linarith)
    have hcoeff : (4 : ℝ) ≤ 35 * B * (1 + 1 / (1 + R)) := by nlinarith
    have hstep := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcoeff (snorm_nonneg xᵢ)) (snorm_nonneg xₗ)
    exact htriv.trans hstep
  · simp only [hr, ↓reduceIte, zero_add]
    have hr_gt : 4 * B < r := lt_of_not_ge hr
    have hmain := (thin_rectangle_reflection_bound h v d m M xᵢ xₗ r R N B
      hB hr_gt hR hD_ge hD_le hM_ge hv_ge hhd hmM hhv hmh hmv).2
    have heq : 35 * B * (1 / (1 + R)) * snorm xᵢ * snorm xₗ =
        (35 * B / (1 + R)) * snorm xᵢ * snorm xₗ := by ring
    rw [heq]
    exact hmain

end

end SphereDecoupling
