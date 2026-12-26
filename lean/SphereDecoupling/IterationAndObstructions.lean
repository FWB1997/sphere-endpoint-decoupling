module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace SphereDecoupling

/-! ## Core 3D Euclidean Primitives -/

/-- Standard Euclidean inner product on `Fin 3 → ℝ`. -/
def idot3 (u v : Fin 3 → ℝ) : ℝ := ∑ ν : Fin 3, u ν * v ν

/-- Squared Euclidean norm on `Fin 3 → ℝ`. -/
def inormSq3 (u : Fin 3 → ℝ) : ℝ := idot3 u u

/-- Euclidean norm on `Fin 3 → ℝ`. -/
noncomputable def inorm3 (u : Fin 3 → ℝ) : ℝ := Real.sqrt (inormSq3 u)

lemma idot3_eq (u v : Fin 3 → ℝ) :
    idot3 u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  simp [idot3, Fin.sum_univ_three]

lemma inormSq3_eq (u : Fin 3 → ℝ) :
    inormSq3 u = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
  simp [inormSq3, idot3_eq, sq]

lemma inormSq3_nonneg (u : Fin 3 → ℝ) : 0 ≤ inormSq3 u := by
  rw [inormSq3_eq]
  positivity

lemma inorm3_nonneg (u : Fin 3 → ℝ) : 0 ≤ inorm3 u :=
  Real.sqrt_nonneg _

lemma inorm3_sq (u : Fin 3 → ℝ) : inorm3 u ^ 2 = inormSq3 u :=
  Real.sq_sqrt (inormSq3_nonneg u)

lemma idot3_comm (u v : Fin 3 → ℝ) : idot3 u v = idot3 v u := by
  simp [idot3_eq]; ring

lemma idot3_cauchy_schwarz_sq (u v : Fin 3 → ℝ) :
    idot3 u v ^ 2 ≤ inormSq3 u * inormSq3 v := by
  rw [idot3_eq, inormSq3_eq, inormSq3_eq]
  nlinarith [sq_nonneg (u 0 * v 1 - u 1 * v 0),
    sq_nonneg (u 0 * v 2 - u 2 * v 0),
    sq_nonneg (u 1 * v 2 - u 2 * v 1)]

lemma abs_idot3_le_inorm3_mul (u v : Fin 3 → ℝ) :
    |idot3 u v| ≤ inorm3 u * inorm3 v := by
  have h1 : idot3 u v ^ 2 ≤ (inorm3 u * inorm3 v) ^ 2 := by
    rw [mul_pow, inorm3_sq, inorm3_sq]
    exact idot3_cauchy_schwarz_sq u v
  have h2 : 0 ≤ inorm3 u * inorm3 v := mul_nonneg (inorm3_nonneg u) (inorm3_nonneg v)
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (inorm3 u * inorm3 v - idot3 u v),
    sq_nonneg (inorm3 u * inorm3 v + idot3 u v)]

lemma idot3_le_inorm3_mul (u v : Fin 3 → ℝ) :
    idot3 u v ≤ inorm3 u * inorm3 v :=
  le_trans (le_abs_self _) (abs_idot3_le_inorm3_mul u v)

lemma inormSq3_add (u v : Fin 3 → ℝ) :
    inormSq3 (u + v) = inormSq3 u + 2 * idot3 u v + inormSq3 v := by
  simp only [inormSq3_eq, idot3_eq, Pi.add_apply]
  ring

lemma inormSq3_sub (u v : Fin 3 → ℝ) :
    inormSq3 (u - v) = inormSq3 u - 2 * idot3 u v + inormSq3 v := by
  simp only [inormSq3_eq, idot3_eq, Pi.sub_apply]
  ring

lemma inorm3_add_le (u v : Fin 3 → ℝ) :
    inorm3 (u + v) ≤ inorm3 u + inorm3 v := by
  have hsq : inormSq3 (u + v) ≤ (inorm3 u + inorm3 v) ^ 2 := by
    rw [inormSq3_add]
    have hcs := idot3_le_inorm3_mul u v
    nlinarith [inorm3_sq u, inorm3_sq v]
  have hnn : 0 ≤ inorm3 u + inorm3 v := add_nonneg (inorm3_nonneg u) (inorm3_nonneg v)
  calc
    inorm3 (u + v) = Real.sqrt (inormSq3 (u + v)) := rfl
    _ ≤ Real.sqrt ((inorm3 u + inorm3 v) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = inorm3 u + inorm3 v := Real.sqrt_sq hnn

lemma inorm3_sub_le_add (u v w : Fin 3 → ℝ) :
    inorm3 (u - w) ≤ inorm3 (u - v) + inorm3 (v - w) := by
  have heq : u - w = (u - v) + (v - w) := by ext i; simp
  rw [heq]
  exact inorm3_add_le (u - v) (v - w)

lemma inorm3_sub_comm (u v : Fin 3 → ℝ) : inorm3 (u - v) = inorm3 (v - u) := by
  unfold inorm3
  congr 1
  simp only [inormSq3_eq, Pi.sub_apply]
  ring

lemma inormSq3_smul (c : ℝ) (u : Fin 3 → ℝ) :
    inormSq3 (c • u) = c ^ 2 * inormSq3 u := by
  simp only [inormSq3_eq, Pi.smul_apply, smul_eq_mul]
  ring

lemma inorm3_smul (c : ℝ) (u : Fin 3 → ℝ) :
    inorm3 (c • u) = |c| * inorm3 u := by
  unfold inorm3
  rw [inormSq3_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

private lemma real_prod_ge_one {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hfa : 1 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hps : 1 ≤ ∏ i ∈ s, f i := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    nlinarith

/-! ## Part A: Coarse-Scale Cap Invariance and Iterated-Log Recursion (Theorem 1.1(a)) -/

/-- Coarse-scale cap inclusion invariance: a fine `δ`-cap contained in a coarse `ρ₀`-cap
satisfies the coarse radial and tangential cap bounds whenever `A ≥ 4` and `A * δ ≤ ρ₀`. -/
theorem coarse_cap_inclusion_invariant
    {A δ ρ₀ : ℝ} {x y ξ : Fin 3 → ℝ}
    (hA : 4 ≤ A) (hδ : 0 < δ) (hρ : A * δ ≤ ρ₀)
    (hξx : inorm3 (ξ - x) ≤ (A / 2) * δ)
    (hξrad : |inormSq3 ξ - 1| ≤ A * δ ^ 2)
    (hxy : inorm3 (x - y) ≤ ρ₀) :
    inorm3 (ξ - y) ≤ (A / 2) * ρ₀ ∧ |inormSq3 ξ - 1| ≤ A * ρ₀ ^ 2 := by
  have hρ_pos : 0 < ρ₀ := by nlinarith
  have hδ_le_ρ : δ ≤ ρ₀ := by nlinarith
  constructor
  · have htri := inorm3_sub_le_add ξ x y
    nlinarith
  · have hsq : δ ^ 2 ≤ ρ₀ ^ 2 := by nlinarith
    nlinarith

/-- Coarse step scale matching the tightened cap radius `ρ₀ = 1 / (6 √(1 + 2 log(4N)))`. -/
noncomputable def stepScale (N : ℝ) : ℝ :=
  6 * Real.sqrt (1 + 2 * Real.log (4 * N))

/-- Iterated logarithm matching the manuscript verbatim:
`iterLog 0 x = x`, `iterLog (k + 1) x = log (1 + iterLog k x)`. -/
noncomputable def iterLog : ℕ → ℝ → ℝ
  | 0, x => x
  | k + 1, x => Real.log (1 + iterLog k x)

lemma iterLog_nonneg (k : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ iterLog k x := by
  induction k with
  | zero => exact hx
  | succ k ih =>
    simp only [iterLog]
    exact Real.log_nonneg (by linarith)

lemma iterLog_mono (k : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    iterLog k x ≤ iterLog k y := by
  induction k with
  | zero => exact hxy
  | succ k ih =>
    simp only [iterLog]
    have hkx := iterLog_nonneg k hx
    exact Real.log_le_log (by linarith) (by linarith)

lemma iterLog_add (a b : ℕ) (x : ℝ) : iterLog a (iterLog b x) = iterLog (a + b) x := by
  induction a with
  | zero => simp [iterLog]
  | succ a ih =>
    simp only [iterLog, Nat.succ_add]
    rw [ih]

/-- Explicit crossover threshold: for all `N ≥ exp 75`, `stepScale N ≤ log (1 + N) = iterLog 1 N`. -/
theorem stepScale_le_log_one_add {N : ℝ} (hN : Real.exp 75 ≤ N) :
    stepScale N ≤ Real.log (1 + N) := by
  have hexp_pos : 0 < Real.exp 75 := Real.exp_pos 75
  have hN_pos : 0 < N := lt_of_lt_of_le hexp_pos hN
  have hlogN_ge : (75 : ℝ) ≤ Real.log N := by
    calc (75 : ℝ) = Real.log (Real.exp 75) := (Real.log_exp 75).symm
      _ ≤ Real.log N := Real.log_le_log hexp_pos hN
  have hlog4N : Real.log (4 * N) = Real.log 4 + Real.log N :=
    Real.log_mul (by norm_num) (ne_of_gt hN_pos)
  have h4 : Real.log 4 < 2 := by
    have hexp : (4 : ℝ) < Real.exp 2 := by
      have h1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add]; norm_num
      nlinarith
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    exact hexp
  have hsq : 36 * (1 + 2 * Real.log (4 * N)) ≤ (Real.log N) ^ 2 := by
    nlinarith
  have hstep_le : stepScale N ≤ Real.log N := by
    unfold stepScale
    have hnn : 0 ≤ 1 + 2 * Real.log (4 * N) := by nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 4)]
    calc 6 * Real.sqrt (1 + 2 * Real.log (4 * N))
        = Real.sqrt (36 * (1 + 2 * Real.log (4 * N))) := by
            rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 36)]
            have h36 : Real.sqrt 36 = 6 := by
              rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
            rw [h36]
      _ ≤ Real.sqrt ((Real.log N) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = Real.log N := Real.sqrt_sq (by linarith)
  have hlog_mono : Real.log N ≤ Real.log (1 + N) :=
    Real.log_le_log hN_pos (by linarith)
  linarith

lemma log_two_lt_one : Real.log 2 < 1 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  linarith

lemma log_four_lt_two : Real.log 4 < 2 := by
  have hexp : (4 : ℝ) < Real.exp 2 := by
    have h1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    nlinarith
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  exact hexp

lemma log_fourteen_lt_three : Real.log 14 < 3 := by
  have hexp : (14 : ℝ) < Real.exp 3 := by
    have h1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
    have h2 : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add, ← Real.exp_add]; norm_num
    nlinarith [sq_nonneg (Real.exp 1)]
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  exact hexp

lemma stepScale_ge_six {N : ℝ} (hN : 1 ≤ N) : 6 ≤ stepScale N := by
  unfold stepScale
  have hlog : 0 ≤ Real.log (4 * N) := Real.log_nonneg (by linarith)
  have h1 : 1 ≤ Real.sqrt (1 + 2 * Real.log (4 * N)) := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 + 2 * Real.log (4 * N)) := Real.sqrt_le_sqrt (by linarith)
  linarith

lemma stepScale_ge_one {N : ℝ} (hN : 1 ≤ N) : 1 ≤ stepScale N := by
  linarith [stepScale_ge_six hN]

lemma stepScale_iter_ge_one (j : ℕ) {N : ℝ} (hN : 1 ≤ N) : 1 ≤ stepScale^[j] N := by
  induction j with
  | zero => exact hN
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact stepScale_ge_one ih

lemma stepScale_le_sqrt_log {N : ℝ} (hN : 1 ≤ N) :
    stepScale N ≤ 6 * Real.sqrt 5 * Real.sqrt (1 + Real.log N) := by
  unfold stepScale
  have hNpos : 0 < N := by linarith
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg hN
  have hlog4N : Real.log (4 * N) = Real.log 4 + Real.log N :=
    Real.log_mul (by norm_num) (ne_of_gt hNpos)
  have h4 : Real.log 4 < 2 := log_four_lt_two
  have hbound : 1 + 2 * Real.log (4 * N) ≤ 5 * (1 + Real.log N) := by linarith
  have hsqrt : Real.sqrt (1 + 2 * Real.log (4 * N)) ≤ Real.sqrt (5 * (1 + Real.log N)) :=
    Real.sqrt_le_sqrt hbound
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 5)] at hsqrt
  linarith

lemma stepScale_le_fourteen_mul {N : ℝ} (hN : 1 ≤ N) :
    stepScale N ≤ 14 * (1 + Real.log N) := by
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg hN
  have h1 : stepScale N ≤ 6 * Real.sqrt 5 * Real.sqrt (1 + Real.log N) :=
    stepScale_le_sqrt_log hN
  have h6s5 : 6 * Real.sqrt 5 ≤ 14 := by
    have hs5 : Real.sqrt 5 ≤ 14 / 6 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    linarith
  have hslog : Real.sqrt (1 + Real.log N) ≤ 1 + Real.log N := by
    have hge1 : 1 ≤ 1 + Real.log N := by linarith
    calc Real.sqrt (1 + Real.log N)
        ≤ Real.sqrt ((1 + Real.log N) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = 1 + Real.log N := Real.sqrt_sq (by linarith)
  have hnn : 0 ≤ Real.sqrt (1 + Real.log N) := Real.sqrt_nonneg _
  nlinarith

lemma one_add_log_stepScale_le {N : ℝ} (hN : 1 ≤ N) :
    1 + Real.log (stepScale N) ≤ 4 * (1 + Real.log (1 + Real.log N)) := by
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg hN
  have hspos : 0 < stepScale N := by linarith [stepScale_ge_one hN]
  have hle : stepScale N ≤ 14 * (1 + Real.log N) := stepScale_le_fourteen_mul hN
  have hlogle : Real.log (stepScale N) ≤ Real.log (14 * (1 + Real.log N)) :=
    Real.log_le_log hspos hle
  rw [Real.log_mul (by norm_num) (by linarith)] at hlogle
  have h14 : Real.log 14 < 3 := log_fourteen_lt_three
  have hlog2 : 0 ≤ Real.log (1 + Real.log N) := Real.log_nonneg (by linarith)
  linarith

/-- One-step polylogarithmic bound `D(N) ≤ C₁ (1 + log N)^(3/4)` from the coarse-scale recursion. -/
theorem iterated_log_1step_polylog
    {D : ℝ → ℝ} {N_stop C_base C_triv C_step : ℝ}
    (_hN_stop : 64 ≤ N_stop)
    (hC_base : 1 ≤ C_base)
    (hC_triv : 0 ≤ C_triv)
    (hC_step : 0 ≤ C_step)
    (hD_base : ∀ N ≤ N_stop, D N ≤ C_base)
    (hD_triv : ∀ N ≥ 1, D N ≤ C_triv * N)
    (hD_step : ∀ N > N_stop,
      D N ≤ D (stepScale N) * (C_step * (1 + Real.log N) ^ ((1 : ℝ) / 4))) :
    ∀ N ≥ 1, D N ≤
      max C_base (6 * Real.sqrt 5 * C_triv * C_step) * (1 + Real.log N) ^ ((3 : ℝ) / 4) := by
  intro N hN
  set C₁ := max C_base (6 * Real.sqrt 5 * C_triv * C_step)
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg hN
  have h1log : 1 ≤ 1 + Real.log N := by linarith
  by_cases hle : N ≤ N_stop
  · have hD : D N ≤ C_base := hD_base N hle
    have hpow : 1 ≤ (1 + Real.log N) ^ ((3 : ℝ) / 4) :=
      Real.one_le_rpow h1log (by norm_num)
    have hC1 : C_base ≤ C₁ := le_max_left _ _
    nlinarith
  · have hgt : N_stop < N := lt_of_not_ge hle
    have hstep := hD_step N hgt
    have hs1 : 1 ≤ stepScale N := stepScale_ge_one hN
    have htriv : D (stepScale N) ≤ C_triv * stepScale N := hD_triv (stepScale N) hs1
    have hsle : stepScale N ≤ 6 * Real.sqrt 5 * Real.sqrt (1 + Real.log N) :=
      stepScale_le_sqrt_log hN
    have hfac_nn : 0 ≤ C_step * (1 + Real.log N) ^ ((1 : ℝ) / 4) :=
      mul_nonneg hC_step (Real.rpow_nonneg (by linarith) _)
    have hD1 : D (stepScale N) ≤ C_triv * (6 * Real.sqrt 5 * Real.sqrt (1 + Real.log N)) :=
      le_trans htriv (mul_le_mul_of_nonneg_left hsle hC_triv)
    have hmul : D N ≤ (C_triv * (6 * Real.sqrt 5 * Real.sqrt (1 + Real.log N))) *
        (C_step * (1 + Real.log N) ^ ((1 : ℝ) / 4)) :=
      le_trans hstep (mul_le_mul_of_nonneg_right hD1 hfac_nn)
    have hsqrt_rpow : Real.sqrt (1 + Real.log N) = (1 + Real.log N) ^ ((1 : ℝ) / 2) :=
      Real.sqrt_eq_rpow _
    have hrpow_add : (1 + Real.log N) ^ ((1 : ℝ) / 2) * (1 + Real.log N) ^ ((1 : ℝ) / 4) =
        (1 + Real.log N) ^ ((3 : ℝ) / 4) := by
      rw [← Real.rpow_add (by linarith)]
      norm_num
    have hC1 : 6 * Real.sqrt 5 * C_triv * C_step ≤ C₁ := le_max_right _ _
    have hpow_nn : 0 ≤ (1 + Real.log N) ^ ((3 : ℝ) / 4) :=
      Real.rpow_nonneg (by linarith) _
    calc D N
        ≤ (C_triv * (6 * Real.sqrt 5 * Real.sqrt (1 + Real.log N))) *
            (C_step * (1 + Real.log N) ^ ((1 : ℝ) / 4)) := hmul
      _ = (6 * Real.sqrt 5 * C_triv * C_step) *
            ((1 + Real.log N) ^ ((1 : ℝ) / 2) * (1 + Real.log N) ^ ((1 : ℝ) / 4)) := by
          rw [hsqrt_rpow]; ring
      _ = (6 * Real.sqrt 5 * C_triv * C_step) * (1 + Real.log N) ^ ((3 : ℝ) / 4) := by
          rw [hrpow_add]
      _ ≤ C₁ * (1 + Real.log N) ^ ((3 : ℝ) / 4) :=
          mul_le_mul_of_nonneg_right hC1 hpow_nn

/-- Three-step iterated-log bound from the coarse-scale recursion. -/
theorem iterated_log_3step_bound
    {D : ℝ → ℝ} {N_stop C_base C_triv C_step : ℝ}
    (hN_stop : 64 ≤ N_stop)
    (hC_base : 1 ≤ C_base)
    (hC_triv : 0 ≤ C_triv)
    (hC_step : 0 ≤ C_step)
    (hD_base : ∀ N ≤ N_stop, D N ≤ C_base)
    (hD_triv : ∀ N ≥ 1, D N ≤ C_triv * N)
    (hD_step : ∀ N > N_stop,
      D N ≤ D (stepScale N) * (C_step * (1 + Real.log N) ^ ((1 : ℝ) / 4))) :
    ∃ C₃ : ℝ, 0 < C₃ ∧ ∀ N ≥ 1,
      D N ≤ C₃ * (1 + Real.log N) ^ ((1 : ℝ) / 4) *
        (1 + Real.log (1 + Real.log N)) ^ ((1 : ℝ) / 4) *
        (1 + Real.log (1 + Real.log (1 + Real.log N))) ^ ((3 : ℝ) / 4) := by
  set C₁ := max C_base (6 * Real.sqrt 5 * C_triv * C_step)
  have hC1_pos : 0 < C₁ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have h1step : ∀ N ≥ 1, D N ≤ C₁ * (1 + Real.log N) ^ ((3 : ℝ) / 4) :=
    iterated_log_1step_polylog hN_stop hC_base hC_triv hC_step hD_base hD_triv hD_step
  set C₂ := max C_base (4 * C₁ * C_step)
  have hC2_pos : 0 < C₂ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have h2step : ∀ N ≥ 1,
      D N ≤ C₂ * (1 + Real.log N) ^ ((1 : ℝ) / 4) *
        (1 + Real.log (1 + Real.log N)) ^ ((3 : ℝ) / 4) := by
    intro N hN
    have hlog1 : 0 ≤ Real.log N := Real.log_nonneg hN
    have h1l1 : 1 ≤ 1 + Real.log N := by linarith
    have hlog2 : 0 ≤ Real.log (1 + Real.log N) := Real.log_nonneg h1l1
    have h1l2 : 1 ≤ 1 + Real.log (1 + Real.log N) := by linarith
    by_cases hle : N ≤ N_stop
    · have hp1 : 1 ≤ (1 + Real.log N) ^ ((1 : ℝ) / 4) := Real.one_le_rpow h1l1 (by norm_num)
      have hp2 : 1 ≤ (1 + Real.log (1 + Real.log N)) ^ ((3 : ℝ) / 4) :=
        Real.one_le_rpow h1l2 (by norm_num)
      have hC2 : C_base ≤ C₂ := le_max_left _ _
      have hD := hD_base N hle
      have hprod : 1 ≤ (1 + Real.log N) ^ ((1 : ℝ) / 4) *
          (1 + Real.log (1 + Real.log N)) ^ ((3 : ℝ) / 4) := by nlinarith
      nlinarith
    · have hgt : N_stop < N := lt_of_not_ge hle
      have hstep := hD_step N hgt
      have hs1 : 1 ≤ stepScale N := stepScale_ge_one hN
      have hDs := h1step (stepScale N) hs1
      have hlogs : 1 + Real.log (stepScale N) ≤ 4 * (1 + Real.log (1 + Real.log N)) :=
        one_add_log_stepScale_le hN
      have hlogs_nn : 0 ≤ 1 + Real.log (stepScale N) := by
        linarith [Real.log_nonneg hs1]
      have hpow_le : (1 + Real.log (stepScale N)) ^ ((3 : ℝ) / 4) ≤
          (4 : ℝ) ^ ((3 : ℝ) / 4) * (1 + Real.log (1 + Real.log N)) ^ ((3 : ℝ) / 4) := by
        calc (1 + Real.log (stepScale N)) ^ ((3 : ℝ) / 4)
            ≤ (4 * (1 + Real.log (1 + Real.log N))) ^ ((3 : ℝ) / 4) :=
              Real.rpow_le_rpow hlogs_nn hlogs (by norm_num)
          _ = (4 : ℝ) ^ ((3 : ℝ) / 4) * (1 + Real.log (1 + Real.log N)) ^ ((3 : ℝ) / 4) :=
              Real.mul_rpow (by norm_num) (by linarith)
      have h4pow : (4 : ℝ) ^ ((3 : ℝ) / 4) ≤ 4 := by
        calc (4 : ℝ) ^ ((3 : ℝ) / 4) ≤ (4 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 4 := Real.rpow_one 4
      have hp2_nn : 0 ≤ (1 + Real.log (1 + Real.log N)) ^ ((3 : ℝ) / 4) :=
        Real.rpow_nonneg (by linarith) _
      have hpow_le4 : (1 + Real.log (stepScale N)) ^ ((3 : ℝ) / 4) ≤
          4 * (1 + Real.log (1 + Real.log N)) ^ ((3 : ℝ) / 4) :=
        le_trans hpow_le (mul_le_mul_of_nonneg_right h4pow hp2_nn)
      have hDs2 : D (stepScale N) ≤ 4 * C₁ * (1 + Real.log (1 + Real.log N)) ^ ((3 : ℝ) / 4) := by
        calc D (stepScale N)
            ≤ C₁ * (1 + Real.log (stepScale N)) ^ ((3 : ℝ) / 4) := hDs
          _ ≤ C₁ * (4 * (1 + Real.log (1 + Real.log N)) ^ ((3 : ℝ) / 4)) :=
              mul_le_mul_of_nonneg_left hpow_le4 (le_of_lt hC1_pos)
          _ = 4 * C₁ * (1 + Real.log (1 + Real.log N)) ^ ((3 : ℝ) / 4) := by ring
      have hfac_nn : 0 ≤ C_step * (1 + Real.log N) ^ ((1 : ℝ) / 4) :=
        mul_nonneg hC_step (Real.rpow_nonneg (by linarith) _)
      have hmul := le_trans hstep (mul_le_mul_of_nonneg_right hDs2 hfac_nn)
      have hC2 : 4 * C₁ * C_step ≤ C₂ := le_max_right _ _
      have hp_nn : 0 ≤ (1 + Real.log N) ^ ((1 : ℝ) / 4) *
          (1 + Real.log (1 + Real.log N)) ^ ((3 : ℝ) / 4) :=
        mul_nonneg (Real.rpow_nonneg (by linarith) _) hp2_nn
      calc D N
          ≤ (4 * C₁ * (1 + Real.log (1 + Real.log N)) ^ ((3 : ℝ) / 4)) *
              (C_step * (1 + Real.log N) ^ ((1 : ℝ) / 4)) := hmul
        _ = (4 * C₁ * C_step) * ((1 + Real.log N) ^ ((1 : ℝ) / 4) *
              (1 + Real.log (1 + Real.log N)) ^ ((3 : ℝ) / 4)) := by ring
        _ ≤ C₂ * ((1 + Real.log N) ^ ((1 : ℝ) / 4) *
              (1 + Real.log (1 + Real.log N)) ^ ((3 : ℝ) / 4)) :=
            mul_le_mul_of_nonneg_right hC2 hp_nn
        _ = C₂ * (1 + Real.log N) ^ ((1 : ℝ) / 4) *
              (1 + Real.log (1 + Real.log N)) ^ ((3 : ℝ) / 4) := by ring
  set C₃ := max C_base (12 * C₂ * C_step)
  refine ⟨C₃, lt_of_lt_of_le (by linarith) (le_max_left _ _), ?_⟩
  intro N hN
  have hlog1 : 0 ≤ Real.log N := Real.log_nonneg hN
  have h1l1 : 1 ≤ 1 + Real.log N := by linarith
  have hlog2 : 0 ≤ Real.log (1 + Real.log N) := Real.log_nonneg h1l1
  have h1l2 : 1 ≤ 1 + Real.log (1 + Real.log N) := by linarith
  have hlog3 : 0 ≤ Real.log (1 + Real.log (1 + Real.log N)) := Real.log_nonneg h1l2
  have h1l3 : 1 ≤ 1 + Real.log (1 + Real.log (1 + Real.log N)) := by linarith
  by_cases hle : N ≤ N_stop
  · have hp1 : 1 ≤ (1 + Real.log N) ^ ((1 : ℝ) / 4) := Real.one_le_rpow h1l1 (by norm_num)
    have hp2 : 1 ≤ (1 + Real.log (1 + Real.log N)) ^ ((1 : ℝ) / 4) :=
      Real.one_le_rpow h1l2 (by norm_num)
    have hp3 : 1 ≤ (1 + Real.log (1 + Real.log (1 + Real.log N))) ^ ((3 : ℝ) / 4) :=
      Real.one_le_rpow h1l3 (by norm_num)
    have hC3 : C_base ≤ C₃ := le_max_left _ _
    have hD := hD_base N hle
    have hp12 : 1 ≤ (1 + Real.log N) ^ ((1 : ℝ) / 4) *
        (1 + Real.log (1 + Real.log N)) ^ ((1 : ℝ) / 4) := by nlinarith
    have hp123 : 1 ≤ (1 + Real.log N) ^ ((1 : ℝ) / 4) *
        (1 + Real.log (1 + Real.log N)) ^ ((1 : ℝ) / 4) *
        (1 + Real.log (1 + Real.log (1 + Real.log N))) ^ ((3 : ℝ) / 4) := by nlinarith
    nlinarith
  · have hgt : N_stop < N := lt_of_not_ge hle
    have hstep := hD_step N hgt
    have hs1 : 1 ≤ stepScale N := stepScale_ge_one hN
    have hDs := h2step (stepScale N) hs1
    have hlogs : 1 + Real.log (stepScale N) ≤ 4 * (1 + Real.log (1 + Real.log N)) :=
      one_add_log_stepScale_le hN
    have hlogs_ge1 : 1 ≤ 1 + Real.log (stepScale N) := by linarith [Real.log_nonneg hs1]
    have hloglogs : 1 + Real.log (1 + Real.log (stepScale N)) ≤
        3 * (1 + Real.log (1 + Real.log (1 + Real.log N))) := by
      have hll : Real.log (1 + Real.log (stepScale N)) ≤
          Real.log (4 * (1 + Real.log (1 + Real.log N))) :=
        Real.log_le_log (by linarith) hlogs
      rw [Real.log_mul (by norm_num) (by linarith)] at hll
      have h4 : Real.log 4 < 2 := log_four_lt_two
      linarith
    have hloglogs_nn : 0 ≤ 1 + Real.log (1 + Real.log (stepScale N)) := by
      linarith [Real.log_nonneg hlogs_ge1]
    have hpA : (1 + Real.log (stepScale N)) ^ ((1 : ℝ) / 4) ≤
        4 * (1 + Real.log (1 + Real.log N)) ^ ((1 : ℝ) / 4) := by
      calc (1 + Real.log (stepScale N)) ^ ((1 : ℝ) / 4)
          ≤ (4 * (1 + Real.log (1 + Real.log N))) ^ ((1 : ℝ) / 4) :=
            Real.rpow_le_rpow (by linarith) hlogs (by norm_num)
        _ = (4 : ℝ) ^ ((1 : ℝ) / 4) * (1 + Real.log (1 + Real.log N)) ^ ((1 : ℝ) / 4) :=
            Real.mul_rpow (by norm_num) (by linarith)
        _ ≤ 4 * (1 + Real.log (1 + Real.log N)) ^ ((1 : ℝ) / 4) := by
            have h4p : (4 : ℝ) ^ ((1 : ℝ) / 4) ≤ 4 := by
              calc (4 : ℝ) ^ ((1 : ℝ) / 4) ≤ (4 : ℝ) ^ (1 : ℝ) :=
                    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
                _ = 4 := Real.rpow_one 4
            exact mul_le_mul_of_nonneg_right h4p (Real.rpow_nonneg (by linarith) _)
    have hpB : (1 + Real.log (1 + Real.log (stepScale N))) ^ ((3 : ℝ) / 4) ≤
        3 * (1 + Real.log (1 + Real.log (1 + Real.log N))) ^ ((3 : ℝ) / 4) := by
      calc (1 + Real.log (1 + Real.log (stepScale N))) ^ ((3 : ℝ) / 4)
          ≤ (3 * (1 + Real.log (1 + Real.log (1 + Real.log N)))) ^ ((3 : ℝ) / 4) :=
            Real.rpow_le_rpow hloglogs_nn hloglogs (by norm_num)
        _ = (3 : ℝ) ^ ((3 : ℝ) / 4) *
              (1 + Real.log (1 + Real.log (1 + Real.log N))) ^ ((3 : ℝ) / 4) :=
            Real.mul_rpow (by norm_num) (by linarith)
        _ ≤ 3 * (1 + Real.log (1 + Real.log (1 + Real.log N))) ^ ((3 : ℝ) / 4) := by
            have h3p : (3 : ℝ) ^ ((3 : ℝ) / 4) ≤ 3 := by
              calc (3 : ℝ) ^ ((3 : ℝ) / 4) ≤ (3 : ℝ) ^ (1 : ℝ) :=
                    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
                _ = 3 := Real.rpow_one 3
            exact mul_le_mul_of_nonneg_right h3p (Real.rpow_nonneg (by linarith) _)
    have hDs3 : D (stepScale N) ≤
        12 * C₂ * (1 + Real.log (1 + Real.log N)) ^ ((1 : ℝ) / 4) *
          (1 + Real.log (1 + Real.log (1 + Real.log N))) ^ ((3 : ℝ) / 4) := by
      have hprodAB :
          (1 + Real.log (stepScale N)) ^ ((1 : ℝ) / 4) *
            (1 + Real.log (1 + Real.log (stepScale N))) ^ ((3 : ℝ) / 4) ≤
          (4 * (1 + Real.log (1 + Real.log N)) ^ ((1 : ℝ) / 4)) *
            (3 * (1 + Real.log (1 + Real.log (1 + Real.log N))) ^ ((3 : ℝ) / 4)) :=
        mul_le_mul hpA hpB (Real.rpow_nonneg hloglogs_nn _)
          (mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith) _))
      have hDs' : D (stepScale N) ≤ C₂ *
          ((4 * (1 + Real.log (1 + Real.log N)) ^ ((1 : ℝ) / 4)) *
            (3 * (1 + Real.log (1 + Real.log (1 + Real.log N))) ^ ((3 : ℝ) / 4))) := by
        rw [mul_assoc] at hDs
        exact le_trans hDs (mul_le_mul_of_nonneg_left hprodAB (le_of_lt hC2_pos))
      linarith
    have hfac_nn : 0 ≤ C_step * (1 + Real.log N) ^ ((1 : ℝ) / 4) :=
      mul_nonneg hC_step (Real.rpow_nonneg (by linarith) _)
    have hmul := le_trans hstep (mul_le_mul_of_nonneg_right hDs3 hfac_nn)
    have hC3 : 12 * C₂ * C_step ≤ C₃ := le_max_right _ _
    have hp_nn : 0 ≤ (1 + Real.log N) ^ ((1 : ℝ) / 4) *
        (1 + Real.log (1 + Real.log N)) ^ ((1 : ℝ) / 4) *
        (1 + Real.log (1 + Real.log (1 + Real.log N))) ^ ((3 : ℝ) / 4) :=
      mul_nonneg
        (mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (by linarith) _))
        (Real.rpow_nonneg (by linarith) _)
    calc D N
        ≤ (12 * C₂ * (1 + Real.log (1 + Real.log N)) ^ ((1 : ℝ) / 4) *
            (1 + Real.log (1 + Real.log (1 + Real.log N))) ^ ((3 : ℝ) / 4)) *
            (C_step * (1 + Real.log N) ^ ((1 : ℝ) / 4)) := hmul
      _ = (12 * C₂ * C_step) * ((1 + Real.log N) ^ ((1 : ℝ) / 4) *
            (1 + Real.log (1 + Real.log N)) ^ ((1 : ℝ) / 4) *
            (1 + Real.log (1 + Real.log (1 + Real.log N))) ^ ((3 : ℝ) / 4)) := by ring
      _ ≤ C₃ * ((1 + Real.log N) ^ ((1 : ℝ) / 4) *
            (1 + Real.log (1 + Real.log N)) ^ ((1 : ℝ) / 4) *
            (1 + Real.log (1 + Real.log (1 + Real.log N))) ^ ((3 : ℝ) / 4)) :=
          mul_le_mul_of_nonneg_right hC3 hp_nn
      _ = C₃ * (1 + Real.log N) ^ ((1 : ℝ) / 4) *
            (1 + Real.log (1 + Real.log N)) ^ ((1 : ℝ) / 4) *
            (1 + Real.log (1 + Real.log (1 + Real.log N))) ^ ((3 : ℝ) / 4) := by ring

private lemma real_prod_le_prod {α : Type*} (s : Finset α) (f g : α → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hga : 0 ≤ g a := le_trans hfa hfga
    have hps_nn : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hps_le : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
         (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hfga hps_le hps_nn hga

/-- Exact `L*` product bound matching Theorem 1.1(a)(i) (Equation (1.5)):
whenever `N_stop ≥ exp 75` and `iterLog k N ≤ N_stop`, iterating the coarse-scale
decoupling step yields `D N ≤ C_base * ∏_{j=1}^k (C_step * (1 + iterLog j N)^(1/4))`. -/
theorem iterated_log_Lstar_product_bound
    {D : ℝ → ℝ} {N_stop C_base C_step : ℝ}
    (hN_stop : Real.exp 75 ≤ N_stop)
    (hC_base : 0 ≤ C_base)
    (hC_step : 1 ≤ C_step)
    (hD_base : ∀ N ≤ N_stop, D N ≤ C_base)
    (hD_step : ∀ N > N_stop,
      D N ≤ D (stepScale N) * (C_step * (1 + Real.log N) ^ ((1 : ℝ) / 4))) :
    ∀ k : ℕ, ∀ N ≥ 1, iterLog k N ≤ N_stop →
      D N ≤ C_base *
        ∏ j ∈ Finset.range k, (C_step * (1 + iterLog (j + 1) N) ^ ((1 : ℝ) / 4)) := by
  intro k
  induction k with
  | zero =>
    intro N _ hle
    simp only [iterLog, Finset.range_zero, Finset.prod_empty, mul_one] at hle ⊢
    exact hD_base N hle
  | succ k ih =>
    intro N hN hle
    have hN_nn : 0 ≤ N := by linarith
    by_cases hNle : N ≤ N_stop
    · have hprod_ge : 1 ≤ ∏ j ∈ Finset.range (k + 1),
          (C_step * (1 + iterLog (j + 1) N) ^ ((1 : ℝ) / 4)) := by
        refine real_prod_ge_one _ _ fun j _ => ?_
        have h1log : 1 ≤ 1 + iterLog (j + 1) N := by
          linarith [iterLog_nonneg (j + 1) hN_nn]
        have hpow : 1 ≤ (1 + iterLog (j + 1) N) ^ ((1 : ℝ) / 4) :=
          Real.one_le_rpow h1log (by norm_num)
        nlinarith
      calc D N ≤ C_base := hD_base N hNle
        _ = C_base * 1 := (mul_one C_base).symm
        _ ≤ C_base * ∏ j ∈ Finset.range (k + 1),
              (C_step * (1 + iterLog (j + 1) N) ^ ((1 : ℝ) / 4)) :=
            mul_le_mul_of_nonneg_left hprod_ge hC_base
    · have hNgt : N_stop < N := lt_of_not_ge hNle
      have hN_exp : Real.exp 75 ≤ N := le_trans hN_stop (le_of_lt hNgt)
      have hstep := hD_step N hNgt
      have hs1 : 1 ≤ stepScale N := stepScale_ge_one hN
      have hs_nn : 0 ≤ stepScale N := by linarith
      have hs_le : stepScale N ≤ iterLog 1 N := by
        simpa only [iterLog] using stepScale_le_log_one_add hN_exp
      have hle' : iterLog k (stepScale N) ≤ N_stop := by
        calc iterLog k (stepScale N)
            ≤ iterLog k (iterLog 1 N) := iterLog_mono k hs_nn hs_le
          _ = iterLog (k + 1) N := iterLog_add k 1 N
          _ ≤ N_stop := hle
      have hIH := ih (stepScale N) hs1 hle'
      have hprod_le :
          ∏ j ∈ Finset.range k, (C_step * (1 + iterLog (j + 1) (stepScale N)) ^ ((1 : ℝ) / 4)) ≤
          ∏ j ∈ Finset.range k, (C_step * (1 + iterLog (j + 2) N) ^ ((1 : ℝ) / 4)) := by
        refine real_prod_le_prod _ _ _ (fun j _ => ?_) (fun j _ => ?_)
        · have h1l : 0 ≤ 1 + iterLog (j + 1) (stepScale N) := by
            linarith [iterLog_nonneg (j + 1) hs_nn]
          exact mul_nonneg (by linarith) (Real.rpow_nonneg h1l _)
        · have hmono : iterLog (j + 1) (stepScale N) ≤ iterLog (j + 2) N := by
            calc iterLog (j + 1) (stepScale N)
                ≤ iterLog (j + 1) (iterLog 1 N) := iterLog_mono (j + 1) hs_nn hs_le
              _ = iterLog (j + 2) N := iterLog_add (j + 1) 1 N
          have h1l : 0 ≤ 1 + iterLog (j + 1) (stepScale N) := by
            linarith [iterLog_nonneg (j + 1) hs_nn]
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow h1l (by linarith) (by norm_num)) (by linarith)
      have hD_s : D (stepScale N) ≤ C_base *
          ∏ j ∈ Finset.range k, (C_step * (1 + iterLog (j + 2) N) ^ ((1 : ℝ) / 4)) :=
        le_trans hIH (mul_le_mul_of_nonneg_left hprod_le hC_base)
      have hlog_le : Real.log N ≤ iterLog 1 N := by
        simp only [iterLog]
        exact Real.log_le_log (by linarith) (by linarith)
      have hfac_nn : 0 ≤ C_step * (1 + Real.log N) ^ ((1 : ℝ) / 4) := by
        have h1l : 0 ≤ 1 + Real.log N := by linarith [Real.log_nonneg hN]
        exact mul_nonneg (by linarith) (Real.rpow_nonneg h1l _)
      have hfac_le : C_step * (1 + Real.log N) ^ ((1 : ℝ) / 4) ≤
          C_step * (1 + iterLog 1 N) ^ ((1 : ℝ) / 4) := by
        have h1l : 0 ≤ 1 + Real.log N := by linarith [Real.log_nonneg hN]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow h1l (by linarith) (by norm_num)) (by linarith)
      have hprod_nn : 0 ≤ C_base *
          ∏ j ∈ Finset.range k, (C_step * (1 + iterLog (j + 2) N) ^ ((1 : ℝ) / 4)) := by
        refine mul_nonneg hC_base (Finset.prod_nonneg fun j _ => ?_)
        have h1l : 0 ≤ 1 + iterLog (j + 2) N := by linarith [iterLog_nonneg (j + 2) hN_nn]
        exact mul_nonneg (by linarith) (Real.rpow_nonneg h1l _)
      have hmul1 := le_trans hstep (mul_le_mul_of_nonneg_right hD_s hfac_nn)
      have hmul2 := le_trans hmul1 (mul_le_mul_of_nonneg_left hfac_le hprod_nn)
      rw [Finset.prod_range_succ']
      calc D N
          ≤ (C_base * ∏ j ∈ Finset.range k,
              (C_step * (1 + iterLog (j + 2) N) ^ ((1 : ℝ) / 4))) *
              (C_step * (1 + iterLog 1 N) ^ ((1 : ℝ) / 4)) := hmul2
        _ = C_base * ((∏ j ∈ Finset.range k,
              (C_step * (1 + iterLog (j + 1 + 1) N) ^ ((1 : ℝ) / 4))) *
              (C_step * (1 + iterLog (0 + 1) N) ^ ((1 : ℝ) / 4))) := by ring

lemma one_add_log_le_rpow {u α : ℝ} (hu : 1 ≤ u) (hα : 0 < α) :
    1 + Real.log u ≤ (1 + 1 / α) * u ^ α := by
  have hu_pos : 0 < u := by linarith
  have hpow_pos : 0 < u ^ α := Real.rpow_pos_of_pos hu_pos α
  have hpow_ge1 : 1 ≤ u ^ α := Real.one_le_rpow hu (le_of_lt hα)
  have hlog : Real.log (u ^ α) ≤ u ^ α - 1 := Real.log_le_sub_one_of_pos hpow_pos
  rw [Real.log_rpow hu_pos] at hlog
  have hlog_div : Real.log u ≤ (u ^ α - 1) / α := by
    rw [le_div_iff₀ hα]
    linarith
  have h1 : (u ^ α - 1) / α ≤ (1 / α) * u ^ α := by
    have : (u ^ α - 1) / α = (1 / α) * u ^ α - 1 / α := by ring
    rw [this]
    have : 0 < 1 / α := div_pos one_pos hα
    linarith
  nlinarith

/-- General `m + 1`-step recursive decoupling bound from the coarse-scale recursion. -/
lemma iterated_log_kstep_bound
    {D : ℝ → ℝ} {N_stop C_base C_triv C_step : ℝ}
    (hN_stop : Real.exp 75 ≤ N_stop)
    (hC_base : 1 ≤ C_base)
    (hC_triv : 0 ≤ C_triv)
    (hC_step : 1 ≤ C_step)
    (hD_base : ∀ N ≤ N_stop, D N ≤ C_base)
    (hD_triv : ∀ N ≥ 1, D N ≤ C_triv * N)
    (hD_step : ∀ N > N_stop,
      D N ≤ D (stepScale N) * (C_step * (1 + Real.log N) ^ ((1 : ℝ) / 4))) :
    ∀ m : ℕ, ∃ C_m : ℝ, 0 < C_m ∧ ∀ N ≥ 1,
      D N ≤ C_m * (∏ j ∈ Finset.range m, (1 + iterLog (j + 1) N) ^ ((1 : ℝ) / 4)) *
        (1 + iterLog (m + 1) N) ^ ((3 : ℝ) / 4) := by
  have h64 : 64 ≤ N_stop := by
    have h76 : (76 : ℝ) ≤ Real.exp 75 := by linarith [Real.add_one_le_exp (75 : ℝ)]
    linarith
  intro m
  induction m with
  | zero =>
    set C₁ := max C_base (6 * Real.sqrt 5 * C_triv * C_step)
    refine ⟨C₁, lt_of_lt_of_le (by linarith) (le_max_left _ _), ?_⟩
    intro N hN
    have h1 := iterated_log_1step_polylog h64 hC_base hC_triv (by linarith)
      hD_base hD_triv hD_step N hN
    have hlog_le : Real.log N ≤ iterLog 1 N := by
      simp only [iterLog]
      exact Real.log_le_log (by linarith) (by linarith)
    have h1l : 0 ≤ 1 + Real.log N := by linarith [Real.log_nonneg hN]
    have hpow : (1 + Real.log N) ^ ((3 : ℝ) / 4) ≤ (1 + iterLog 1 N) ^ ((3 : ℝ) / 4) :=
      Real.rpow_le_rpow h1l (by linarith) (by norm_num)
    simp only [Finset.range_zero, Finset.prod_empty, mul_one]
    have hC1_nn : 0 ≤ C₁ := le_trans (by linarith) (le_max_left _ _)
    exact le_trans h1 (mul_le_mul_of_nonneg_left hpow hC1_nn)
  | succ m ih =>
    rcases ih with ⟨C_m, hCm_pos, hCm⟩
    set C_next := max C_base (C_m * C_step)
    refine ⟨C_next, lt_of_lt_of_le (by linarith) (le_max_left _ _), ?_⟩
    intro N hN
    have hN_nn : 0 ≤ N := by linarith
    by_cases hle : N ≤ N_stop
    · have hprod_ge : 1 ≤ ∏ j ∈ Finset.range (m + 1), (1 + iterLog (j + 1) N) ^ ((1 : ℝ) / 4) := by
        refine real_prod_ge_one _ _ fun j _ =>
          Real.one_le_rpow (by linarith [iterLog_nonneg (j + 1) hN_nn]) (by norm_num)
      have htail_ge : 1 ≤ (1 + iterLog (m + 2) N) ^ ((3 : ℝ) / 4) :=
        Real.one_le_rpow (by linarith [iterLog_nonneg (m + 2) hN_nn]) (by norm_num)
      have hD := hD_base N hle
      have hC_ge : C_base ≤ C_next := le_max_left _ _
      have hpt : 1 ≤ (∏ j ∈ Finset.range (m + 1), (1 + iterLog (j + 1) N) ^ ((1 : ℝ) / 4)) *
          (1 + iterLog (m + 2) N) ^ ((3 : ℝ) / 4) := by nlinarith
      nlinarith
    · have hNgt : N_stop < N := lt_of_not_ge hle
      have hN_exp : Real.exp 75 ≤ N := le_trans hN_stop (le_of_lt hNgt)
      have hstep := hD_step N hNgt
      have hs1 : 1 ≤ stepScale N := stepScale_ge_one hN
      have hs_nn : 0 ≤ stepScale N := by linarith
      have hs_le : stepScale N ≤ iterLog 1 N := by
        simpa only [iterLog] using stepScale_le_log_one_add hN_exp
      have hDs := hCm (stepScale N) hs1
      have hprod_le :
          ∏ j ∈ Finset.range m, (1 + iterLog (j + 1) (stepScale N)) ^ ((1 : ℝ) / 4) ≤
          ∏ j ∈ Finset.range m, (1 + iterLog (j + 2) N) ^ ((1 : ℝ) / 4) := by
        refine real_prod_le_prod _ _ _ (fun j _ =>
          Real.rpow_nonneg (by linarith [iterLog_nonneg (j + 1) hs_nn]) _) (fun j _ => ?_)
        have hmono : iterLog (j + 1) (stepScale N) ≤ iterLog (j + 2) N := by
          calc iterLog (j + 1) (stepScale N)
              ≤ iterLog (j + 1) (iterLog 1 N) := iterLog_mono (j + 1) hs_nn hs_le
            _ = iterLog (j + 2) N := iterLog_add (j + 1) 1 N
        exact Real.rpow_le_rpow (by linarith [iterLog_nonneg (j + 1) hs_nn]) (by linarith) (by norm_num)
      have htail_le :
          (1 + iterLog (m + 1) (stepScale N)) ^ ((3 : ℝ) / 4) ≤
          (1 + iterLog (m + 2) N) ^ ((3 : ℝ) / 4) := by
        have hmono : iterLog (m + 1) (stepScale N) ≤ iterLog (m + 2) N := by
          calc iterLog (m + 1) (stepScale N)
              ≤ iterLog (m + 1) (iterLog 1 N) := iterLog_mono (m + 1) hs_nn hs_le
            _ = iterLog (m + 2) N := iterLog_add (m + 1) 1 N
        exact Real.rpow_le_rpow (by linarith [iterLog_nonneg (m + 1) hs_nn]) (by linarith) (by norm_num)
      have hprod_nn : 0 ≤ ∏ j ∈ Finset.range m, (1 + iterLog (j + 2) N) ^ ((1 : ℝ) / 4) :=
        Finset.prod_nonneg fun j _ => Real.rpow_nonneg (by linarith [iterLog_nonneg (j + 2) hN_nn]) _
      have htail_nn : 0 ≤ (1 + iterLog (m + 2) N) ^ ((3 : ℝ) / 4) :=
        Real.rpow_nonneg (by linarith [iterLog_nonneg (m + 2) hN_nn]) _
      have hDs2 : D (stepScale N) ≤
          C_m * (∏ j ∈ Finset.range m, (1 + iterLog (j + 2) N) ^ ((1 : ℝ) / 4)) *
            (1 + iterLog (m + 2) N) ^ ((3 : ℝ) / 4) := by
        have h1 := mul_le_mul_of_nonneg_left hprod_le (le_of_lt hCm_pos)
        have h2 := mul_le_mul h1 htail_le
          (Real.rpow_nonneg (by linarith [iterLog_nonneg (m + 1) hs_nn]) _)
          (mul_nonneg (le_of_lt hCm_pos) hprod_nn)
        exact le_trans hDs h2
      have hlog_le : Real.log N ≤ iterLog 1 N := by
        simp only [iterLog]
        exact Real.log_le_log (by linarith) (by linarith)
      have hfac_nn : 0 ≤ C_step * (1 + Real.log N) ^ ((1 : ℝ) / 4) :=
        mul_nonneg (by linarith) (Real.rpow_nonneg (by linarith [Real.log_nonneg hN]) _)
      have hfac_le : C_step * (1 + Real.log N) ^ ((1 : ℝ) / 4) ≤
          C_step * (1 + iterLog 1 N) ^ ((1 : ℝ) / 4) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by linarith [Real.log_nonneg hN]) (by linarith) (by norm_num))
          (by linarith)
      have hDs2_nn : 0 ≤ C_m * (∏ j ∈ Finset.range m, (1 + iterLog (j + 2) N) ^ ((1 : ℝ) / 4)) *
          (1 + iterLog (m + 2) N) ^ ((3 : ℝ) / 4) :=
        mul_nonneg (mul_nonneg (le_of_lt hCm_pos) hprod_nn) htail_nn
      have hmul := le_trans (le_trans hstep (mul_le_mul_of_nonneg_right hDs2 hfac_nn))
        (mul_le_mul_of_nonneg_left hfac_le hDs2_nn)
      have hC_ge : C_m * C_step ≤ C_next := le_max_right _ _
      have h1l1_nn : 0 ≤ (1 + iterLog 1 N) ^ ((1 : ℝ) / 4) :=
        Real.rpow_nonneg (by linarith [iterLog_nonneg 1 hN_nn]) _
      rw [Finset.prod_range_succ']
      calc D N
          ≤ (C_m * (∏ j ∈ Finset.range m, (1 + iterLog (j + 2) N) ^ ((1 : ℝ) / 4)) *
              (1 + iterLog (m + 2) N) ^ ((3 : ℝ) / 4)) *
              (C_step * (1 + iterLog 1 N) ^ ((1 : ℝ) / 4)) := hmul
        _ = (C_m * C_step) *
              (((∏ j ∈ Finset.range m, (1 + iterLog (j + 1 + 1) N) ^ ((1 : ℝ) / 4)) *
                (1 + iterLog (0 + 1) N) ^ ((1 : ℝ) / 4)) *
               (1 + iterLog (m + 2) N) ^ ((3 : ℝ) / 4)) := by ring
        _ ≤ C_next *
              (((∏ j ∈ Finset.range m, (1 + iterLog (j + 1 + 1) N) ^ ((1 : ℝ) / 4)) *
                (1 + iterLog (0 + 1) N) ^ ((1 : ℝ) / 4)) *
               (1 + iterLog (m + 2) N) ^ ((3 : ℝ) / 4)) :=
            mul_le_mul_of_nonneg_right hC_ge (mul_nonneg (mul_nonneg hprod_nn h1l1_nn) htail_nn)
        _ = C_next * ((∏ j ∈ Finset.range m, (1 + iterLog (j + 1 + 1) N) ^ ((1 : ℝ) / 4)) *
              (1 + iterLog (0 + 1) N) ^ ((1 : ℝ) / 4)) *
              (1 + iterLog (m + 2) N) ^ ((3 : ℝ) / 4) := by ring

/-- Tail absorption lemma for `iterLog`. -/
lemma iterated_log_tail_eps_bound
    (r : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C_tail C_tail' : ℝ, 0 < C_tail ∧ 0 < C_tail' ∧ ∀ N ≥ 1,
      (1 + iterLog (r + 1) N) ^ ((1 : ℝ) / 4) *
        (1 + iterLog (r + 2) N) ^ ((3 : ℝ) / 4) ≤
          C_tail * (1 + iterLog (r + 1) N) ^ ((1 : ℝ) / 4 + ε) ∧
      (1 + iterLog (r + 1) N) ^ ((1 : ℝ) / 4) *
        (1 + iterLog (r + 2) N) ^ ((3 : ℝ) / 4) ≤
          C_tail' * (1 + iterLog r N) ^ ε := by
  set α : ℝ := (4 / 3) * ε
  have hα : 0 < α := by positivity
  set C_tail : ℝ := (1 + 1 / α) ^ ((3 : ℝ) / 4)
  have hC_tail_pos : 0 < C_tail := Real.rpow_pos_of_pos (by positivity) _
  set β : ℝ := ε / ((1 : ℝ) / 4 + ε)
  have hβ : 0 < β := by positivity
  set C_tail' : ℝ := C_tail * (1 + 1 / β) ^ ((1 : ℝ) / 4 + ε)
  have hC_tail'_pos : 0 < C_tail' :=
    mul_pos hC_tail_pos (Real.rpow_pos_of_pos (by positivity) _)
  refine ⟨C_tail, C_tail', hC_tail_pos, hC_tail'_pos, ?_⟩
  intro N hN
  have hN_nn : 0 ≤ N := by linarith
  set u : ℝ := 1 + iterLog (r + 1) N
  have hu_ge1 : 1 ≤ u := by linarith [iterLog_nonneg (r + 1) hN_nn]
  have hlog2_eq : iterLog (r + 2) N = Real.log u := rfl
  have h2_nn : 0 ≤ 1 + iterLog (r + 2) N := by linarith [iterLog_nonneg (r + 2) hN_nn]
  have h2_le_uα : 1 + iterLog (r + 2) N ≤ (1 + 1 / α) * u ^ α := by
    rw [hlog2_eq]; exact one_add_log_le_rpow hu_ge1 hα
  have hpow2 : (1 + iterLog (r + 2) N) ^ ((3 : ℝ) / 4) ≤ C_tail * u ^ ε := by
    calc (1 + iterLog (r + 2) N) ^ ((3 : ℝ) / 4)
        ≤ ((1 + 1 / α) * u ^ α) ^ ((3 : ℝ) / 4) :=
          Real.rpow_le_rpow h2_nn h2_le_uα (by norm_num)
      _ = C_tail * (u ^ α) ^ ((3 : ℝ) / 4) :=
          Real.mul_rpow (by positivity) (Real.rpow_nonneg (by linarith) _)
      _ = C_tail * u ^ (α * ((3 : ℝ) / 4)) := by
          rw [← Real.rpow_mul (by linarith)]
      _ = C_tail * u ^ ε := by
          congr 2; simp only [α]; ring
  have hfirst : u ^ ((1 : ℝ) / 4) * (1 + iterLog (r + 2) N) ^ ((3 : ℝ) / 4) ≤
      C_tail * u ^ ((1 : ℝ) / 4 + ε) := by
    have hu14_nn : 0 ≤ u ^ ((1 : ℝ) / 4) := Real.rpow_nonneg (by linarith) _
    calc u ^ ((1 : ℝ) / 4) * (1 + iterLog (r + 2) N) ^ ((3 : ℝ) / 4)
        ≤ u ^ ((1 : ℝ) / 4) * (C_tail * u ^ ε) :=
          mul_le_mul_of_nonneg_left hpow2 hu14_nn
      _ = C_tail * (u ^ ((1 : ℝ) / 4) * u ^ ε) := by ring
      _ = C_tail * u ^ ((1 : ℝ) / 4 + ε) := by
          rw [← Real.rpow_add (by linarith)]
  refine ⟨hfirst, ?_⟩
  set v : ℝ := 1 + iterLog r N
  have hv_ge1 : 1 ≤ v := by linarith [iterLog_nonneg r hN_nn]
  have hlog1_eq : iterLog (r + 1) N = Real.log v := rfl
  have hu_le_vβ : u ≤ (1 + 1 / β) * v ^ β := by
    change 1 + iterLog (r + 1) N ≤ (1 + 1 / β) * v ^ β
    rw [hlog1_eq]; exact one_add_log_le_rpow hv_ge1 hβ
  have hupow : u ^ ((1 : ℝ) / 4 + ε) ≤
      (1 + 1 / β) ^ ((1 : ℝ) / 4 + ε) * v ^ ε := by
    have hexp_nn : 0 ≤ (1 : ℝ) / 4 + ε := by linarith
    calc u ^ ((1 : ℝ) / 4 + ε)
        ≤ ((1 + 1 / β) * v ^ β) ^ ((1 : ℝ) / 4 + ε) :=
          Real.rpow_le_rpow (by linarith) hu_le_vβ hexp_nn
      _ = (1 + 1 / β) ^ ((1 : ℝ) / 4 + ε) * (v ^ β) ^ ((1 : ℝ) / 4 + ε) :=
          Real.mul_rpow (by positivity) (Real.rpow_nonneg (by linarith) _)
      _ = (1 + 1 / β) ^ ((1 : ℝ) / 4 + ε) * v ^ (β * ((1 : ℝ) / 4 + ε)) := by
          rw [← Real.rpow_mul (by linarith)]
      _ = (1 + 1 / β) ^ ((1 : ℝ) / 4 + ε) * v ^ ε := by
          congr 2
          simp only [β]
          field_simp
  calc u ^ ((1 : ℝ) / 4) * (1 + iterLog (r + 2) N) ^ ((3 : ℝ) / 4)
      ≤ C_tail * u ^ ((1 : ℝ) / 4 + ε) := hfirst
    _ ≤ C_tail * ((1 + 1 / β) ^ ((1 : ℝ) / 4 + ε) * v ^ ε) :=
        mul_le_mul_of_nonneg_left hupow (le_of_lt hC_tail_pos)
    _ = C_tail' * v ^ ε := by simp only [C_tail']; ring

/-- Full arbitrary depth-`r` decoupling recursion matching Theorem 1.1(a)(iii)
(both Equation (1.7) and Equation (1.8)) verbatim for any `D : ℝ → ℝ` obeying
the coarse-scale decoupling recurrence. -/
theorem iterated_log_depth_r_eps_bound
    {D : ℝ → ℝ} {N_stop C_base C_triv C_step : ℝ}
    (hN_stop : Real.exp 75 ≤ N_stop)
    (hC_base : 1 ≤ C_base)
    (hC_triv : 0 ≤ C_triv)
    (hC_step : 1 ≤ C_step)
    (hD_base : ∀ N ≤ N_stop, D N ≤ C_base)
    (hD_triv : ∀ N ≥ 1, D N ≤ C_triv * N)
    (hD_step : ∀ N > N_stop,
      D N ≤ D (stepScale N) * (C_step * (1 + Real.log N) ^ ((1 : ℝ) / 4)))
    (r : ℕ) (hr : 1 ≤ r) {ε : ℝ} (hε : 0 < ε) :
    ∃ C C' : ℝ, 0 < C ∧ 0 < C' ∧ ∀ N ≥ 1,
      D N ≤ C * (∏ j ∈ Finset.range r, (1 + iterLog (j + 1) N) ^ ((1 : ℝ) / 4)) *
        (1 + iterLog (r + 1) N) ^ ((1 : ℝ) / 4 + ε) ∧
      D N ≤ C' * (∏ j ∈ Finset.range (r - 1), (1 + iterLog (j + 1) N) ^ ((1 : ℝ) / 4)) *
        (1 + iterLog r N) ^ ((1 : ℝ) / 4 + ε) := by
  obtain ⟨C_k, hCk_pos, hCk⟩ :=
    iterated_log_kstep_bound hN_stop hC_base hC_triv hC_step hD_base hD_triv hD_step (r + 1)
  obtain ⟨C_tail, C_tail', hCt_pos, hCt'_pos, hTail⟩ := iterated_log_tail_eps_bound r hε
  refine ⟨C_k * C_tail, C_k * C_tail', mul_pos hCk_pos hCt_pos, mul_pos hCk_pos hCt'_pos, ?_⟩
  intro N hN
  have hN_nn : 0 ≤ N := by linarith
  have hD := hCk N hN
  obtain ⟨hT1, hT2⟩ := hTail N hN
  have hprod_r_nn : 0 ≤ ∏ j ∈ Finset.range r, (1 + iterLog (j + 1) N) ^ ((1 : ℝ) / 4) :=
    Finset.prod_nonneg fun j _ => Real.rpow_nonneg (by linarith [iterLog_nonneg (j + 1) hN_nn]) _
  rw [Finset.prod_range_succ] at hD
  have h1 : D N ≤ (C_k * C_tail) *
      (∏ j ∈ Finset.range r, (1 + iterLog (j + 1) N) ^ ((1 : ℝ) / 4)) *
      (1 + iterLog (r + 1) N) ^ ((1 : ℝ) / 4 + ε) := by
    calc D N
        ≤ C_k * (∏ j ∈ Finset.range r, (1 + iterLog (j + 1) N) ^ ((1 : ℝ) / 4)) *
            ((1 + iterLog (r + 1) N) ^ ((1 : ℝ) / 4) *
             (1 + iterLog (r + 2) N) ^ ((3 : ℝ) / 4)) := by linarith
      _ ≤ C_k * (∏ j ∈ Finset.range r, (1 + iterLog (j + 1) N) ^ ((1 : ℝ) / 4)) *
            (C_tail * (1 + iterLog (r + 1) N) ^ ((1 : ℝ) / 4 + ε)) :=
          mul_le_mul_of_nonneg_left hT1 (mul_nonneg (le_of_lt hCk_pos) hprod_r_nn)
      _ = (C_k * C_tail) *
            (∏ j ∈ Finset.range r, (1 + iterLog (j + 1) N) ^ ((1 : ℝ) / 4)) *
            (1 + iterLog (r + 1) N) ^ ((1 : ℝ) / 4 + ε) := by ring
  refine ⟨h1, ?_⟩
  have h2_mid : D N ≤ (C_k * C_tail') *
      (∏ j ∈ Finset.range r, (1 + iterLog (j + 1) N) ^ ((1 : ℝ) / 4)) *
      (1 + iterLog r N) ^ ε := by
    calc D N
        ≤ C_k * (∏ j ∈ Finset.range r, (1 + iterLog (j + 1) N) ^ ((1 : ℝ) / 4)) *
            ((1 + iterLog (r + 1) N) ^ ((1 : ℝ) / 4) *
             (1 + iterLog (r + 2) N) ^ ((3 : ℝ) / 4)) := by linarith
      _ ≤ C_k * (∏ j ∈ Finset.range r, (1 + iterLog (j + 1) N) ^ ((1 : ℝ) / 4)) *
            (C_tail' * (1 + iterLog r N) ^ ε) :=
          mul_le_mul_of_nonneg_left hT2 (mul_nonneg (le_of_lt hCk_pos) hprod_r_nn)
      _ = (C_k * C_tail') *
            (∏ j ∈ Finset.range r, (1 + iterLog (j + 1) N) ^ ((1 : ℝ) / 4)) *
            (1 + iterLog r N) ^ ε := by ring
  have hr_eq : r = (r - 1) + 1 := (Nat.sub_add_cancel hr).symm
  have hprod_split :
      ∏ j ∈ Finset.range r, (1 + iterLog (j + 1) N) ^ ((1 : ℝ) / 4) =
      (∏ j ∈ Finset.range (r - 1), (1 + iterLog (j + 1) N) ^ ((1 : ℝ) / 4)) *
        (1 + iterLog r N) ^ ((1 : ℝ) / 4) := by
    conv_lhs => rw [hr_eq, Finset.prod_range_succ, ← hr_eq]
  have hr_pos : 0 < 1 + iterLog r N := by linarith [iterLog_nonneg r hN_nn]
  have hpow_merge : (1 + iterLog r N) ^ ((1 : ℝ) / 4) * (1 + iterLog r N) ^ ε =
      (1 + iterLog r N) ^ ((1 : ℝ) / 4 + ε) := (Real.rpow_add hr_pos _ _).symm
  calc D N
      ≤ (C_k * C_tail') *
          (∏ j ∈ Finset.range r, (1 + iterLog (j + 1) N) ^ ((1 : ℝ) / 4)) *
          (1 + iterLog r N) ^ ε := h2_mid
    _ = (C_k * C_tail') *
          (∏ j ∈ Finset.range (r - 1), (1 + iterLog (j + 1) N) ^ ((1 : ℝ) / 4)) *
          ((1 + iterLog r N) ^ ((1 : ℝ) / 4) * (1 + iterLog r N) ^ ε) := by
          rw [hprod_split]; ring
    _ = (C_k * C_tail') *
          (∏ j ∈ Finset.range (r - 1), (1 + iterLog (j + 1) N) ^ ((1 : ℝ) / 4)) *
          (1 + iterLog r N) ^ ((1 : ℝ) / 4 + ε) := by rw [hpow_merge]

/-! ## Part B: Fixed Step-2δ Sharp Lower Bound Embedding (Theorem 1.1(b)) -/

/-- Embedded paraboloid grid point at spacing `2δ`. -/
def gridPoint (δ : ℝ) (b : ℕ × ℕ) : Fin 3 → ℝ :=
  ![2 * δ * (b.1 : ℝ), 2 * δ * (b.2 : ℝ),
    1 - 2 * δ ^ 2 * ((b.1 : ℝ) ^ 2 + (b.2 : ℝ) ^ 2)]

/-- Radial projection of `gridPoint δ b` onto the unit sphere `S²`. -/
noncomputable def projCenter (δ : ℝ) (b : ℕ × ℕ) : Fin 3 → ℝ :=
  (1 / inorm3 (gridPoint δ b)) • gridPoint δ b

lemma inormSq3_gridPoint (δ : ℝ) (b : ℕ × ℕ) :
    inormSq3 (gridPoint δ b) = 1 + 4 * δ ^ 4 * ((b.1 : ℝ) ^ 2 + (b.2 : ℝ) ^ 2) ^ 2 := by
  simp only [inormSq3_eq, gridPoint, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

lemma gridPoint_inorm3_ge_one (δ : ℝ) (b : ℕ × ℕ) : 1 ≤ inorm3 (gridPoint δ b) := by
  unfold inorm3
  rw [inormSq3_gridPoint]
  have hnn : 0 ≤ 4 * δ ^ 4 * ((b.1 : ℝ) ^ 2 + (b.2 : ℝ) ^ 2) ^ 2 := by positivity
  calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ Real.sqrt (1 + 4 * δ ^ 4 * ((b.1 : ℝ) ^ 2 + (b.2 : ℝ) ^ 2) ^ 2) :=
        Real.sqrt_le_sqrt (by linarith)

/-- Exact radial error bound for the step-`2δ` embedded grid points. -/
theorem grid_radial_error_bound
    {δ : ℝ} {M : ℕ} {b : ℕ × ℕ}
    (hδ_pos : 0 < δ)
    (hM_le : (M : ℝ) ≤ (1 / 16) * (Real.sqrt δ)⁻¹)
    (hb1 : b.1 < M) (hb2 : b.2 < M) :
    |inormSq3 (gridPoint δ b) - 1| ≤ (1 / 4096) * δ ^ 2 := by
  have heq : inormSq3 (gridPoint δ b) - 1 =
      4 * δ ^ 4 * ((b.1 : ℝ) ^ 2 + (b.2 : ℝ) ^ 2) ^ 2 := by
    rw [inormSq3_gridPoint]; ring
  rw [heq, abs_of_nonneg (by positivity)]
  have h1 : (b.1 : ℝ) ≤ M := by exact_mod_cast le_of_lt hb1
  have h2 : (b.2 : ℝ) ≤ M := by exact_mod_cast le_of_lt hb2
  have hsqM : (M : ℝ) ^ 2 ≤ (1 / 256) * δ⁻¹ := by
    have hsqrt_pos : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ_pos
    have hinv_sq : ((Real.sqrt δ)⁻¹) ^ 2 = δ⁻¹ := by
      rw [inv_pow, Real.sq_sqrt (le_of_lt hδ_pos)]
    have hsq : (M : ℝ) ^ 2 ≤ ((1 / 16) * (Real.sqrt δ)⁻¹) ^ 2 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) M]
    calc (M : ℝ) ^ 2
        ≤ ((1 / 16) * (Real.sqrt δ)⁻¹) ^ 2 := hsq
      _ = (1 / 256) * ((Real.sqrt δ)⁻¹) ^ 2 := by ring
      _ = (1 / 256) * δ⁻¹ := by rw [hinv_sq]
  have hsum : (b.1 : ℝ) ^ 2 + (b.2 : ℝ) ^ 2 ≤ (1 / 128) * δ⁻¹ := by
    have hb1sq : (b.1 : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) b.1]
    have hb2sq : (b.2 : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) b.2]
    linarith
  have hsum_sq : ((b.1 : ℝ) ^ 2 + (b.2 : ℝ) ^ 2) ^ 2 ≤ (1 / 16384) * (δ⁻¹) ^ 2 := by
    have hnn : 0 ≤ (b.1 : ℝ) ^ 2 + (b.2 : ℝ) ^ 2 := by positivity
    nlinarith
  have hmul : 4 * δ ^ 4 * ((b.1 : ℝ) ^ 2 + (b.2 : ℝ) ^ 2) ^ 2 ≤
      4 * δ ^ 4 * ((1 / 16384) * (δ⁻¹) ^ 2) :=
    mul_le_mul_of_nonneg_left hsum_sq (by positivity)
  have hsimp : 4 * δ ^ 4 * ((1 / 16384) * (δ⁻¹) ^ 2) = (1 / 4096) * δ ^ 2 := by
    field_simp
    ring
  linarith

lemma gridPoint_sub_projCenter_le
    {δ : ℝ} {M : ℕ} {b : ℕ × ℕ}
    (hδ_pos : 0 < δ)
    (hM_le : (M : ℝ) ≤ (1 / 16) * (Real.sqrt δ)⁻¹)
    (hb1 : b.1 < M) (hb2 : b.2 < M) :
    inorm3 (gridPoint δ b - projCenter δ b) ≤ (1 / 8192) * δ ^ 2 := by
  have hr1 : 1 ≤ inorm3 (gridPoint δ b) := gridPoint_inorm3_ge_one δ b
  have hr_pos : 0 < inorm3 (gridPoint δ b) := by linarith
  have hdiff_eq : gridPoint δ b - projCenter δ b =
      ((inorm3 (gridPoint δ b) - 1) / inorm3 (gridPoint δ b)) • gridPoint δ b := by
    ext i
    simp only [projCenter, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [ne_of_gt hr_pos]
  have hnorm_eq : inorm3 (gridPoint δ b - projCenter δ b) = inorm3 (gridPoint δ b) - 1 := by
    rw [hdiff_eq, inorm3_smul, abs_of_nonneg (div_nonneg (by linarith) (le_of_lt hr_pos))]
    field_simp [ne_of_gt hr_pos]
  rw [hnorm_eq]
  have hrad := grid_radial_error_bound hδ_pos hM_le hb1 hb2
  have hr_sq : inorm3 (gridPoint δ b) ^ 2 = inormSq3 (gridPoint δ b) := inorm3_sq _
  have hrad' : inorm3 (gridPoint δ b) ^ 2 - 1 ≤ (1 / 4096) * δ ^ 2 := by
    rw [hr_sq]
    exact le_trans (le_abs_self _) hrad
  nlinarith

/-- Projected sphere centers of the step-`2δ` grid are `δ`-separated. -/
theorem grid_centers_delta_separated
    {δ : ℝ} {M : ℕ} {b b' : ℕ × ℕ}
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 4096)
    (hM_le : (M : ℝ) ≤ (1 / 16) * (Real.sqrt δ)⁻¹)
    (hb1 : b.1 < M) (hb2 : b.2 < M)
    (hb'1 : b'.1 < M) (hb'2 : b'.2 < M)
    (hne : b ≠ b') :
    δ ≤ inorm3 (projCenter δ b - projCenter δ b') := by
  have hgrid_sep : 2 * δ ≤ inorm3 (gridPoint δ b - gridPoint δ b') := by
    have hsq : (2 * δ) ^ 2 ≤ inormSq3 (gridPoint δ b - gridPoint δ b') := by
      rw [inormSq3_eq]
      simp only [Pi.sub_apply, gridPoint, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hor : b.1 ≠ b'.1 ∨ b.2 ≠ b'.2 := by
        by_contra h
        exact hne (Prod.ext (by tauto) (by tauto))
      rcases hor with h1 | h2
      · have hdiff1 : (1 : ℝ) ≤ |(b.1 : ℝ) - (b'.1 : ℝ)| := by
          rcases lt_or_gt_of_ne h1 with hlt | hgt
          · have : (b.1 : ℝ) + 1 ≤ b'.1 := by exact_mod_cast hlt
            rw [abs_of_neg (by linarith)]; linarith
          · have : (b'.1 : ℝ) + 1 ≤ b.1 := by exact_mod_cast hgt
            rw [abs_of_pos (by linarith)]; linarith
        have hsq1 : (2 * δ) ^ 2 ≤ (2 * δ * (b.1 : ℝ) - 2 * δ * (b'.1 : ℝ)) ^ 2 := by
          have : 2 * δ * (b.1 : ℝ) - 2 * δ * (b'.1 : ℝ) = 2 * δ * ((b.1 : ℝ) - (b'.1 : ℝ)) := by
            ring
          rw [this, mul_pow]
          have h1sq : (1 : ℝ) ≤ ((b.1 : ℝ) - (b'.1 : ℝ)) ^ 2 := by
            rw [← sq_abs]; nlinarith
          nlinarith [sq_nonneg (2 * δ)]
        nlinarith [sq_nonneg (2 * δ * (b.2 : ℝ) - 2 * δ * (b'.2 : ℝ)),
          sq_nonneg (gridPoint δ b 2 - gridPoint δ b' 2)]
      · have hdiff2 : (1 : ℝ) ≤ |(b.2 : ℝ) - (b'.2 : ℝ)| := by
          rcases lt_or_gt_of_ne h2 with hlt | hgt
          · have : (b.2 : ℝ) + 1 ≤ b'.2 := by exact_mod_cast hlt
            rw [abs_of_neg (by linarith)]; linarith
          · have : (b'.2 : ℝ) + 1 ≤ b.2 := by exact_mod_cast hgt
            rw [abs_of_pos (by linarith)]; linarith
        have hsq2 : (2 * δ) ^ 2 ≤ (2 * δ * (b.2 : ℝ) - 2 * δ * (b'.2 : ℝ)) ^ 2 := by
          have : 2 * δ * (b.2 : ℝ) - 2 * δ * (b'.2 : ℝ) = 2 * δ * ((b.2 : ℝ) - (b'.2 : ℝ)) := by
            ring
          rw [this, mul_pow]
          have h2sq : (1 : ℝ) ≤ ((b.2 : ℝ) - (b'.2 : ℝ)) ^ 2 := by
            rw [← sq_abs]; nlinarith
          nlinarith [sq_nonneg (2 * δ)]
        nlinarith [sq_nonneg (2 * δ * (b.1 : ℝ) - 2 * δ * (b'.1 : ℝ)),
          sq_nonneg (gridPoint δ b 2 - gridPoint δ b' 2)]
    calc 2 * δ = Real.sqrt ((2 * δ) ^ 2) := (Real.sqrt_sq (by linarith)).symm
      _ ≤ Real.sqrt (inormSq3 (gridPoint δ b - gridPoint δ b')) := Real.sqrt_le_sqrt hsq
  have hp1 := gridPoint_sub_projCenter_le hδ_pos hM_le hb1 hb2
  have hp2 := gridPoint_sub_projCenter_le hδ_pos hM_le hb'1 hb'2
  have htri1 := inorm3_sub_le_add (gridPoint δ b) (projCenter δ b) (gridPoint δ b')
  have htri2 := inorm3_sub_le_add (projCenter δ b) (projCenter δ b') (gridPoint δ b')
  rw [inorm3_sub_comm (projCenter δ b') (gridPoint δ b')] at htri2
  nlinarith

/-- Any ball of radius `δ² / 100` around `gridPoint δ b` lies inside the `A`-cap around
`projCenter δ b` for all `A ≥ 1`. -/
theorem grid_ball_subset_cap
    {A δ : ℝ} {M : ℕ} {b : ℕ × ℕ} {ξ : Fin 3 → ℝ}
    (hA : 1 ≤ A)
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 4096)
    (hM_le : (M : ℝ) ≤ (1 / 16) * (Real.sqrt δ)⁻¹)
    (hb1 : b.1 < M) (hb2 : b.2 < M)
    (hball : inorm3 (ξ - gridPoint δ b) ≤ δ ^ 2 / 100) :
    inorm3 (ξ - projCenter δ b) ≤ (A / 2) * δ ∧ |inormSq3 ξ - 1| ≤ A * δ ^ 2 := by
  have hp := gridPoint_sub_projCenter_le hδ_pos hM_le hb1 hb2
  have hrad := grid_radial_error_bound hδ_pos hM_le hb1 hb2
  constructor
  · have htri := inorm3_sub_le_add ξ (gridPoint δ b) (projCenter δ b)
    nlinarith
  · set a := gridPoint δ b
    set d := ξ - a
    have hξ : ξ = a + d := by ext i; simp [d]
    have hsq_diff : inormSq3 ξ - inormSq3 a = 2 * idot3 a d + inormSq3 d := by
      rw [hξ, inormSq3_add]; ring
    have ha_le2 : inorm3 a ≤ 2 := by
      have ha_sq : inormSq3 a ≤ 4 := by
        have h1 : inormSq3 a - 1 ≤ (1 / 4096) * δ ^ 2 := le_trans (le_abs_self _) hrad
        nlinarith
      calc inorm3 a = Real.sqrt (inormSq3 a) := rfl
        _ ≤ Real.sqrt (2 ^ 2) := Real.sqrt_le_sqrt (by linarith)
        _ = 2 := Real.sqrt_sq (by norm_num)
    have hcs : |idot3 a d| ≤ inorm3 a * inorm3 d := abs_idot3_le_inorm3_mul a d
    have hcs_bound : |idot3 a d| ≤ 2 * (δ ^ 2 / 100) := by
      have hd_nn : 0 ≤ inorm3 d := inorm3_nonneg d
      nlinarith
    have hd_sq : inormSq3 d ≤ (δ ^ 2 / 100) ^ 2 := by
      rw [← inorm3_sq d]
      nlinarith [inorm3_nonneg d]
    have hdiff_abs : |inormSq3 ξ - inormSq3 a| ≤ 4 * (δ ^ 2 / 100) + (δ ^ 2 / 100) ^ 2 := by
      rw [hsq_diff]
      have h1 : |2 * idot3 a d + inormSq3 d| ≤ |2 * idot3 a d| + |inormSq3 d| := abs_add_le _ _
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_nonneg (inormSq3_nonneg d)] at h1
      linarith
    have htri : |inormSq3 ξ - 1| ≤ |inormSq3 ξ - inormSq3 a| + |inormSq3 a - 1| := by
      have : inormSq3 ξ - 1 = (inormSq3 ξ - inormSq3 a) + (inormSq3 a - 1) := by ring
      rw [this]
      exact abs_add_le _ _
    have hδ2_le : δ ^ 2 ≤ 1 := by nlinarith
    have hδ4 : δ ^ 4 ≤ δ ^ 2 := by nlinarith [sq_nonneg δ]
    nlinarith

/-- Exact bijection between equal differences of embedded grid points and integer rectangles. -/
theorem grid_diff_bijection_rectangles
    {δ : ℝ} (hδ : δ ≠ 0) (b₁ b₂ b₃ b₄ : ℕ × ℕ) :
    gridPoint δ b₁ - gridPoint δ b₂ = gridPoint δ b₃ - gridPoint δ b₄ ↔
      (b₁.1 + b₄.1 = b₂.1 + b₃.1 ∧
       b₁.2 + b₄.2 = b₂.2 + b₃.2 ∧
       b₁.1 ^ 2 + b₁.2 ^ 2 + b₄.1 ^ 2 + b₄.2 ^ 2 =
         b₂.1 ^ 2 + b₂.2 ^ 2 + b₃.1 ^ 2 + b₃.2 ^ 2) := by
  have h2δ : (2 * δ : ℝ) ≠ 0 := mul_ne_zero (by norm_num) hδ
  have h2δ2 : (2 * δ ^ 2 : ℝ) ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hδ)
  constructor
  · intro h
    have h0 := congr_fun h 0
    have h1 := congr_fun h 1
    have h2 := congr_fun h 2
    simp only [Pi.sub_apply, gridPoint, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at h0 h1 h2
    refine ⟨?_, ?_, ?_⟩
    · have h0' : (b₁.1 : ℝ) + b₄.1 = b₂.1 + b₃.1 := by
        apply mul_left_cancel₀ h2δ; linarith
      exact_mod_cast h0'
    · have h1' : (b₁.2 : ℝ) + b₄.2 = b₂.2 + b₃.2 := by
        apply mul_left_cancel₀ h2δ; linarith
      exact_mod_cast h1'
    · have h2' : ((b₁.1 : ℝ) ^ 2 + (b₁.2 : ℝ) ^ 2 + (b₄.1 : ℝ) ^ 2 + (b₄.2 : ℝ) ^ 2) =
          (b₂.1 : ℝ) ^ 2 + (b₂.2 : ℝ) ^ 2 + (b₃.1 : ℝ) ^ 2 + (b₃.2 : ℝ) ^ 2 := by
        apply mul_left_cancel₀ h2δ2; linarith
      exact_mod_cast h2'
  · rintro ⟨h0, h1, h2⟩
    have h0r : (b₁.1 : ℝ) + b₄.1 = b₂.1 + b₃.1 := by exact_mod_cast h0
    have h1r : (b₁.2 : ℝ) + b₄.2 = b₂.2 + b₃.2 := by exact_mod_cast h1
    have h2r : (b₁.1 : ℝ) ^ 2 + (b₁.2 : ℝ) ^ 2 + (b₄.1 : ℝ) ^ 2 + (b₄.2 : ℝ) ^ 2 =
        (b₂.1 : ℝ) ^ 2 + (b₂.2 : ℝ) ^ 2 + (b₃.1 : ℝ) ^ 2 + (b₃.2 : ℝ) ^ 2 := by
      exact_mod_cast h2
    ext ν
    fin_cases ν
    · simp only [Pi.sub_apply, gridPoint, Fin.zero_eta, Matrix.cons_val_zero]
      have : (b₁.1 : ℝ) - b₂.1 = b₃.1 - b₄.1 := by linarith
      calc 2 * δ * (b₁.1 : ℝ) - 2 * δ * (b₂.1 : ℝ)
          = 2 * δ * ((b₁.1 : ℝ) - b₂.1) := by ring
        _ = 2 * δ * ((b₃.1 : ℝ) - b₄.1) := by rw [this]
        _ = 2 * δ * (b₃.1 : ℝ) - 2 * δ * (b₄.1 : ℝ) := by ring
    · simp only [Pi.sub_apply, gridPoint, Fin.mk_one, Matrix.cons_val_one]
      have : (b₁.2 : ℝ) - b₂.2 = b₃.2 - b₄.2 := by linarith
      calc 2 * δ * (b₁.2 : ℝ) - 2 * δ * (b₂.2 : ℝ)
          = 2 * δ * ((b₁.2 : ℝ) - b₂.2) := by ring
        _ = 2 * δ * ((b₃.2 : ℝ) - b₄.2) := by rw [this]
        _ = 2 * δ * (b₃.2 : ℝ) - 2 * δ * (b₄.2 : ℝ) := by ring
    · simp only [Pi.sub_apply, gridPoint, Fin.reduceFinMk, Matrix.cons_val]
      have : ((b₁.1 : ℝ) ^ 2 + (b₁.2 : ℝ) ^ 2) - ((b₂.1 : ℝ) ^ 2 + (b₂.2 : ℝ) ^ 2) =
          ((b₃.1 : ℝ) ^ 2 + (b₃.2 : ℝ) ^ 2) - ((b₄.1 : ℝ) ^ 2 + (b₄.2 : ℝ) ^ 2) := by linarith
      calc (1 - 2 * δ ^ 2 * ((b₁.1 : ℝ) ^ 2 + (b₁.2 : ℝ) ^ 2)) -
            (1 - 2 * δ ^ 2 * ((b₂.1 : ℝ) ^ 2 + (b₂.2 : ℝ) ^ 2))
          = -(2 * δ ^ 2) * (((b₁.1 : ℝ) ^ 2 + (b₁.2 : ℝ) ^ 2) -
              ((b₂.1 : ℝ) ^ 2 + (b₂.2 : ℝ) ^ 2)) := by ring
        _ = -(2 * δ ^ 2) * (((b₃.1 : ℝ) ^ 2 + (b₃.2 : ℝ) ^ 2) -
              ((b₄.1 : ℝ) ^ 2 + (b₄.2 : ℝ) ^ 2)) := by rw [this]
        _ = (1 - 2 * δ ^ 2 * ((b₃.1 : ℝ) ^ 2 + (b₃.2 : ℝ) ^ 2)) -
            (1 - 2 * δ ^ 2 * ((b₄.1 : ℝ) ^ 2 + (b₄.2 : ℝ) ^ 2)) := by ring

/-! ### Part B.5: Coprime Rotated-Rectangle Counting (Lai–Xu Lemma 5.2) -/

/-- Index type for the `M × M` integer grid. -/
abbrev GridIdx (M : ℕ) := Fin M × Fin M

/-- Predicate characterizing integer rectangles `(b₁, b₂, b₃, b₄)` in `(Fin M × Fin M)⁴`. -/
def isRectQuad {M : ℕ} (q : GridIdx M × GridIdx M × GridIdx M × GridIdx M) : Prop :=
  q.1.1.val + q.2.2.2.1.val = q.2.1.1.val + q.2.2.1.1.val ∧
  q.1.2.val + q.2.2.2.2.val = q.2.1.2.val + q.2.2.1.2.val ∧
  q.1.1.val ^ 2 + q.1.2.val ^ 2 + q.2.2.2.1.val ^ 2 + q.2.2.2.2.val ^ 2 =
    q.2.1.1.val ^ 2 + q.2.1.2.val ^ 2 + q.2.2.1.1.val ^ 2 + q.2.2.1.2.val ^ 2

instance (M : ℕ) : DecidablePred (@isRectQuad M) := fun _ => by
  unfold isRectQuad
  infer_instance

/-- Finset of all integer rectangles in `(Fin M × Fin M)⁴`. -/
def rectFinset (M : ℕ) : Finset (GridIdx M × GridIdx M × GridIdx M × GridIdx M) :=
  Finset.univ.filter isRectQuad

/-- Total count of integer rectangles in `{0, ..., M-1}²`. -/
def rectCount (M : ℕ) : ℕ := (rectFinset M).card

/-- Diagonal lower bound: `rectCount M ≥ M⁴` for all `M`. -/
lemma rectCount_ge_pow_four (M : ℕ) : M ^ 4 ≤ rectCount M := by
  let diag : GridIdx M × GridIdx M → GridIdx M × GridIdx M × GridIdx M × GridIdx M :=
    fun p => (p.1, p.2, p.1, p.2)
  have hinj : Function.Injective diag := by
    intro p₁ p₂ h
    simp only [diag, Prod.mk.injEq] at h
    exact Prod.ext h.1 h.2.1
  have hsub : Finset.univ.image diag ⊆ rectFinset M := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨p, _, rfl⟩
    simp only [rectFinset, Finset.mem_filter, Finset.mem_univ, true_and, isRectQuad, diag]
    refine ⟨by ring, by ring, by ring⟩
  have hcard : (Finset.univ.image diag).card ≤ (rectFinset M).card :=
    Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj] at hcard
  have huniv : (Finset.univ : Finset (GridIdx M × GridIdx M)).card = M ^ 4 := by
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    ring
  simpa only [rectCount, huniv] using hcard

/-- Telescoping bound `∑_{d=2}^{n+1} 1/d² ≤ 2/3 - 2/(2n + 3)`. -/
private lemma telescoping_inv_sq_sum_aux (n : ℕ) :
    ∑ d ∈ Finset.Icc 2 (n + 1), (1 : ℝ) / (d : ℝ) ^ 2 ≤
      2 / 3 - 2 / (2 * ((n + 1 : ℕ) : ℝ) + 1) := by
  induction n with
  | zero =>
    have hempty : Finset.Icc (2 : ℕ) 1 = ∅ := by decide
    rw [hempty, Finset.sum_empty]
    norm_num
  | succ n ih =>
    have hnotmem : n + 2 ∉ Finset.Icc 2 (n + 1) := by simp
    have hIcc : Finset.Icc 2 (n + 2) = insert (n + 2) (Finset.Icc 2 (n + 1)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.sum_insert hnotmem]
    set d : ℝ := ((n + 2 : ℕ) : ℝ)
    have hd_ge2 : (2 : ℝ) ≤ d := by
      simp only [d]
      exact_mod_cast (by omega : 2 ≤ n + 2)
    have hprev : 2 * ((n + 1 : ℕ) : ℝ) + 1 = 2 * d - 1 := by
      simp only [d]; push_cast; ring
    have hnext : 2 * ((n + 2 : ℕ) : ℝ) + 1 = 2 * d + 1 := by
      simp only [d]
    have hstep : 1 / d ^ 2 ≤ 2 / (2 * d - 1) - 2 / (2 * d + 1) := by
      have h1 : 0 < 2 * d - 1 := by linarith
      have h2 : 0 < 2 * d + 1 := by linarith
      have h3 : 0 < d ^ 2 := by positivity
      rw [sub_eq_add_neg, ← sub_nonneg]
      have hdiff : 2 / (2 * d - 1) + -(2 / (2 * d + 1)) - 1 / d ^ 2 =
          1 / ((2 * d - 1) * (2 * d + 1) * d ^ 2) := by
        field_simp
        ring
      rw [hdiff]
      positivity
    rw [hprev] at ih
    rw [hnext]
    linarith

private lemma telescoping_inv_sq_sum (s : ℕ) :
    ∑ d ∈ Finset.Icc 2 s, (1 : ℝ) / (d : ℝ) ^ 2 ≤ 2 / 3 := by
  cases s with
  | zero =>
    have : Finset.Icc (2 : ℕ) 0 = ∅ := by decide
    rw [this, Finset.sum_empty]
    norm_num
  | succ n =>
    have h := telescoping_inv_sq_sum_aux n
    have hpos : 0 ≤ 2 / (2 * ((n + 1 : ℕ) : ℝ) + 1) := by positivity
    linarith

/-- Coprime pairs `(j, l) ∈ {1, ..., s}²`. -/
def coprimePairs (s : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 s ×ˢ Finset.Icc 1 s).filter (fun p => Nat.Coprime p.1 p.2)

/-- Exact lower bound on coprime pairs: `|coprimePairs s| ≥ s² / 3`. -/
lemma coprimePairs_card_ge (s : ℕ) :
    (s : ℝ) ^ 2 / 3 ≤ ((coprimePairs s).card : ℝ) := by
  set allPairs := Finset.Icc 1 s ×ˢ Finset.Icc 1 s
  set nonCoprime := allPairs.filter (fun p => ¬ Nat.Coprime p.1 p.2)
  have hsum_card : (coprimePairs s).card + nonCoprime.card = allPairs.card := by
    have hdisj : Disjoint (coprimePairs s) nonCoprime := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [coprimePairs, nonCoprime, Finset.mem_filter] at hp1 hp2
      exact hp2.2 hp1.2
    have hunion : coprimePairs s ∪ nonCoprime = allPairs := by
      ext p
      simp only [coprimePairs, nonCoprime, Finset.mem_union, Finset.mem_filter]
      tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hall_card : allPairs.card = s * s := by
    simp [allPairs, Nat.card_Icc]
  have hsub : nonCoprime ⊆ (Finset.Icc 2 s).biUnion (fun d =>
      (Finset.Icc 1 (s / d) ×ˢ Finset.Icc 1 (s / d)).image (fun q => (d * q.1, d * q.2))) := by
    intro p hp
    simp only [nonCoprime, allPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
    rcases hp with ⟨⟨⟨hj1, hjs⟩, ⟨hl1, hls⟩⟩, hnc⟩
    set d := Nat.gcd p.1 p.2
    have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left p.2 (by omega)
    have hd_ne1 : d ≠ 1 := hnc
    have hd_ge2 : 2 ≤ d := by omega
    have hd_dvd1 : d ∣ p.1 := Nat.gcd_dvd_left p.1 p.2
    have hd_dvd2 : d ∣ p.2 := Nat.gcd_dvd_right p.1 p.2
    have hd_le : d ≤ s := le_trans (Nat.le_of_dvd (by omega) hd_dvd1) hjs
    refine Finset.mem_biUnion.mpr ⟨d, Finset.mem_Icc.mpr ⟨hd_ge2, hd_le⟩, ?_⟩
    rcases hd_dvd1 with ⟨q₁, hq₁⟩
    rcases hd_dvd2 with ⟨q₂, hq₂⟩
    refine Finset.mem_image.mpr ⟨(q₁, q₂), ?_, by exact Prod.ext hq₁.symm hq₂.symm⟩
    simp only [Finset.mem_product, Finset.mem_Icc]
    have hq1_pos : 1 ≤ q₁ := by
      by_contra h
      have : q₁ = 0 := by omega
      rw [this, mul_zero] at hq₁
      omega
    have hq2_pos : 1 ≤ q₂ := by
      by_contra h
      have : q₂ = 0 := by omega
      rw [this, mul_zero] at hq₂
      omega
    have hq1_le : q₁ ≤ s / d := (Nat.le_div_iff_mul_le hd_pos).mpr (by rw [mul_comm]; omega)
    have hq2_le : q₂ ≤ s / d := (Nat.le_div_iff_mul_le hd_pos).mpr (by rw [mul_comm]; omega)
    exact ⟨⟨hq1_pos, hq1_le⟩, ⟨hq2_pos, hq2_le⟩⟩
  have hnc_le : nonCoprime.card ≤ ∑ d ∈ Finset.Icc 2 s, (s / d) * (s / d) := by
    calc nonCoprime.card
        ≤ ((Finset.Icc 2 s).biUnion (fun d =>
            (Finset.Icc 1 (s / d) ×ˢ Finset.Icc 1 (s / d)).image
              (fun q => (d * q.1, d * q.2)))).card := Finset.card_le_card hsub
      _ ≤ ∑ d ∈ Finset.Icc 2 s,
            ((Finset.Icc 1 (s / d) ×ˢ Finset.Icc 1 (s / d)).image
              (fun q => (d * q.1, d * q.2))).card := Finset.card_biUnion_le
      _ ≤ ∑ d ∈ Finset.Icc 2 s,
            (Finset.Icc 1 (s / d) ×ˢ Finset.Icc 1 (s / d)).card :=
            Finset.sum_le_sum fun _ _ => Finset.card_image_le
      _ = ∑ d ∈ Finset.Icc 2 s, (s / d) * (s / d) := by
            refine Finset.sum_congr rfl fun d _ => ?_
            simp [Nat.card_Icc]
  have hnc_real : (nonCoprime.card : ℝ) ≤ (s : ℝ) ^ 2 * (2 / 3) := by
    have h1 : (nonCoprime.card : ℝ) ≤ ∑ d ∈ Finset.Icc 2 s, (((s / d) * (s / d) : ℕ) : ℝ) := by
      exact_mod_cast hnc_le
    have h2 : ∑ d ∈ Finset.Icc 2 s, (((s / d) * (s / d) : ℕ) : ℝ) ≤
        ∑ d ∈ Finset.Icc 2 s, (s : ℝ) ^ 2 * ((1 : ℝ) / (d : ℝ) ^ 2) := by
      refine Finset.sum_le_sum fun d hd => ?_
      have hd_pos : (0 : ℝ) < (d : ℝ) := by
        have := (Finset.mem_Icc.mp hd).1
        exact_mod_cast (by omega : 0 < d)
      have hdiv : ((s / d : ℕ) : ℝ) ≤ (s : ℝ) / (d : ℝ) := Nat.cast_div_le
      have hnn : (0 : ℝ) ≤ ((s / d : ℕ) : ℝ) := Nat.cast_nonneg _
      push_cast
      have hsq : ((s / d : ℕ) : ℝ) * ((s / d : ℕ) : ℝ) ≤ ((s : ℝ) / (d : ℝ)) * ((s : ℝ) / (d : ℝ)) :=
        mul_le_mul hdiv hdiv hnn (div_nonneg (Nat.cast_nonneg s) (le_of_lt hd_pos))
      have hrew : ((s : ℝ) / (d : ℝ)) * ((s : ℝ) / (d : ℝ)) =
          (s : ℝ) ^ 2 * ((1 : ℝ) / (d : ℝ) ^ 2) := by
        field_simp
      linarith
    have h3 : ∑ d ∈ Finset.Icc 2 s, (s : ℝ) ^ 2 * ((1 : ℝ) / (d : ℝ) ^ 2) =
        (s : ℝ) ^ 2 * ∑ d ∈ Finset.Icc 2 s, (1 : ℝ) / (d : ℝ) ^ 2 := by
      rw [← Finset.mul_sum]
    have h4 : ∑ d ∈ Finset.Icc 2 s, (1 : ℝ) / (d : ℝ) ^ 2 ≤ 2 / 3 := telescoping_inv_sq_sum s
    have hs2 : 0 ≤ (s : ℝ) ^ 2 := sq_nonneg _
    nlinarith
  have hsum_real : ((coprimePairs s).card : ℝ) + (nonCoprime.card : ℝ) = (s : ℝ) ^ 2 := by
    have : (coprimePairs s).card + nonCoprime.card = s * s := by rw [hsum_card, hall_card]
    have h' : ((coprimePairs s).card : ℝ) + (nonCoprime.card : ℝ) = (s : ℝ) * (s : ℝ) := by
      exact_mod_cast this
    linarith [sq (s : ℝ)]
  linarith

private def scaleParams (m k : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ × (ℕ × ℕ)) :=
  Finset.Ico (2 * 2 ^ m) (3 * 2 ^ m) ×ˢ
  Finset.Ico 0 (2 ^ m) ×ˢ
  Finset.Ico (2 ^ k) (2 * 2 ^ k) ×ˢ
  Finset.Ico (2 ^ k) (2 * 2 ^ k) ×ˢ
  coprimePairs (2 ^ (m - k))

private def rawRect (p : ℕ × ℕ × ℕ × ℕ × (ℕ × ℕ)) :
    (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ) :=
  let x := p.1
  let y := p.2.1
  let a := p.2.2.1
  let b := p.2.2.2.1
  let j := p.2.2.2.2.1
  let l := p.2.2.2.2.2
  ((x, y), (x + j * a, y + l * a), (x - l * b, y + j * b),
   (x + j * a - l * b, y + l * a + j * b))

private def finQuadToNat {M : ℕ} (q : GridIdx M × GridIdx M × GridIdx M × GridIdx M) :
    (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ) :=
  ((q.1.1.val, q.1.2.val), (q.2.1.1.val, q.2.1.2.val),
   (q.2.2.1.1.val, q.2.2.1.2.val), (q.2.2.2.1.val, q.2.2.2.2.val))

private lemma finQuadToNat_injective (M : ℕ) : Function.Injective (@finQuadToNat M) := by
  intro q₁ q₂ h
  rcases q₁ with ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, ⟨d1, d2⟩⟩
  rcases q₂ with ⟨⟨a1', a2'⟩, ⟨b1', b2'⟩, ⟨c1', c2'⟩, ⟨d1', d2'⟩⟩
  simp only [finQuadToNat, Prod.mk.injEq] at h
  rcases h with ⟨⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, h6⟩, ⟨h7, h8⟩⟩
  exact Prod.ext (Prod.ext (Fin.ext h1) (Fin.ext h2))
    (Prod.ext (Prod.ext (Fin.ext h3) (Fin.ext h4))
      (Prod.ext (Prod.ext (Fin.ext h5) (Fin.ext h6))
        (Prod.ext (Fin.ext h7) (Fin.ext h8))))

private lemma scale_dyadic_mul {m k : ℕ} (hk : k ≤ m) :
    2 ^ (m - k) * 2 ^ k = 2 ^ m := by
  rw [← pow_add, Nat.sub_add_cancel hk]

private lemma rawRect_mem_image {M m : ℕ} (hMB : 5 * 2 ^ m ≤ M)
    {z : Σ _k : ℕ, ℕ × ℕ × ℕ × ℕ × (ℕ × ℕ)}
    (hz : z ∈ (Finset.range (m + 1)).sigma (scaleParams m)) :
    rawRect z.2 ∈ (rectFinset M).image finQuadToNat := by
  rcases z with ⟨k, x, y, a, b, j, l⟩
  simp only [Finset.mem_sigma, Finset.mem_range, scaleParams, Finset.mem_product,
    Finset.mem_Ico, coprimePairs, Finset.mem_filter, Finset.mem_Icc] at hz
  rcases hz with ⟨hk_lt, ⟨hx_lo, hx_hi⟩, ⟨_, hy_hi⟩, ⟨_, ha_hi⟩, ⟨_, hb_hi⟩,
    ⟨⟨_, hj_le⟩, ⟨_, hl_le⟩⟩, _⟩
  have hk_le : k ≤ m := by omega
  have hmul : 2 ^ (m - k) * 2 ^ k = 2 ^ m := scale_dyadic_mul hk_le
  have hja : j * a < 2 * 2 ^ m := by
    have h1 : j * a < 2 ^ (m - k) * (2 * 2 ^ k) :=
      lt_of_le_of_lt (Nat.mul_le_mul_right a hj_le)
        (Nat.mul_lt_mul_of_pos_left ha_hi (by positivity))
    calc j * a < 2 ^ (m - k) * (2 * 2 ^ k) := h1
      _ = 2 * (2 ^ (m - k) * 2 ^ k) := by ring
      _ = 2 * 2 ^ m := by rw [hmul]
  have hla : l * a < 2 * 2 ^ m := by
    have h1 : l * a < 2 ^ (m - k) * (2 * 2 ^ k) :=
      lt_of_le_of_lt (Nat.mul_le_mul_right a hl_le)
        (Nat.mul_lt_mul_of_pos_left ha_hi (by positivity))
    calc l * a < 2 ^ (m - k) * (2 * 2 ^ k) := h1
      _ = 2 * (2 ^ (m - k) * 2 ^ k) := by ring
      _ = 2 * 2 ^ m := by rw [hmul]
  have hlb : l * b < 2 * 2 ^ m := by
    have h1 : l * b < 2 ^ (m - k) * (2 * 2 ^ k) :=
      lt_of_le_of_lt (Nat.mul_le_mul_right b hl_le)
        (Nat.mul_lt_mul_of_pos_left hb_hi (by positivity))
    calc l * b < 2 ^ (m - k) * (2 * 2 ^ k) := h1
      _ = 2 * (2 ^ (m - k) * 2 ^ k) := by ring
      _ = 2 * 2 ^ m := by rw [hmul]
  have hjb : j * b < 2 * 2 ^ m := by
    have h1 : j * b < 2 ^ (m - k) * (2 * 2 ^ k) :=
      lt_of_le_of_lt (Nat.mul_le_mul_right b hj_le)
        (Nat.mul_lt_mul_of_pos_left hb_hi (by positivity))
    calc j * b < 2 ^ (m - k) * (2 * 2 ^ k) := h1
      _ = 2 * (2 ^ (m - k) * 2 ^ k) := by ring
      _ = 2 * 2 ^ m := by rw [hmul]
  have hlb_le_x : l * b ≤ x := by omega
  let q : GridIdx M × GridIdx M × GridIdx M × GridIdx M :=
    ((⟨x, by omega⟩, ⟨y, by omega⟩),
     (⟨x + j * a, by omega⟩, ⟨y + l * a, by omega⟩),
     (⟨x - l * b, by omega⟩, ⟨y + j * b, by omega⟩),
     (⟨x + j * a - l * b, by omega⟩, ⟨y + l * a + j * b, by omega⟩))
  refine Finset.mem_image.mpr ⟨q, ?_, rfl⟩
  simp only [rectFinset, Finset.mem_filter, Finset.mem_univ, true_and, isRectQuad, q]
  refine ⟨by omega, by omega, ?_⟩
  zify [hlb_le_x, (by omega : l * b ≤ x + j * a)]
  ring

private lemma rawRect_injOn (m : ℕ) :
    Set.InjOn (fun z : Σ _k : ℕ, ℕ × ℕ × ℕ × ℕ × (ℕ × ℕ) => rawRect z.2)
      ↑((Finset.range (m + 1)).sigma (scaleParams m)) := by
  rintro ⟨k₁, x₁, y₁, a₁, b₁, j₁, l₁⟩ hz₁ ⟨k₂, x₂, y₂, a₂, b₂, j₂, l₂⟩ hz₂ heq
  simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range, scaleParams, Finset.mem_product,
    Finset.mem_Ico, coprimePairs, Finset.mem_filter, Finset.mem_Icc] at hz₁ hz₂
  rcases hz₁ with ⟨_, _, _, ⟨ha1_lo, ha1_hi⟩, _, ⟨⟨hj1_pos, _⟩, _⟩, hcop1⟩
  rcases hz₂ with ⟨_, _, _, ⟨ha2_lo, ha2_hi⟩, _, ⟨⟨_, _⟩, _⟩, hcop2⟩
  simp only [rawRect, Prod.mk.injEq] at heq
  rcases heq with ⟨⟨hx, hy⟩, ⟨hja, hla⟩, ⟨_, hjb⟩, _⟩
  subst hx; subst hy
  have hja' : j₁ * a₁ = j₂ * a₂ := by omega
  have hla' : l₁ * a₁ = l₂ * a₂ := by omega
  have hjb' : j₁ * b₁ = j₂ * b₂ := by omega
  have ha_eq : a₁ = a₂ := by
    have h1 : Nat.gcd (j₁ * a₁) (l₁ * a₁) = a₁ := by
      rw [Nat.gcd_mul_right, hcop1.gcd_eq_one, one_mul]
    have h2 : Nat.gcd (j₂ * a₂) (l₂ * a₂) = a₂ := by
      rw [Nat.gcd_mul_right, hcop2.gcd_eq_one, one_mul]
    rw [← h1, hja', hla', h2]
  subst ha_eq
  have ha_pos : 0 < a₁ := lt_of_lt_of_le (by positivity) ha1_lo
  have hj_eq : j₁ = j₂ := Nat.eq_of_mul_eq_mul_right ha_pos hja'
  have hl_eq : l₁ = l₂ := Nat.eq_of_mul_eq_mul_right ha_pos hla'
  subst hj_eq; subst hl_eq
  have hb_eq : b₁ = b₂ := Nat.eq_of_mul_eq_mul_left (by omega : 0 < j₁) hjb'
  subst hb_eq
  have hk_eq : k₁ = k₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpow : 2 * 2 ^ k₁ ≤ 2 ^ k₂ := by
        have : k₁ + 1 ≤ k₂ := hlt
        calc 2 * 2 ^ k₁ = 2 ^ (k₁ + 1) := by rw [pow_succ']
          _ ≤ 2 ^ k₂ := Nat.pow_le_pow_right (by norm_num) this
      omega
    · have hpow : 2 * 2 ^ k₂ ≤ 2 ^ k₁ := by
        have : k₂ + 1 ≤ k₁ := hgt
        calc 2 * 2 ^ k₂ = 2 ^ (k₂ + 1) := by rw [pow_succ']
          _ ≤ 2 ^ k₁ := Nat.pow_le_pow_right (by norm_num) this
      omega
  subst hk_eq
  rfl

private lemma rectCount_ge_dyadic {M m : ℕ} (hMB : 5 * 2 ^ m ≤ M) :
    ((m + 1 : ℕ) : ℝ) * ((2 ^ m : ℕ) : ℝ) ^ 4 / 3 ≤ (rectCount M : ℝ) := by
  set S := (Finset.range (m + 1)).sigma (scaleParams m)
  have hle_nat : S.card ≤ rectCount M := by
    have hcard_img : ((rectFinset M).image finQuadToNat).card = rectCount M := by
      rw [Finset.card_image_of_injective _ (finQuadToNat_injective M)]
      rfl
    rw [← hcard_img]
    exact Finset.card_le_card_of_injOn (fun z => rawRect z.2)
      (fun z hz => rawRect_mem_image hMB hz) (rawRect_injOn m)
  have hS_card : S.card = ∑ k ∈ Finset.range (m + 1),
      2 ^ m * 2 ^ m * 2 ^ k * 2 ^ k * (coprimePairs (2 ^ (m - k))).card := by
    rw [Finset.card_sigma]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [scaleParams, Finset.card_product, Nat.card_Ico]
    have h1 : 3 * 2 ^ m - 2 * 2 ^ m = 2 ^ m := by omega
    have h2 : 2 * 2 ^ k - 2 ^ k = 2 ^ k := by omega
    rw [h1, Nat.sub_zero, h2]
    ring
  have hle_real : (S.card : ℝ) ≤ (rectCount M : ℝ) := by exact_mod_cast hle_nat
  have hsum_ge : ((m + 1 : ℕ) : ℝ) * ((2 ^ m : ℕ) : ℝ) ^ 4 / 3 ≤ (S.card : ℝ) := by
    rw [hS_card, Nat.cast_sum]
    have hterm : ∀ k ∈ Finset.range (m + 1),
        ((2 ^ m : ℕ) : ℝ) ^ 4 / 3 ≤
          ((2 ^ m * 2 ^ m * 2 ^ k * 2 ^ k * (coprimePairs (2 ^ (m - k))).card : ℕ) : ℝ) := by
      intro k hk
      have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hcop := coprimePairs_card_ge (2 ^ (m - k))
      have hmul_r : ((2 ^ (m - k) : ℕ) : ℝ) * ((2 ^ k : ℕ) : ℝ) = ((2 ^ m : ℕ) : ℝ) := by
        exact_mod_cast scale_dyadic_mul hk_le
      have hcast :
          ((2 ^ m * 2 ^ m * 2 ^ k * 2 ^ k * (coprimePairs (2 ^ (m - k))).card : ℕ) : ℝ) =
          ((2 ^ m : ℕ) : ℝ) ^ 2 * ((2 ^ k : ℕ) : ℝ) ^ 2 *
            ((coprimePairs (2 ^ (m - k))).card : ℝ) := by
        push_cast; ring
      rw [hcast]
      have hprod : ((2 ^ m : ℕ) : ℝ) ^ 2 * ((2 ^ k : ℕ) : ℝ) ^ 2 *
            (((2 ^ (m - k) : ℕ) : ℝ) ^ 2 / 3) = ((2 ^ m : ℕ) : ℝ) ^ 4 / 3 := by
        calc ((2 ^ m : ℕ) : ℝ) ^ 2 * ((2 ^ k : ℕ) : ℝ) ^ 2 *
              (((2 ^ (m - k) : ℕ) : ℝ) ^ 2 / 3)
            = ((2 ^ m : ℕ) : ℝ) ^ 2 *
                (((2 ^ (m - k) : ℕ) : ℝ) * ((2 ^ k : ℕ) : ℝ)) ^ 2 / 3 := by ring
          _ = ((2 ^ m : ℕ) : ℝ) ^ 2 * ((2 ^ m : ℕ) : ℝ) ^ 2 / 3 := by rw [hmul_r]
          _ = ((2 ^ m : ℕ) : ℝ) ^ 4 / 3 := by ring
      rw [← hprod]
      exact mul_le_mul_of_nonneg_left hcop (by positivity)
    calc ((m + 1 : ℕ) : ℝ) * ((2 ^ m : ℕ) : ℝ) ^ 4 / 3
        = ∑ _k ∈ Finset.range (m + 1), ((2 ^ m : ℕ) : ℝ) ^ 4 / 3 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      _ ≤ ∑ k ∈ Finset.range (m + 1),
            ((2 ^ m * 2 ^ m * 2 ^ k * 2 ^ k * (coprimePairs (2 ^ (m - k))).card : ℕ) : ℝ) :=
          Finset.sum_le_sum hterm
  linarith

/-- Lai–Xu sharp coprime rotated-rectangle counting lower bound:
for every `M ≥ 1`, `rectCount M ≥ M⁴ (1 + log M) / 300000`. -/
theorem grid_rectangle_count_lower_bound {M : ℕ} (hM : 1 ≤ M) :
    (rectCount M : ℝ) ≥ (M : ℝ) ^ 4 * (1 + Real.log M) / 300000 := by
  by_cases hlt : M < 5
  · have hdiag : ((M : ℝ) ^ 4) ≤ (rectCount M : ℝ) := by
      exact_mod_cast rectCount_ge_pow_four M
    have hM_le4 : (M : ℝ) ≤ 4 := by exact_mod_cast (by omega : M ≤ 4)
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    have hlogM : Real.log (M : ℝ) ≤ 2 :=
      le_trans (Real.log_le_log hM_pos hM_le4) (le_of_lt log_four_lt_two)
    have hM4_nn : 0 ≤ (M : ℝ) ^ 4 := by positivity
    nlinarith
  · have hM5 : 5 ≤ M := by omega
    set m : ℕ := Nat.log 2 (M / 5)
    have hq_pos : 0 < M / 5 := by omega
    have hpow_le : 2 ^ m ≤ M / 5 := Nat.pow_log_le_self 2 (by omega)
    have hlt_pow : M / 5 < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num) (M / 5)
    have hMB : 5 * 2 ^ m ≤ M := by omega
    have hM_lt : M < 10 * 2 ^ m := by
      have : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ']
      omega
    have hdyadic := rectCount_ge_dyadic hMB
    have hB_ge : (M : ℝ) / 10 ≤ ((2 ^ m : ℕ) : ℝ) := by
      have h' : (M : ℝ) ≤ 10 * ((2 ^ m : ℕ) : ℝ) := by exact_mod_cast le_of_lt hM_lt
      linarith
    have hM_nn : 0 ≤ (M : ℝ) := Nat.cast_nonneg M
    have hB4 : (M : ℝ) ^ 4 / 10000 ≤ ((2 ^ m : ℕ) : ℝ) ^ 4 := by
      have h2 : ((M : ℝ) / 10) ^ 2 ≤ ((2 ^ m : ℕ) : ℝ) ^ 2 := by nlinarith
      have h4 : (((M : ℝ) / 10) ^ 2) ^ 2 ≤ (((2 ^ m : ℕ) : ℝ) ^ 2) ^ 2 := by nlinarith
      linarith
    have hlog_bound : 1 + Real.log (M : ℝ) ≤ 4 * ((m + 1 : ℕ) : ℝ) := by
      have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
      have hM_le_r : (M : ℝ) ≤ 10 * ((2 ^ m : ℕ) : ℝ) := by exact_mod_cast le_of_lt hM_lt
      have h2m_pos : (0 : ℝ) < ((2 ^ m : ℕ) : ℝ) := by positivity
      have hlog_le : Real.log (M : ℝ) ≤ Real.log (10 * ((2 ^ m : ℕ) : ℝ)) :=
        Real.log_le_log hM_pos hM_le_r
      rw [Real.log_mul (by norm_num) (ne_of_gt h2m_pos)] at hlog_le
      have hlog10 : Real.log 10 < 3 :=
        lt_of_le_of_lt (Real.log_le_log (by norm_num) (by norm_num : (10 : ℝ) ≤ 14))
          log_fourteen_lt_three
      have hlog2m : Real.log ((2 ^ m : ℕ) : ℝ) = (m : ℝ) * Real.log 2 := by
        rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
      have hlog2 : Real.log 2 < 1 := log_two_lt_one
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have hmul_le : (m : ℝ) * Real.log 2 ≤ (m : ℝ) := by nlinarith
      push_cast
      linarith
    have hstep1 : ((m + 1 : ℕ) : ℝ) * ((M : ℝ) ^ 4 / 10000) / 3 ≤ (rectCount M : ℝ) := by
      have hm1_nn : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      have hmul : ((m + 1 : ℕ) : ℝ) * ((M : ℝ) ^ 4 / 10000) ≤
          ((m + 1 : ℕ) : ℝ) * ((2 ^ m : ℕ) : ℝ) ^ 4 :=
        mul_le_mul_of_nonneg_left hB4 hm1_nn
      linarith
    have hM4_nn : 0 ≤ (M : ℝ) ^ 4 := by positivity
    nlinarith

/-! ## Part C: Geometric Rigidity & Obstruction Identities (Theorem 1.3) -/

/-- Exact pointwise algebraic cancellation underlying the anisotropy obstruction. -/
theorem anisotropy_pointwise_identity
    {a b C S W : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hW_eq : W = a * C + b * S) (hW : 0 < W) :
    a * (1 / (2 * a * W) - C / W ^ 2) + b * (1 / (2 * b * W) - S / W ^ 2) = 0 := by
  have ha' : a ≠ 0 := ne_of_gt ha
  have hb' : b ≠ 0 := ne_of_gt hb
  have hW' : W ≠ 0 := ne_of_gt hW
  field_simp
  rw [hW_eq]
  ring

/-- Strict negativity of the anisotropic functional `Ix + (1/α) Iy` whenever `1 < a/b < α`. -/
theorem anisotropy_strict_negativity
    {a b α Ix Iy : ℝ}
    (_ha : 0 < a) (hb : 0 < b) (hα : 1 < α)
    (h1 : 1 < a / b) (h2 : a / b < α)
    (hbal : a * Ix + b * Iy = 0)
    (hsum : 0 < Ix + Iy) :
    Ix < 0 ∧ 0 < Iy ∧ Ix + (1 / α) * Iy = Ix * (1 - (a / b) / α) ∧
      Ix + (1 / α) * Iy < 0 := by
  have hb' : b ≠ 0 := ne_of_gt hb
  have hα_pos : 0 < α := by linarith
  have hIy_eq : Iy = -(a / b) * Ix := by
    field_simp
    linarith
  have hIx_neg : Ix < 0 := by
    have hsum' : Ix * (1 - a / b) = Ix + Iy := by
      rw [hIy_eq]; ring
    nlinarith
  have hIy_pos : 0 < Iy := by
    rw [hIy_eq]
    nlinarith
  have hform : Ix + (1 / α) * Iy = Ix * (1 - (a / b) / α) := by
    rw [hIy_eq]
    field_simp
    ring
  have hfac_pos : 0 < 1 - (a / b) / α := by
    rw [sub_pos, div_lt_one hα_pos]
    exact h2
  refine ⟨hIx_neg, hIy_pos, hform, ?_⟩
  rw [hform]
  nlinarith

/-- Perturbation bound on `S²`: four unit vectors within `ρ` of `e₃` satisfy
`|(x₁ · x₃ + x₂ · x₄) - 2| ≤ 4 ρ²`. -/
lemma antipodal_cap_dot_perturbation
    {ρ : ℝ} {x₁ x₂ x₃ x₄ : Fin 3 → ℝ}
    (hx₁ : inormSq3 x₁ = 1) (hx₂ : inormSq3 x₂ = 1)
    (hx₃ : inormSq3 x₃ = 1) (hx₄ : inormSq3 x₄ = 1)
    (hd₁ : inorm3 (x₁ - ![0, 0, 1]) ≤ ρ)
    (hd₂ : inorm3 (x₂ - ![0, 0, 1]) ≤ ρ)
    (hd₃ : inorm3 (x₃ - ![0, 0, 1]) ≤ ρ)
    (hd₄ : inorm3 (x₄ - ![0, 0, 1]) ≤ ρ) :
    |(idot3 x₁ x₃ + idot3 x₂ x₄) - 2| ≤ 4 * ρ ^ 2 := by
  have hpair : ∀ u v : Fin 3 → ℝ,
      inormSq3 u = 1 → inormSq3 v = 1 →
      inorm3 (u - ![0, 0, 1]) ≤ ρ → inorm3 (v - ![0, 0, 1]) ≤ ρ →
      0 ≤ 1 - idot3 u v ∧ 1 - idot3 u v ≤ 2 * ρ ^ 2 := by
    intro u v hu hv hdu hdv
    have htri : inorm3 (u - v) ≤ 2 * ρ := by
      have h1 := inorm3_sub_le_add u ![0, 0, 1] v
      rw [inorm3_sub_comm ![0, 0, 1] v] at h1
      linarith
    have hsq_le : inormSq3 (u - v) ≤ (2 * ρ) ^ 2 := by
      rw [← inorm3_sq (u - v)]
      nlinarith [inorm3_nonneg (u - v)]
    have hsub : inormSq3 (u - v) = 2 * (1 - idot3 u v) := by
      rw [inormSq3_sub, hu, hv]; ring
    have hnn := inormSq3_nonneg (u - v)
    constructor <;> linarith
  obtain ⟨h13_nn, h13_le⟩ := hpair x₁ x₃ hx₁ hx₃ hd₁ hd₃
  obtain ⟨h24_nn, h24_le⟩ := hpair x₂ x₄ hx₂ hx₄ hd₂ hd₄
  rw [abs_le]
  constructor <;> linarith

/-- Exact 6-block algebraic identity and perturbation bound for antipodal caps `B_+` and
`B_- = -B_+` with equal weights `p_± = 1/2`. -/
theorem antipodal_six_block_identity
    (c_plus : Fin 3 → ℝ) (E_B ρ L₃ : ℝ)
    {x₁ x₂ x₃ x₄ : Fin 3 → ℝ}
    (hx₁ : inormSq3 x₁ = 1) (hx₂ : inormSq3 x₂ = 1)
    (hx₃ : inormSq3 x₃ = 1) (hx₄ : inormSq3 x₄ = 1)
    (hd₁ : inorm3 (x₁ - ![0, 0, 1]) ≤ ρ)
    (hd₂ : inorm3 (x₂ - ![0, 0, 1]) ≤ ρ)
    (hd₃ : inorm3 (x₃ - ![0, 0, 1]) ≤ ρ)
    (hd₄ : inorm3 (x₄ - ![0, 0, 1]) ≤ ρ)
    (hE_nn : 0 ≤ E_B) (hρ_le : ρ ≤ 1 / 4)
    (hL₃ : L₃ ≤ -E_B + 4 * ρ ^ 2 * E_B) :
    ((1 / 2 : ℝ) • c_plus + (1 / 2 : ℝ) • (-c_plus) = 0) ∧
    ((1 / 2 : ℝ) * (1 - 0) ^ 2 + (1 / 2 : ℝ) * ((-1) - 0) ^ 2 = 1) ∧
    ((1 / 2 : ℝ) * E_B + (1 / 2 : ℝ) * E_B + 4 * (-(1 / 2 : ℝ)) * E_B = -E_B) ∧
    |(idot3 x₁ x₃ + idot3 x₂ x₄) - 2| ≤ 4 * ρ ^ 2 ∧
    L₃ ≤ -(3 / 4) * E_B := by
  have hρ_nn : 0 ≤ ρ := le_trans (inorm3_nonneg _) hd₁
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext i; simp
  · norm_num
  · ring
  · exact antipodal_cap_dot_perturbation hx₁ hx₂ hx₃ hx₄ hd₁ hd₂ hd₃ hd₄
  · have hρsq : ρ ^ 2 ≤ 1 / 16 := by nlinarith
    nlinarith

/-- Geometric rigidity and pointwise negativity on a latitudinal circle `S_θ` (Theorem 1.3(c)(i)):
ANY nondegenerate additive quadruple `x₁ + x₃ = x₂ + x₄` (`x₁ ≠ x₂`, `x₁ ≠ x₄`) lying on `S_θ`
must be diametral (`x₁ + x₃ = x₂ + x₄ = 2 (0, 0, cos θ)`) and satisfies
`(x₁ - c) · (x₃ - c) + (x₂ - c) · (x₄ - c) = -2 sin² θ`. -/
theorem single_ring_nondeg_rect_pointwise_negativity
    (θ : ℝ) {x₁ x₂ x₃ x₄ : Fin 3 → ℝ}
    (hx₁z : x₁ 2 = Real.cos θ) (hx₂z : x₂ 2 = Real.cos θ)
    (hx₃z : x₃ 2 = Real.cos θ) (hx₄z : x₄ 2 = Real.cos θ)
    (hx₁r : x₁ 0 ^ 2 + x₁ 1 ^ 2 = Real.sin θ ^ 2)
    (hx₂r : x₂ 0 ^ 2 + x₂ 1 ^ 2 = Real.sin θ ^ 2)
    (hx₃r : x₃ 0 ^ 2 + x₃ 1 ^ 2 = Real.sin θ ^ 2)
    (hx₄r : x₄ 0 ^ 2 + x₄ 1 ^ 2 = Real.sin θ ^ 2)
    (hadd : x₁ + x₃ = x₂ + x₄)
    (hne12 : x₁ ≠ x₂) (hne14 : x₁ ≠ x₄) :
    (x₁ + x₃ = (2 : ℝ) • ![0, 0, Real.cos θ] ∧
     x₂ + x₄ = (2 : ℝ) • ![0, 0, Real.cos θ]) ∧
    idot3 (x₁ - ![0, 0, Real.cos θ]) (x₃ - ![0, 0, Real.cos θ]) +
      idot3 (x₂ - ![0, 0, Real.cos θ]) (x₄ - ![0, 0, Real.cos θ]) =
        -2 * Real.sin θ ^ 2 := by
  have hadd0 : x₁ 0 + x₃ 0 = x₂ 0 + x₄ 0 := congr_fun hadd 0
  have hadd1 : x₁ 1 + x₃ 1 = x₂ 1 + x₄ 1 := congr_fun hadd 1
  set m₀ : ℝ := (x₁ 0 + x₃ 0) / 2
  set m₁ : ℝ := (x₁ 1 + x₃ 1) / 2
  set p₀ : ℝ := (x₁ 0 - x₃ 0) / 2
  set p₁ : ℝ := (x₁ 1 - x₃ 1) / 2
  set q₀ : ℝ := (x₂ 0 - x₄ 0) / 2
  set q₁ : ℝ := (x₂ 1 - x₄ 1) / 2
  have hm0_q : m₀ = (x₂ 0 + x₄ 0) / 2 := by simp only [m₀, hadd0]
  have hm1_q : m₁ = (x₂ 1 + x₄ 1) / 2 := by simp only [m₁, hadd1]
  have horth_p : m₀ * p₀ + m₁ * p₁ = 0 := by
    have hdiff : (x₁ 0 ^ 2 + x₁ 1 ^ 2) - (x₃ 0 ^ 2 + x₃ 1 ^ 2) = 0 := by linarith
    have hid : (x₁ 0 ^ 2 + x₁ 1 ^ 2) - (x₃ 0 ^ 2 + x₃ 1 ^ 2) = 4 * (m₀ * p₀ + m₁ * p₁) := by
      simp only [m₀, m₁, p₀, p₁]; ring
    linarith
  have horth_q : m₀ * q₀ + m₁ * q₁ = 0 := by
    have hdiff : (x₂ 0 ^ 2 + x₂ 1 ^ 2) - (x₄ 0 ^ 2 + x₄ 1 ^ 2) = 0 := by linarith
    have hid : (x₂ 0 ^ 2 + x₂ 1 ^ 2) - (x₄ 0 ^ 2 + x₄ 1 ^ 2) = 4 * (m₀ * q₀ + m₁ * q₁) := by
      rw [hm0_q, hm1_q]; simp only [q₀, q₁]; ring
    linarith
  have hnorm_pq : p₀ ^ 2 + p₁ ^ 2 = q₀ ^ 2 + q₁ ^ 2 := by
    have hsum_p : (x₁ 0 ^ 2 + x₁ 1 ^ 2) + (x₃ 0 ^ 2 + x₃ 1 ^ 2) =
        2 * (m₀ ^ 2 + m₁ ^ 2) + 2 * (p₀ ^ 2 + p₁ ^ 2) := by
      simp only [m₀, m₁, p₀, p₁]; ring
    have hsum_q : (x₂ 0 ^ 2 + x₂ 1 ^ 2) + (x₄ 0 ^ 2 + x₄ 1 ^ 2) =
        2 * (m₀ ^ 2 + m₁ ^ 2) + 2 * (q₀ ^ 2 + q₁ ^ 2) := by
      rw [hm0_q, hm1_q]; simp only [q₀, q₁]; ring
    linarith
  have hm_zero : m₀ = 0 ∧ m₁ = 0 := by
    by_contra hm_ne
    have hdet : p₀ * q₁ - p₁ * q₀ = 0 := by
      have hm0 : (p₀ * q₁ - p₁ * q₀) * m₀ = 0 := by
        calc (p₀ * q₁ - p₁ * q₀) * m₀
            = q₁ * (m₀ * p₀ + m₁ * p₁) - p₁ * (m₀ * q₀ + m₁ * q₁) := by ring
          _ = 0 := by rw [horth_p, horth_q]; ring
      have hm1 : (p₀ * q₁ - p₁ * q₀) * m₁ = 0 := by
        calc (p₀ * q₁ - p₁ * q₀) * m₁
            = p₀ * (m₀ * q₀ + m₁ * q₁) - q₀ * (m₀ * p₀ + m₁ * p₁) := by ring
          _ = 0 := by rw [horth_p, horth_q]; ring
      by_cases h0 : m₀ = 0
      · have h1 : m₁ ≠ 0 := fun h => hm_ne ⟨h0, h⟩
        exact (mul_eq_zero.mp hm1).resolve_right h1
      · exact (mul_eq_zero.mp hm0).resolve_right h0
    have hprod_zero :
        ((p₀ - q₀) ^ 2 + (p₁ - q₁) ^ 2) * ((p₀ + q₀) ^ 2 + (p₁ + q₁) ^ 2) = 0 := by
      have hid :
          ((p₀ - q₀) ^ 2 + (p₁ - q₁) ^ 2) * ((p₀ + q₀) ^ 2 + (p₁ + q₁) ^ 2) =
          (p₀ ^ 2 + p₁ ^ 2 - (q₀ ^ 2 + q₁ ^ 2)) ^ 2 + 4 * (p₀ * q₁ - p₁ * q₀) ^ 2 := by ring
      rw [hid, hnorm_pq, hdet]; ring
    rcases mul_eq_zero.mp hprod_zero with hminus | hplus
    · have hpq0 : p₀ = q₀ :=
        sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith [sq_nonneg (p₀ - q₀), sq_nonneg (p₁ - q₁)]))
      have hpq1 : p₁ = q₁ :=
        sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith [sq_nonneg (p₀ - q₀), sq_nonneg (p₁ - q₁)]))
      apply hne12
      ext i; fin_cases i
      · simp only [Fin.zero_eta]; simp only [p₀, q₀] at hpq0; linarith [hadd0, hpq0]
      · simp only [Fin.mk_one]; simp only [p₁, q₁] at hpq1; linarith [hadd1, hpq1]
      · simp only [Fin.reduceFinMk]; linarith [hx₁z, hx₂z]
    · have hpq0 : p₀ = -q₀ :=
        eq_neg_of_add_eq_zero_left
          (sq_eq_zero_iff.mp (by linarith [sq_nonneg (p₀ + q₀), sq_nonneg (p₁ + q₁)]))
      have hpq1 : p₁ = -q₁ :=
        eq_neg_of_add_eq_zero_left
          (sq_eq_zero_iff.mp (by linarith [sq_nonneg (p₀ + q₀), sq_nonneg (p₁ + q₁)]))
      apply hne14
      ext i; fin_cases i
      · simp only [Fin.zero_eta]; simp only [p₀, q₀] at hpq0; linarith [hadd0, hpq0]
      · simp only [Fin.mk_one]; simp only [p₁, q₁] at hpq1; linarith [hadd1, hpq1]
      · simp only [Fin.reduceFinMk]; linarith [hx₁z, hx₄z]
  have h13 : x₁ + x₃ = (2 : ℝ) • ![0, 0, Real.cos θ] := by
    ext i; fin_cases i
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Matrix.cons_val_zero]
      simp only [m₀] at hm_zero; linarith
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.mk_one,
        Matrix.cons_val_one, Matrix.cons_val_zero]
      simp only [m₁] at hm_zero; linarith
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.reduceFinMk, Matrix.cons_val]
      linarith
  have h24 : x₂ + x₄ = (2 : ℝ) • ![0, 0, Real.cos θ] := hadd.symm.trans h13
  refine ⟨⟨h13, h24⟩, ?_⟩
  rw [idot3_eq, idot3_eq]
  simp only [Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hx3_0 : x₃ 0 = -x₁ 0 := by simp only [m₀] at hm_zero; linarith
  have hx3_1 : x₃ 1 = -x₁ 1 := by simp only [m₁] at hm_zero; linarith
  have hx4_0 : x₄ 0 = -x₂ 0 := by simp only [m₀] at hm_zero; linarith
  have hx4_1 : x₄ 1 = -x₂ 1 := by simp only [m₁] at hm_zero; linarith
  rw [hx3_0, hx3_1, hx4_0, hx4_1, hx₁z, hx₂z, hx₃z, hx₄z]
  linarith

end SphereDecoupling
