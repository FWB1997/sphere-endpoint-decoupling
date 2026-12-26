module

public import SphereDecoupling.EntropyComparison
public import SphereDecoupling.SphericalGeometry3D
public import SphereDecoupling.SlabCounting3D
public import Mathlib.Analysis.Analytic.Binomial
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable

@[expose] public section

namespace SphereDecoupling

noncomputable section

/-! ## Part 1: Convergent Binomial Power-Series Radial Self-Bootstrap on `(X, μ)` -/

/-! ### 1A. Central Binomial Series -/

lemma nat_choose_two_mul_succ (m : ℕ) :
    ((m + 1 : ℕ) : ℝ) * (Nat.choose (2 * (m + 1)) (m + 1) : ℝ) =
      ((2 * m + 1 : ℕ) : ℝ) * 2 * (Nat.choose (2 * m) m : ℝ) := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (show m + 1 ≤ 2 * (m + 1) by omega)
  have h2 := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
  have hsub1 : 2 * (m + 1) - (m + 1) = m + 1 := by omega
  have hsub2 : 2 * m - m = m := by omega
  rw [hsub1] at h1
  rw [hsub2] at h2
  have hfac : (2 * (m + 1)).factorial = (2 * m + 2) * (2 * m + 1) * (2 * m).factorial := by
    have heq : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [heq, Nat.factorial_succ, Nat.factorial_succ]
    ring
  have h1' : (Nat.choose (2 * (m + 1)) (m + 1) : ℝ) *
      (((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ)) * (((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ)) =
      (((2 * m + 2 : ℕ) : ℝ) * ((2 * m + 1 : ℕ) : ℝ)) *
        ((Nat.choose (2 * m) m : ℝ) * (m.factorial : ℝ) * (m.factorial : ℝ)) := by
    have hnat : Nat.choose (2 * (m + 1)) (m + 1) * ((m + 1) * m.factorial) *
        ((m + 1) * m.factorial) =
        ((2 * m + 2) * (2 * m + 1)) * (Nat.choose (2 * m) m * m.factorial * m.factorial) := by
      have hfm : (m + 1).factorial = (m + 1) * m.factorial := Nat.factorial_succ m
      rw [← hfm, h1, hfac, ← h2]
    exact_mod_cast hnat
  have hfm_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  have hcast : ((2 * m + 2 : ℕ) : ℝ) = 2 * ((m + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [hcast] at h1'
  have hfactor :
      ((m.factorial : ℝ) ^ 2 * ((m + 1 : ℕ) : ℝ)) *
        (((m + 1 : ℕ) : ℝ) * (Nat.choose (2 * (m + 1)) (m + 1) : ℝ) -
          ((2 * m + 1 : ℕ) : ℝ) * 2 * (Nat.choose (2 * m) m : ℝ)) = 0 := by
    linarith
  rcases mul_eq_zero.mp hfactor with h0 | h0
  · exfalso
    have hpos : (m.factorial : ℝ) ^ 2 * ((m + 1 : ℕ) : ℝ) ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 hfm_ne) hm1_ne
    exact hpos h0
  · linarith

lemma centralBinom_succ (m : ℕ) :
    (Nat.choose (2 * (m + 1)) (m + 1) : ℝ) / (4 : ℝ) ^ (m + 1) =
      (((1 / 2 : ℝ) + (m : ℝ)) / ((m : ℝ) + 1)) *
        ((Nat.choose (2 * m) m : ℝ) / (4 : ℝ) ^ m) := by
  have hrec := nat_choose_two_mul_succ m
  have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
  have h4 : (4 : ℝ) ^ m ≠ 0 := by positivity
  have hcast1 : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
  have hcast2 : ((2 * m + 1 : ℕ) : ℝ) = 2 * (m : ℝ) + 1 := by push_cast; ring
  rw [hcast1, hcast2] at hrec
  rw [pow_succ]
  field_simp [hm1, h4]
  linarith

lemma norm3_sq (u : Vec3) : norm3 u ^ 2 = normSq3 u :=
  Real.sq_sqrt (normSq3_nonneg u)

lemma norm3_eq_snorm (u : Vec3) : norm3 u = snorm u := rfl

lemma normSq3_eq_cnormSq3 (u : Vec3) : normSq3 u = cnormSq3 u := rfl

lemma normSq3_eq_snormSq (u : Vec3) : normSq3 u = snormSq u := rfl

lemma ring_choose_half_eq_centralBinom (m : ℕ) :
    Ring.choose ((1 / 2 : ℝ) + (m : ℝ) - 1) m = (Nat.choose (2 * m) m : ℝ) / (4 : ℝ) ^ m := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    have hadd := Ring.choose_add_smul_choose (r := (1 / 2 : ℝ) + (m : ℝ) - 1) m 1
    rw [Nat.choose_one_right, Ring.choose_one_right, nsmul_eq_mul] at hadd
    have harg : (1 / 2 : ℝ) + (m : ℝ) - 1 + (1 : ℕ) = (1 / 2 : ℝ) + ((m + 1 : ℕ) : ℝ) - 1 := by
      push_cast; ring
    have harg' : (1 / 2 : ℝ) + (m : ℝ) - 1 + (1 : ℕ) = (1 / 2 : ℝ) + (m : ℝ) := by
      push_cast; ring
    have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    have heq : ((m : ℝ) + 1) * Ring.choose ((1 / 2 : ℝ) + ((m + 1 : ℕ) : ℝ) - 1) (m + 1) =
        ((1 / 2 : ℝ) + (m : ℝ)) * Ring.choose ((1 / 2 : ℝ) + (m : ℝ) - 1) m := by
      rw [← hcast, ← harg, hadd, harg']
    have hpos : (m : ℝ) + 1 ≠ 0 := by positivity
    rw [centralBinom_succ, ← ih]
    apply mul_left_cancel₀ hpos
    rw [heq]
    field_simp [hpos]

theorem centralBinom_nonneg (m : ℕ) :
    0 ≤ (Nat.choose (2 * m) m : ℝ) / (4 : ℝ) ^ m := by
  positivity

theorem centralBinom_le_one (m : ℕ) :
    (Nat.choose (2 * m) m : ℝ) / (4 : ℝ) ^ m ≤ 1 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [centralBinom_succ]
    have hfrac : ((1 / 2 : ℝ) + (m : ℝ)) / ((m : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    have hnn : 0 ≤ (Nat.choose (2 * m) m : ℝ) / (4 : ℝ) ^ m := centralBinom_nonneg m
    have hfac_nn : 0 ≤ ((1 / 2 : ℝ) + (m : ℝ)) / ((m : ℝ) + 1) := by positivity
    calc (((1 / 2 : ℝ) + (m : ℝ)) / ((m : ℝ) + 1)) *
          ((Nat.choose (2 * m) m : ℝ) / (4 : ℝ) ^ m)
        ≤ 1 * 1 := mul_le_mul hfrac ih hnn (by norm_num)
      _ = 1 := one_mul 1

theorem centralBinom_hasSum_rpow {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    HasSum (fun m : ℕ => ((Nat.choose (2 * m) m : ℝ) / (4 : ℝ) ^ m) * u ^ m)
      ((1 - u) ^ (-(1 : ℝ) / 2)) := by
  have hps := Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero (1 / 2 : ℝ)
  have hu_mem : u ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, ← ENNReal.ofReal_one, Real.eNorm_eq_ofReal_abs,
      abs_of_nonneg hu0]
    exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr hu1
  have hsum := hps.hasSum hu_mem
  have hrhs : 1 / (1 - u) ^ (1 / 2 : ℝ) = (1 - u) ^ (-(1 : ℝ) / 2) := by
    have hneg : -(1 : ℝ) / 2 = -(1 / 2 : ℝ) := by ring
    rw [hneg, Real.rpow_neg (by linarith), one_div]
  rw [zero_add, hrhs] at hsum
  refine hsum.congr_fun fun m => ?_
  simp only [FormalMultilinearSeries.ofScalars, smul_apply,
    ContinuousMultilinearMap.mkPiAlgebraFin_apply, List.ofFn_const, List.prod_replicate,
    smul_eq_mul]
  rw [ring_choose_half_eq_centralBinom m]

theorem centralBinom_series_eq_rpow {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    (∑' m : ℕ, ((Nat.choose (2 * m) m : ℝ) / (4 : ℝ) ^ m) * u ^ m) =
      (1 - u) ^ (-(1 : ℝ) / 2) :=
  (centralBinom_hasSum_rpow hu0 hu1).tsum_eq

/-! ### 1B. Measure-Space `L²` Cauchy-Schwarz, Minkowski, and Separable Bound -/

lemma integral_mul_le_sqrt_mul_sqrt {X : Type*} [MeasurableSpace X] {μ : MeasureTheory.Measure X}
    {f h : X → ℝ} (_hf_nn : ∀ x, 0 ≤ f x) (_hh_nn : ∀ x, 0 ≤ h x)
    (hf2 : MeasureTheory.Integrable (fun x => (f x) ^ 2) μ)
    (hh2 : MeasureTheory.Integrable (fun x => (h x) ^ 2) μ)
    (hfh : MeasureTheory.Integrable (fun x => f x * h x) μ) :
    ∫ x, f x * h x ∂μ ≤
      Real.sqrt (∫ x, (f x) ^ 2 ∂μ) * Real.sqrt (∫ x, (h x) ^ 2 ∂μ) := by
  set A := ∫ x, (f x) ^ 2 ∂μ
  set B := ∫ x, (h x) ^ 2 ∂μ
  set C := ∫ x, f x * h x ∂μ
  have hA : 0 ≤ A := MeasureTheory.integral_nonneg fun x => sq_nonneg (f x)
  have hB : 0 ≤ B := MeasureTheory.integral_nonneg fun x => sq_nonneg (h x)
  have hyoung : ∀ t : ℝ, 0 < t → 2 * C ≤ t * A + t⁻¹ * B := by
    intro t ht
    have hpt : ∀ x, 2 * (f x * h x) ≤ t * (f x) ^ 2 + t⁻¹ * (h x) ^ 2 := by
      intro x
      have hsq : 0 ≤ (t * f x - h x) ^ 2 := sq_nonneg _
      have hmul : 2 * t * (f x * h x) ≤ t ^ 2 * (f x) ^ 2 + (h x) ^ 2 := by nlinarith
      have hdiv := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr ht.le)
      have h1 : t⁻¹ * (2 * t * (f x * h x)) = 2 * (f x * h x) := by field_simp [ht.ne']
      have h2 : t⁻¹ * (t ^ 2 * (f x) ^ 2 + (h x) ^ 2) = t * (f x) ^ 2 + t⁻¹ * (h x) ^ 2 := by
        field_simp [ht.ne']
      linarith
    have hint1 : MeasureTheory.Integrable (fun x => 2 * (f x * h x)) μ := hfh.const_mul 2
    have hint2 : MeasureTheory.Integrable (fun x => t * (f x) ^ 2 + t⁻¹ * (h x) ^ 2) μ :=
      (hf2.const_mul t).add (hh2.const_mul t⁻¹)
    have hle := MeasureTheory.integral_mono hint1 hint2 hpt
    rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_add (hf2.const_mul t)
      (hh2.const_mul t⁻¹), MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at hle
    exact hle
  rcases eq_or_lt_of_le hA with hA0 | hApos
  · rw [← hA0, Real.sqrt_zero, zero_mul]
    by_contra hgt
    push Not at hgt
    set t := (B + 1) / C
    have ht : 0 < t := div_pos (by linarith) hgt
    have hle := hyoung t ht
    rw [← hA0, mul_zero, zero_add] at hle
    have htinv : t⁻¹ * B = C * (B / (B + 1)) := by
      simp only [t]; field_simp [hgt.ne', (show B + 1 ≠ 0 by linarith)]
    have hfrac : B / (B + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have hlt : C * (B / (B + 1)) < C := by nlinarith
    linarith
  · rcases eq_or_lt_of_le hB with hB0 | hBpos
    · rw [← hB0, Real.sqrt_zero, mul_zero]
      by_contra hgt
      push Not at hgt
      set t := C / (A + 1)
      have ht : 0 < t := div_pos hgt (by linarith)
      have hle := hyoung t ht
      rw [← hB0, mul_zero, add_zero] at hle
      have hmul : t * A = C * (A / (A + 1)) := by
        simp only [t]; field_simp [(show A + 1 ≠ 0 by linarith)]
      have hfrac : A / (A + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      have hlt : C * (A / (A + 1)) < C := by nlinarith
      linarith
    · set t := Real.sqrt B / Real.sqrt A
      have hsqA : 0 < Real.sqrt A := Real.sqrt_pos.mpr hApos
      have hsqB : 0 < Real.sqrt B := Real.sqrt_pos.mpr hBpos
      have ht : 0 < t := div_pos hsqB hsqA
      have hle := hyoung t ht
      have h1 : t * A = Real.sqrt A * Real.sqrt B := by
        have hAsq : A = Real.sqrt A ^ 2 := (Real.sq_sqrt hA).symm
        calc t * A = (Real.sqrt B / Real.sqrt A) * Real.sqrt A ^ 2 := by rw [← hAsq]
          _ = Real.sqrt A * Real.sqrt B := by field_simp [hsqA.ne']
      have h2 : t⁻¹ * B = Real.sqrt A * Real.sqrt B := by
        have hBsq : B = Real.sqrt B ^ 2 := (Real.sq_sqrt hB).symm
        calc t⁻¹ * B = (Real.sqrt A / Real.sqrt B) * Real.sqrt B ^ 2 := by
              simp only [t, inv_div]; rw [← hBsq]
          _ = Real.sqrt A * Real.sqrt B := by field_simp [hsqB.ne']
      linarith

lemma integrable_norm_add_sq {X : Type*} [MeasurableSpace X] {μ : MeasureTheory.Measure X}
    {F H : X → ℂ} (hF : MeasureTheory.AEStronglyMeasurable F μ)
    (hH : MeasureTheory.AEStronglyMeasurable H μ)
    (hF2 : MeasureTheory.Integrable (fun x => ‖F x‖ ^ (2 : ℕ)) μ)
    (hH2 : MeasureTheory.Integrable (fun x => ‖H x‖ ^ (2 : ℕ)) μ) :
    MeasureTheory.Integrable (fun x => ‖F x + H x‖ ^ (2 : ℕ)) μ := by
  have hdom : MeasureTheory.Integrable (fun x => 2 * ‖F x‖ ^ (2 : ℕ) + 2 * ‖H x‖ ^ (2 : ℕ)) μ :=
    (hF2.const_mul 2).add (hH2.const_mul 2)
  refine hdom.mono' ((hF.add hH).norm.pow 2) (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have htri : ‖F x + H x‖ ≤ ‖F x‖ + ‖H x‖ := norm_add_le _ _
  have hsq : ‖F x + H x‖ ^ 2 ≤ (‖F x‖ + ‖H x‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  nlinarith [sq_nonneg (‖F x‖ - ‖H x‖)]

lemma sqrt_integral_norm_add_sq_le {X : Type*} [MeasurableSpace X] {μ : MeasureTheory.Measure X}
    {F H : X → ℂ} (hF : MeasureTheory.AEStronglyMeasurable F μ)
    (hH : MeasureTheory.AEStronglyMeasurable H μ)
    (hF2 : MeasureTheory.Integrable (fun x => ‖F x‖ ^ (2 : ℕ)) μ)
    (hH2 : MeasureTheory.Integrable (fun x => ‖H x‖ ^ (2 : ℕ)) μ) :
    Real.sqrt (∫ x, ‖F x + H x‖ ^ (2 : ℕ) ∂μ) ≤
      Real.sqrt (∫ x, ‖F x‖ ^ (2 : ℕ) ∂μ) + Real.sqrt (∫ x, ‖H x‖ ^ (2 : ℕ) ∂μ) := by
  have hFH_int : MeasureTheory.Integrable (fun x => ‖F x‖ * ‖H x‖) μ := by
    have hdom : MeasureTheory.Integrable
        (fun x => (1 / 2 : ℝ) * (‖F x‖ ^ (2 : ℕ) + ‖H x‖ ^ (2 : ℕ))) μ :=
      (hF2.add hH2).const_mul (1 / 2 : ℝ)
    refine hdom.mono' (hF.norm.mul hH.norm) (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    nlinarith [sq_nonneg (‖F x‖ - ‖H x‖)]
  have hcs := integral_mul_le_sqrt_mul_sqrt
    (fun x => norm_nonneg (F x)) (fun x => norm_nonneg (H x)) hF2 hH2 hFH_int
  have hpt : ∀ x, ‖F x + H x‖ ^ (2 : ℕ) ≤
      ‖F x‖ ^ (2 : ℕ) + 2 * (‖F x‖ * ‖H x‖) + ‖H x‖ ^ (2 : ℕ) := by
    intro x
    have htri : ‖F x + H x‖ ≤ ‖F x‖ + ‖H x‖ := norm_add_le _ _
    have hsq : ‖F x + H x‖ ^ 2 ≤ (‖F x‖ + ‖H x‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    linarith
  have hint_sum : MeasureTheory.Integrable (fun x => ‖F x + H x‖ ^ (2 : ℕ)) μ :=
    integrable_norm_add_sq hF hH hF2 hH2
  have hint_12 : MeasureTheory.Integrable
      (fun x => ‖F x‖ ^ (2 : ℕ) + 2 * (‖F x‖ * ‖H x‖)) μ :=
    hF2.add (hFH_int.const_mul 2)
  have hint_rhs : MeasureTheory.Integrable
      (fun x => ‖F x‖ ^ (2 : ℕ) + 2 * (‖F x‖ * ‖H x‖) + ‖H x‖ ^ (2 : ℕ)) μ :=
    hint_12.add hH2
  have hmono := MeasureTheory.integral_mono hint_sum hint_rhs hpt
  have hrhs_eq :
      ∫ x, (‖F x‖ ^ (2 : ℕ) + 2 * (‖F x‖ * ‖H x‖) + ‖H x‖ ^ (2 : ℕ)) ∂μ =
        (∫ x, ‖F x‖ ^ (2 : ℕ) ∂μ) + 2 * (∫ x, ‖F x‖ * ‖H x‖ ∂μ) + (∫ x, ‖H x‖ ^ (2 : ℕ) ∂μ) := by
    rw [MeasureTheory.integral_add hint_12 hH2,
      MeasureTheory.integral_add hF2 (hFH_int.const_mul 2),
      MeasureTheory.integral_const_mul]
  rw [hrhs_eq] at hmono
  have hI1 : 0 ≤ ∫ x, ‖F x‖ ^ (2 : ℕ) ∂μ := MeasureTheory.integral_nonneg fun x => sq_nonneg _
  have hI2 : 0 ≤ ∫ x, ‖H x‖ ^ (2 : ℕ) ∂μ := MeasureTheory.integral_nonneg fun x => sq_nonneg _
  have hsq_le : ∫ x, ‖F x + H x‖ ^ (2 : ℕ) ∂μ ≤
      (Real.sqrt (∫ x, ‖F x‖ ^ (2 : ℕ) ∂μ) + Real.sqrt (∫ x, ‖H x‖ ^ (2 : ℕ) ∂μ)) ^ 2 := by
    have hexp :
        (Real.sqrt (∫ x, ‖F x‖ ^ (2 : ℕ) ∂μ) + Real.sqrt (∫ x, ‖H x‖ ^ (2 : ℕ) ∂μ)) ^ 2 =
          (∫ x, ‖F x‖ ^ (2 : ℕ) ∂μ) +
            2 * (Real.sqrt (∫ x, ‖F x‖ ^ (2 : ℕ) ∂μ) * Real.sqrt (∫ x, ‖H x‖ ^ (2 : ℕ) ∂μ)) +
            (∫ x, ‖H x‖ ^ (2 : ℕ) ∂μ) := by
      ring_nf
      rw [Real.sq_sqrt hI1, Real.sq_sqrt hI2]
    linarith
  calc Real.sqrt (∫ x, ‖F x + H x‖ ^ (2 : ℕ) ∂μ)
      ≤ Real.sqrt ((Real.sqrt (∫ x, ‖F x‖ ^ (2 : ℕ) ∂μ) +
          Real.sqrt (∫ x, ‖H x‖ ^ (2 : ℕ) ∂μ)) ^ 2) := Real.sqrt_le_sqrt hsq_le
    _ = Real.sqrt (∫ x, ‖F x‖ ^ (2 : ℕ) ∂μ) + Real.sqrt (∫ x, ‖H x‖ ^ (2 : ℕ) ∂μ) :=
        Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

lemma sqrt_integral_norm_finset_sum_sq_le {α X : Type*} [MeasurableSpace X]
    {μ : MeasureTheory.Measure X} (S : Finset α) (F : α → X → ℂ)
    (hmeas : ∀ a ∈ S, MeasureTheory.AEStronglyMeasurable (F a) μ)
    (hint : ∀ a ∈ S, MeasureTheory.Integrable (fun x => ‖F a x‖ ^ (2 : ℕ)) μ) :
    MeasureTheory.Integrable (fun x => ‖∑ a ∈ S, F a x‖ ^ (2 : ℕ)) μ ∧
    Real.sqrt (∫ x, ‖∑ a ∈ S, F a x‖ ^ (2 : ℕ) ∂μ) ≤
      ∑ a ∈ S, Real.sqrt (∫ x, ‖F a x‖ ^ (2 : ℕ) ∂μ) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp
  | @insert a s ha ih =>
    have ha_m := hmeas a (Finset.mem_insert_self a s)
    have ha_i := hint a (Finset.mem_insert_self a s)
    have hs_m : ∀ b ∈ s, MeasureTheory.AEStronglyMeasurable (F b) μ :=
      fun b hb => hmeas b (Finset.mem_insert_of_mem hb)
    have hs_i : ∀ b ∈ s, MeasureTheory.Integrable (fun x => ‖F b x‖ ^ (2 : ℕ)) μ :=
      fun b hb => hint b (Finset.mem_insert_of_mem hb)
    have ⟨hs_int, hs_le⟩ := ih hs_m hs_i
    have hs_meas : MeasureTheory.AEStronglyMeasurable (fun x => ∑ b ∈ s, F b x) μ :=
      Finset.aestronglyMeasurable_fun_sum s hs_m
    simp_rw [Finset.sum_insert ha]
    refine ⟨integrable_norm_add_sq ha_m hs_meas ha_i hs_int, ?_⟩
    have hstep := sqrt_integral_norm_add_sq_le ha_m hs_meas ha_i hs_int
    linarith

lemma integrable_norm_mul_sq_of_memLp4 {X : Type*} [MeasurableSpace X]
    {μ : MeasureTheory.Measure X} {f h : X → ℂ}
    (hf : MeasureTheory.MemLp f 4 μ) (hh : MeasureTheory.MemLp h 4 μ) :
    MeasureTheory.Integrable (fun x => ‖f x * h x‖ ^ (2 : ℕ)) μ := by
  have hf4 : MeasureTheory.Integrable (fun x => ‖f x‖ ^ (4 : ℕ)) μ :=
    hf.integrable_norm_pow (by decide)
  have hh4 : MeasureTheory.Integrable (fun x => ‖h x‖ ^ (4 : ℕ)) μ :=
    hh.integrable_norm_pow (by decide)
  have hdom : MeasureTheory.Integrable
      (fun x => (1 / 2 : ℝ) * (‖f x‖ ^ (4 : ℕ) + ‖h x‖ ^ (4 : ℕ))) μ :=
    (hf4.add hh4).const_mul (1 / 2 : ℝ)
  refine hdom.mono'
    ((hf.aestronglyMeasurable.mul hh.aestronglyMeasurable).norm.pow 2)
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow]
  have hsq : 0 ≤ (‖f x‖ ^ 2 - ‖h x‖ ^ 2) ^ 2 := sq_nonneg _
  nlinarith

lemma integrable_norm_bilin_sq {ι X : Type*} [Fintype ι] [MeasurableSpace X]
    {μ : MeasureTheory.Measure X} {g : ι → X → ℂ}
    (hg : ∀ i, MeasureTheory.MemLp (g i) 4 μ) (c : ι → ι → ℝ) :
    MeasureTheory.AEStronglyMeasurable
      (fun x => ∑ i : ι, ∑ l : ι, (c i l : ℂ) * (g i x * g l x)) μ ∧
    MeasureTheory.Integrable
      (fun x => ‖∑ i : ι, ∑ l : ι, (c i l : ℂ) * (g i x * g l x)‖ ^ (2 : ℕ)) μ := by
  have hterm_m : ∀ p : ι × ι, MeasureTheory.AEStronglyMeasurable
      (fun x => (c p.1 p.2 : ℂ) * (g p.1 x * g p.2 x)) μ := fun p =>
    MeasureTheory.aestronglyMeasurable_const.mul
      ((hg p.1).aestronglyMeasurable.mul (hg p.2).aestronglyMeasurable)
  have hterm_i : ∀ p : ι × ι, MeasureTheory.Integrable
      (fun x => ‖(c p.1 p.2 : ℂ) * (g p.1 x * g p.2 x)‖ ^ (2 : ℕ)) μ := by
    intro p
    have hmul := integrable_norm_mul_sq_of_memLp4 (hg p.1) (hg p.2)
    have heq : (fun x => ‖(c p.1 p.2 : ℂ) * (g p.1 x * g p.2 x)‖ ^ (2 : ℕ)) =
        fun x => (c p.1 p.2) ^ 2 * ‖g p.1 x * g p.2 x‖ ^ (2 : ℕ) := by
      ext x
      rw [norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
    rw [heq]
    exact hmul.const_mul _
  have hprod_pt : ∀ x, ∑ i : ι, ∑ l : ι, (c i l : ℂ) * (g i x * g l x) =
      ∑ p : ι × ι, (c p.1 p.2 : ℂ) * (g p.1 x * g p.2 x) := fun x =>
    (Fintype.sum_prod_type (fun p : ι × ι => (c p.1 p.2 : ℂ) * (g p.1 x * g p.2 x))).symm
  simp_rw [hprod_pt]
  refine ⟨Finset.aestronglyMeasurable_fun_sum (Finset.univ : Finset (ι × ι)) (fun p _ => hterm_m p),
    (sqrt_integral_norm_finset_sum_sq_le (Finset.univ : Finset (ι × ι))
      (fun p x => (c p.1 p.2 : ℂ) * (g p.1 x * g p.2 x))
      (fun p _ => hterm_m p) (fun p _ => hterm_i p)).1⟩

lemma integrable_norm_lin_pow4 {ι X : Type*} [Fintype ι] [MeasurableSpace X]
    {μ : MeasureTheory.Measure X} {g : ι → X → ℂ}
    (hg : ∀ i, MeasureTheory.MemLp (g i) 4 μ) (a : ι → ℝ) :
    MeasureTheory.MemLp (fun x => ∑ i : ι, (a i : ℂ) * g i x) 4 μ := by
  classical
  have hsum : ∀ S : Finset ι,
      MeasureTheory.MemLp (fun x => ∑ i ∈ S, (a i : ℂ) * g i x) 4 μ := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      simp
    | @insert i s hi ih =>
      have hterm : MeasureTheory.MemLp (fun x => (a i : ℂ) * g i x) 4 μ :=
        (hg i).const_mul (a i : ℂ)
      have hadd : MeasureTheory.MemLp
          (fun x => (a i : ℂ) * g i x + ∑ j ∈ s, (a j : ℂ) * g j x) 4 μ :=
        hterm.add ih
      simpa only [Finset.sum_insert hi] using hadd
  exact hsum Finset.univ

theorem separable_mul_L2_bound {ι X : Type*} [Fintype ι] [MeasurableSpace X]
    {μ : MeasureTheory.Measure X} {g : ι → X → ℂ} {D : ℝ}
    (hg_mem : ∀ i, MeasureTheory.MemLp (g i) 4 μ)
    (_hD : 0 ≤ D)
    (hdec : ∀ a : ι → ℝ,
      (∫ x, ‖∑ i, (a i : ℂ) * g i x‖ ^ (4 : ℕ) ∂μ) ≤ D ^ 4 * (∑ i, (a i) ^ 2) ^ 2)
    (α β : ι → ℝ) :
    Real.sqrt (∫ x, ‖∑ i, ∑ l, ((α i * β l : ℝ) : ℂ) * (g i x * g l x)‖ ^ (2 : ℕ) ∂μ) ≤
      D ^ 2 * Real.sqrt (∑ i, (α i) ^ 2) * Real.sqrt (∑ l, (β l) ^ 2) := by
  let F : X → ℂ := fun x => ∑ i, (α i : ℂ) * g i x
  let H : X → ℂ := fun x => ∑ l, (β l : ℂ) * g l x
  have hfac : ∀ x, ∑ i, ∑ l, ((α i * β l : ℝ) : ℂ) * (g i x * g l x) = F x * H x := by
    intro x
    dsimp only [F, H]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    push_cast; ring
  have hnorm_eq : (fun x => ‖∑ i, ∑ l, ((α i * β l : ℝ) : ℂ) * (g i x * g l x)‖ ^ (2 : ℕ)) =
      fun x => (‖F x‖ ^ (2 : ℕ)) * (‖H x‖ ^ (2 : ℕ)) := by
    ext x
    rw [hfac x, norm_mul, mul_pow]
  rw [hnorm_eq]
  have hF_lp := integrable_norm_lin_pow4 hg_mem α
  have hH_lp := integrable_norm_lin_pow4 hg_mem β
  have hF4 : MeasureTheory.Integrable (fun x => (‖F x‖ ^ (2 : ℕ)) ^ (2 : ℕ)) μ := by
    have h4 := hF_lp.integrable_norm_pow (by decide)
    simpa only [← pow_mul] using h4
  have hH4 : MeasureTheory.Integrable (fun x => (‖H x‖ ^ (2 : ℕ)) ^ (2 : ℕ)) μ := by
    have h4 := hH_lp.integrable_norm_pow (by decide)
    simpa only [← pow_mul] using h4
  have hFH2 : MeasureTheory.Integrable (fun x => (‖F x‖ ^ (2 : ℕ)) * (‖H x‖ ^ (2 : ℕ))) μ := by
    have h := integrable_norm_mul_sq_of_memLp4 hF_lp hH_lp
    simpa only [norm_mul, mul_pow] using h
  have hcs := integral_mul_le_sqrt_mul_sqrt
    (fun x => sq_nonneg ‖F x‖) (fun x => sq_nonneg ‖H x‖) hF4 hH4 hFH2
  have hF_bound : Real.sqrt (∫ x, (‖F x‖ ^ (2 : ℕ)) ^ (2 : ℕ) ∂μ) ≤
      D ^ 2 * (∑ i, (α i) ^ 2) := by
    have heq : (fun x => (‖F x‖ ^ (2 : ℕ)) ^ (2 : ℕ)) = fun x => ‖F x‖ ^ (4 : ℕ) := by
      ext x; ring
    rw [heq]
    have h1 := hdec α
    calc Real.sqrt (∫ x, ‖F x‖ ^ (4 : ℕ) ∂μ)
        ≤ Real.sqrt (D ^ 4 * (∑ i, (α i) ^ 2) ^ 2) := Real.sqrt_le_sqrt h1
      _ = Real.sqrt ((D ^ 2 * (∑ i, (α i) ^ 2)) ^ 2) := by congr 1; ring
      _ = D ^ 2 * (∑ i, (α i) ^ 2) :=
          Real.sqrt_sq (mul_nonneg (sq_nonneg D) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hH_bound : Real.sqrt (∫ x, (‖H x‖ ^ (2 : ℕ)) ^ (2 : ℕ) ∂μ) ≤
      D ^ 2 * (∑ l, (β l) ^ 2) := by
    have heq : (fun x => (‖H x‖ ^ (2 : ℕ)) ^ (2 : ℕ)) = fun x => ‖H x‖ ^ (4 : ℕ) := by
      ext x; ring
    rw [heq]
    have h1 := hdec β
    calc Real.sqrt (∫ x, ‖H x‖ ^ (4 : ℕ) ∂μ)
        ≤ Real.sqrt (D ^ 4 * (∑ l, (β l) ^ 2) ^ 2) := Real.sqrt_le_sqrt h1
      _ = Real.sqrt ((D ^ 2 * (∑ l, (β l) ^ 2)) ^ 2) := by congr 1; ring
      _ = D ^ 2 * (∑ l, (β l) ^ 2) :=
          Real.sqrt_sq (mul_nonneg (sq_nonneg D) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hprod : ∫ x, (‖F x‖ ^ (2 : ℕ)) * (‖H x‖ ^ (2 : ℕ)) ∂μ ≤
      (D ^ 2 * Real.sqrt (∑ i, (α i) ^ 2) * Real.sqrt (∑ l, (β l) ^ 2)) ^ 2 := by
    have hα_nn : 0 ≤ ∑ i, (α i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hβ_nn : 0 ≤ ∑ l, (β l) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hmul := mul_le_mul hF_bound hH_bound (Real.sqrt_nonneg _)
      (mul_nonneg (sq_nonneg D) hα_nn)
    have hrhs_eq :
        (D ^ 2 * (∑ i, (α i) ^ 2)) * (D ^ 2 * (∑ l, (β l) ^ 2)) =
          (D ^ 2 * Real.sqrt (∑ i, (α i) ^ 2) * Real.sqrt (∑ l, (β l) ^ 2)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hα_nn, Real.sq_sqrt hβ_nn]
      ring
    linarith
  calc Real.sqrt (∫ x, (‖F x‖ ^ (2 : ℕ)) * (‖H x‖ ^ (2 : ℕ)) ∂μ)
      ≤ Real.sqrt ((D ^ 2 * Real.sqrt (∑ i, (α i) ^ 2) * Real.sqrt (∑ l, (β l) ^ 2)) ^ 2) :=
        Real.sqrt_le_sqrt hprod
    _ = D ^ 2 * Real.sqrt (∑ i, (α i) ^ 2) * Real.sqrt (∑ l, (β l) ^ 2) :=
        Real.sqrt_sq (by positivity)

/-! ### 1C. Inductive Separable Bound for `‖a_i - a_l‖^(2m)` and Radial Self-Bootstrap -/

/-- Separable `L²(μ)` multiplier bound predicate for a kernel `K : ι → ι → ℝ`. -/
def HasSeparableL2Bound {ι X : Type*} [Fintype ι] [MeasurableSpace X]
    (q : ι → ℝ) (g : ι → X → ℂ) (μ : MeasureTheory.Measure X)
    (D : ℝ) (K : ι → ι → ℝ) (C : ℝ) : Prop :=
  ∀ u v : ι → ℝ,
    Real.sqrt (∫ x, ‖∑ i, ∑ l,
      ((Real.sqrt (q i * q l) * u i * v l * K i l : ℝ) : ℂ) * (g i x * g l x)‖ ^ (2 : ℕ) ∂μ) ≤
    C * D ^ 2 * Real.sqrt (∑ i, q i * (u i) ^ 2) * Real.sqrt (∑ l, q l * (v l) ^ 2)

lemma normSq3_sub_expand (u v : Vec3) :
    normSq3 (u - v) =
      normSq3 u + normSq3 v +
        (-2 * u 0) * v 0 + (-2 * u 1) * v 1 + (-2 * u 2) * v 2 := by
  simp only [normSq3, dot3, Fin.sum_univ_three, Pi.sub_apply]
  ring

lemma hasSeparableL2Bound_radial_pow {ι X : Type*} [Fintype ι] [MeasurableSpace X]
    {μ : MeasureTheory.Measure X} {g : ι → X → ℂ} {D ρ₀ : ℝ}
    (hg_mem : ∀ i, MeasureTheory.MemLp (g i) 4 μ)
    (hD : 0 ≤ D)
    (hdec : ∀ a : ι → ℝ,
      (∫ x, ‖∑ i, (a i : ℂ) * g i x‖ ^ (4 : ℕ) ∂μ) ≤ D ^ 4 * (∑ i, (a i) ^ 2) ^ 2)
    (q : ι → ℝ) (hq : ∀ i, 0 ≤ q i)
    (a : ι → Vec3) (hρ0 : 0 ≤ ρ₀) (ha : ∀ i, norm3 (a i) ≤ ρ₀) (m : ℕ) :
    HasSeparableL2Bound q g μ D (fun i l => (normSq3 (a i - a l)) ^ m) ((8 * ρ₀ ^ 2) ^ m) := by
  have ha_sq : ∀ i, normSq3 (a i) ≤ ρ₀ ^ 2 := by
    intro i
    rw [← norm3_sq]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (ha i) 2
  have ha_coord : ∀ i (ν : Fin 3), (a i ν) ^ 2 ≤ ρ₀ ^ 2 := by
    intro i ν
    have hle : (a i ν) ^ 2 ≤ normSq3 (a i) := by
      unfold normSq3 dot3
      have hterm : (a i ν) ^ 2 = a i ν * a i ν := sq _
      rw [hterm]
      exact Finset.single_le_sum (f := fun μ : Fin 3 => a i μ * a i μ)
        (fun μ _ => mul_self_nonneg _) (Finset.mem_univ ν)
    exact hle.trans (ha_sq i)
  induction m with
  | zero =>
    intro u v
    simp only [pow_zero, mul_one, one_mul]
    have hsep := separable_mul_L2_bound hg_mem hD hdec
      (fun i => Real.sqrt (q i) * u i) (fun l => Real.sqrt (q l) * v l)
    have hlhs : (fun x => ‖∑ i, ∑ l,
        ((Real.sqrt (q i * q l) * u i * v l : ℝ) : ℂ) * (g i x * g l x)‖ ^ (2 : ℕ)) =
      fun x => ‖∑ i, ∑ l,
        (((Real.sqrt (q i) * u i) * (Real.sqrt (q l) * v l) : ℝ) : ℂ) * (g i x * g l x)‖ ^ (2 : ℕ) := by
      ext x
      congr 2
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
      rw [Real.sqrt_mul (hq i)]
      congr 1; push_cast; ring
    have hu_sq : ∑ i, (Real.sqrt (q i) * u i) ^ 2 = ∑ i, q i * (u i) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_pow, Real.sq_sqrt (hq i)]
    have hv_sq : ∑ l, (Real.sqrt (q l) * v l) ^ 2 = ∑ l, q l * (v l) ^ 2 := by
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [mul_pow, Real.sq_sqrt (hq l)]
    rw [hlhs, ← hu_sq, ← hv_sq]
    exact hsep
  | succ m ih =>
    intro u v
    set K : ι → ι → ℝ := fun i l => (normSq3 (a i - a l)) ^ m
    set F0 : X → ℂ := fun x => ∑ i, ∑ l,
      ((Real.sqrt (q i * q l) * (u i * normSq3 (a i)) * v l * K i l : ℝ) : ℂ) * (g i x * g l x)
    set F1 : X → ℂ := fun x => ∑ i, ∑ l,
      ((Real.sqrt (q i * q l) * u i * (v l * normSq3 (a l)) * K i l : ℝ) : ℂ) * (g i x * g l x)
    set G0 : X → ℂ := fun x => ∑ i, ∑ l,
      ((Real.sqrt (q i * q l) * (u i * (-2 * a i 0)) * (v l * a l 0) * K i l : ℝ) : ℂ) * (g i x * g l x)
    set G1 : X → ℂ := fun x => ∑ i, ∑ l,
      ((Real.sqrt (q i * q l) * (u i * (-2 * a i 1)) * (v l * a l 1) * K i l : ℝ) : ℂ) * (g i x * g l x)
    set G2 : X → ℂ := fun x => ∑ i, ∑ l,
      ((Real.sqrt (q i * q l) * (u i * (-2 * a i 2)) * (v l * a l 2) * K i l : ℝ) : ℂ) * (g i x * g l x)
    have hdecomp : ∀ x,
        ∑ i, ∑ l, ((Real.sqrt (q i * q l) * u i * v l *
            (normSq3 (a i - a l)) ^ (m + 1) : ℝ) : ℂ) * (g i x * g l x) =
          (((F0 x + F1 x) + G0 x) + G1 x) + G2 x := by
      intro x
      simp only [F0, F1, G0, G1, G2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
      have hpow : (normSq3 (a i - a l)) ^ (m + 1) = normSq3 (a i - a l) * K i l := pow_succ' _ m
      rw [hpow, normSq3_sub_expand (a i) (a l)]
      push_cast
      ring
    simp_rw [hdecomp]
    have hF0 := integrable_norm_bilin_sq hg_mem
      (fun i l => Real.sqrt (q i * q l) * (u i * normSq3 (a i)) * v l * K i l)
    have hF1 := integrable_norm_bilin_sq hg_mem
      (fun i l => Real.sqrt (q i * q l) * u i * (v l * normSq3 (a l)) * K i l)
    have hG0 := integrable_norm_bilin_sq hg_mem
      (fun i l => Real.sqrt (q i * q l) * (u i * (-2 * a i 0)) * (v l * a l 0) * K i l)
    have hG1 := integrable_norm_bilin_sq hg_mem
      (fun i l => Real.sqrt (q i * q l) * (u i * (-2 * a i 1)) * (v l * a l 1) * K i l)
    have hG2 := integrable_norm_bilin_sq hg_mem
      (fun i l => Real.sqrt (q i * q l) * (u i * (-2 * a i 2)) * (v l * a l 2) * K i l)
    have hS1_m : MeasureTheory.AEStronglyMeasurable (fun x => F0 x + F1 x) μ := hF0.1.add hF1.1
    have hS1_i : MeasureTheory.Integrable (fun x => ‖F0 x + F1 x‖ ^ (2 : ℕ)) μ :=
      integrable_norm_add_sq hF0.1 hF1.1 hF0.2 hF1.2
    have hS2_m : MeasureTheory.AEStronglyMeasurable (fun x => (F0 x + F1 x) + G0 x) μ :=
      hS1_m.add hG0.1
    have hS2_i : MeasureTheory.Integrable (fun x => ‖(F0 x + F1 x) + G0 x‖ ^ (2 : ℕ)) μ :=
      integrable_norm_add_sq hS1_m hG0.1 hS1_i hG0.2
    have hS3_m : MeasureTheory.AEStronglyMeasurable (fun x => ((F0 x + F1 x) + G0 x) + G1 x) μ :=
      hS2_m.add hG1.1
    have hS3_i : MeasureTheory.Integrable (fun x => ‖((F0 x + F1 x) + G0 x) + G1 x‖ ^ (2 : ℕ)) μ :=
      integrable_norm_add_sq hS2_m hG1.1 hS2_i hG1.2
    have htri : Real.sqrt (∫ x, ‖(((F0 x + F1 x) + G0 x) + G1 x) + G2 x‖ ^ (2 : ℕ) ∂μ) ≤
        Real.sqrt (∫ x, ‖F0 x‖ ^ (2 : ℕ) ∂μ) + Real.sqrt (∫ x, ‖F1 x‖ ^ (2 : ℕ) ∂μ) +
        Real.sqrt (∫ x, ‖G0 x‖ ^ (2 : ℕ) ∂μ) + Real.sqrt (∫ x, ‖G1 x‖ ^ (2 : ℕ) ∂μ) +
        Real.sqrt (∫ x, ‖G2 x‖ ^ (2 : ℕ) ∂μ) := by
      have t4 := sqrt_integral_norm_add_sq_le hS3_m hG2.1 hS3_i hG2.2
      have t3 := sqrt_integral_norm_add_sq_le hS2_m hG1.1 hS2_i hG1.2
      have t2 := sqrt_integral_norm_add_sq_le hS1_m hG0.1 hS1_i hG0.2
      have t1 := sqrt_integral_norm_add_sq_le hF0.1 hF1.1 hF0.2 hF1.2
      linarith
    set U := Real.sqrt (∑ i, q i * (u i) ^ 2)
    set V' := Real.sqrt (∑ l, q l * (v l) ^ 2)
    set C := (8 * ρ₀ ^ 2) ^ m
    have hC_nn : 0 ≤ C := by positivity
    have hCD_nn : 0 ≤ C * D ^ 2 := by positivity
    have hU_nn : 0 ≤ U := Real.sqrt_nonneg _
    have hV_nn : 0 ≤ V' := Real.sqrt_nonneg _
    have hscale_u : ∀ w : ι → ℝ, ∀ M : ℝ, 0 ≤ M → (∀ i, (w i) ^ 2 ≤ M ^ 2) →
        Real.sqrt (∑ i, q i * (u i * w i) ^ 2) ≤ M * U := by
      intro w M hM hw
      have hsum : ∑ i, q i * (u i * w i) ^ 2 ≤ M ^ 2 * ∑ i, q i * (u i) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [mul_pow]
        have hq_u : 0 ≤ q i * (u i) ^ 2 := mul_nonneg (hq i) (sq_nonneg _)
        nlinarith [hw i]
      calc Real.sqrt (∑ i, q i * (u i * w i) ^ 2)
          ≤ Real.sqrt (M ^ 2 * ∑ i, q i * (u i) ^ 2) := Real.sqrt_le_sqrt hsum
        _ = Real.sqrt (M ^ 2) * U := Real.sqrt_mul (sq_nonneg M) _
        _ = M * U := by rw [Real.sqrt_sq hM]
    have hscale_v : ∀ w : ι → ℝ, ∀ M : ℝ, 0 ≤ M → (∀ l, (w l) ^ 2 ≤ M ^ 2) →
        Real.sqrt (∑ l, q l * (v l * w l) ^ 2) ≤ M * V' := by
      intro w M hM hw
      have hsum : ∑ l, q l * (v l * w l) ^ 2 ≤ M ^ 2 * ∑ l, q l * (v l) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun l _ => ?_
        rw [mul_pow]
        have hq_v : 0 ≤ q l * (v l) ^ 2 := mul_nonneg (hq l) (sq_nonneg _)
        nlinarith [hw l]
      calc Real.sqrt (∑ l, q l * (v l * w l) ^ 2)
          ≤ Real.sqrt (M ^ 2 * ∑ l, q l * (v l) ^ 2) := Real.sqrt_le_sqrt hsum
        _ = Real.sqrt (M ^ 2) * V' := Real.sqrt_mul (sq_nonneg M) _
        _ = M * V' := by rw [Real.sqrt_sq hM]
    have hB0 : Real.sqrt (∫ x, ‖F0 x‖ ^ (2 : ℕ) ∂μ) ≤ C * D ^ 2 * (ρ₀ ^ 2 * U) * V' := by
      have h1 := ih (fun i => u i * normSq3 (a i)) v
      have h2 := hscale_u (fun i => normSq3 (a i)) (ρ₀ ^ 2) (sq_nonneg ρ₀)
        (fun i => pow_le_pow_left₀ (normSq3_nonneg _) (ha_sq i) 2)
      exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hCD_nn) hV_nn)
    have hB1 : Real.sqrt (∫ x, ‖F1 x‖ ^ (2 : ℕ) ∂μ) ≤ C * D ^ 2 * U * (ρ₀ ^ 2 * V') := by
      have h1 := ih u (fun l => v l * normSq3 (a l))
      have h2 := hscale_v (fun l => normSq3 (a l)) (ρ₀ ^ 2) (sq_nonneg ρ₀)
        (fun l => pow_le_pow_left₀ (normSq3_nonneg _) (ha_sq l) 2)
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (mul_nonneg hCD_nn hU_nn))
    have hBG : ∀ ν : Fin 3,
        Real.sqrt (∫ x, ‖∑ i, ∑ l, ((Real.sqrt (q i * q l) * (u i * (-2 * a i ν)) *
            (v l * a l ν) * K i l : ℝ) : ℂ) * (g i x * g l x)‖ ^ (2 : ℕ) ∂μ) ≤
          C * D ^ 2 * (2 * ρ₀ * U) * (ρ₀ * V') := by
      intro ν
      have h1 := ih (fun i => u i * (-2 * a i ν)) (fun l => v l * a l ν)
      have h2 := hscale_u (fun i => -2 * a i ν) (2 * ρ₀) (by positivity) (fun i => by
        have := ha_coord i ν; nlinarith)
      have h3 := hscale_v (fun l => a l ν) ρ₀ hρ0 (fun l => ha_coord l ν)
      have h23 : Real.sqrt (∑ i, q i * (u i * (-2 * a i ν)) ^ 2) *
          Real.sqrt (∑ l, q l * (v l * a l ν) ^ 2) ≤ (2 * ρ₀ * U) * (ρ₀ * V') :=
        mul_le_mul h2 h3 (Real.sqrt_nonneg _) (by positivity)
      calc Real.sqrt (∫ x, ‖∑ i, ∑ l, ((Real.sqrt (q i * q l) * (u i * (-2 * a i ν)) *
              (v l * a l ν) * K i l : ℝ) : ℂ) * (g i x * g l x)‖ ^ (2 : ℕ) ∂μ)
          ≤ C * D ^ 2 * (Real.sqrt (∑ i, q i * (u i * (-2 * a i ν)) ^ 2) *
              Real.sqrt (∑ l, q l * (v l * a l ν) ^ 2)) := by
            linarith [h1]
        _ ≤ C * D ^ 2 * ((2 * ρ₀ * U) * (ρ₀ * V')) :=
            mul_le_mul_of_nonneg_left h23 hCD_nn
        _ = C * D ^ 2 * (2 * ρ₀ * U) * (ρ₀ * V') := by ring
    have hBG0 := hBG 0
    have hBG1 := hBG 1
    have hBG2 := hBG 2
    have hpow : (8 * ρ₀ ^ 2) ^ (m + 1) * D ^ 2 * U * V' =
        C * D ^ 2 * (ρ₀ ^ 2 * U) * V' + C * D ^ 2 * U * (ρ₀ ^ 2 * V') +
        C * D ^ 2 * (2 * ρ₀ * U) * (ρ₀ * V') + C * D ^ 2 * (2 * ρ₀ * U) * (ρ₀ * V') +
        C * D ^ 2 * (2 * ρ₀ * U) * (ρ₀ * V') := by
      simp only [C, pow_succ]; ring
    linarith

theorem radial_term_m_L2_bound {ι X : Type*} [Fintype ι] [MeasurableSpace X]
    {μ : MeasureTheory.Measure X} {g : ι → X → ℂ} {D N ρ₀ : ℝ}
    (hg_mem : ∀ i, MeasureTheory.MemLp (g i) 4 μ)
    (hD : 0 ≤ D)
    (hdec : ∀ a : ι → ℝ,
      (∫ x, ‖∑ i, (a i : ℂ) * g i x‖ ^ (4 : ℕ) ∂μ) ≤ D ^ 4 * (∑ i, (a i) ^ 2) ^ 2)
    (b : ι → Vec3) {q : ι → ℝ} (hq : q ∈ simplexSet ι)
    (hN : 0 < N) (hρ0 : 0 ≤ ρ₀)
    (hb_cap : ∀ i, norm3 (b i - N • e3Vec) ≤ ρ₀ * N) (m : ℕ) :
    let x := centered b q
    let a : ι → Vec3 := fun i => (1 / (2 * N)) • x i
    let V := variance3 b q
    Real.sqrt (∫ xpt, ‖∑ i, ∑ l,
      ((Real.sqrt (q i * q l) * ((dot3 (x i) (x l) + V) / (2 * N)) *
        (normSq3 (a i - a l)) ^ m : ℝ) : ℂ) * (g i xpt * g l xpt)‖ ^ (2 : ℕ) ∂μ) ≤
    (V * D ^ 2 / N) * (8 * ρ₀ ^ 2) ^ m := by
  dsimp only
  set x := centered b q
  set a : ι → Vec3 := fun i => (1 / (2 * N)) • x i
  set V := variance3 b q
  have hc_cap : norm3 (centroid b q - N • e3Vec) ≤ ρ₀ * N := by
    have hid : ∑ i, q i * cnormSq3 (b i - centroid b q) =
        ∑ i, q i * cnormSq3 (b i - N • e3Vec) - cnormSq3 (centroid b q - N • e3Vec) :=
      centroid_variance_identity b q hq.2 (N • e3Vec)
    have hV_nn : 0 ≤ ∑ i, q i * cnormSq3 (b i - centroid b q) :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hq.1 i) (cnormSq3_nonneg _)
    have hsum_le : ∑ i, q i * cnormSq3 (b i - N • e3Vec) ≤ ρ₀ ^ 2 * N ^ 2 := by
      calc ∑ i, q i * cnormSq3 (b i - N • e3Vec)
          ≤ ∑ i, q i * (ρ₀ * N) ^ 2 := by
            refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hq.1 i)
            rw [← normSq3_eq_cnormSq3, ← norm3_sq]
            exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (hb_cap i) 2
        _ = (ρ₀ * N) ^ 2 := by rw [← Finset.sum_mul, hq.2, one_mul]
        _ = ρ₀ ^ 2 * N ^ 2 := by ring
    have hcsq : cnormSq3 (centroid b q - N • e3Vec) ≤ (ρ₀ * N) ^ 2 := by
      have h1 : cnormSq3 (centroid b q - N • e3Vec) ≤ ρ₀ ^ 2 * N ^ 2 := by linarith
      linarith
    calc norm3 (centroid b q - N • e3Vec)
        ≤ Real.sqrt ((ρ₀ * N) ^ 2) := Real.sqrt_le_sqrt hcsq
      _ = ρ₀ * N := Real.sqrt_sq (by positivity)
  have ha_le : ∀ i, norm3 (a i) ≤ ρ₀ := by
    intro i
    have hxi : norm3 (x i) ≤ 2 * ρ₀ * N := by
      have hsub : x i = (b i - N • e3Vec) - (centroid b q - N • e3Vec) := by
        ext ν; simp [x, centered]
      have htri : snorm (x i) ≤ snorm (b i - N • e3Vec) + snorm (centroid b q - N • e3Vec) := by
        rw [hsub]; exact snorm_sub_le_add _ _
      rw [norm3_eq_snorm]
      have hb_i : snorm (b i - N • e3Vec) ≤ ρ₀ * N := hb_cap i
      have hc_i : snorm (centroid b q - N • e3Vec) ≤ ρ₀ * N := hc_cap
      linarith
    have ha_norm : norm3 (a i) = (1 / (2 * N)) * norm3 (x i) := by
      have h := snorm_smul (1 / (2 * N)) (x i)
      rw [abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * N))] at h
      exact h
    rw [ha_norm]
    calc (1 / (2 * N)) * norm3 (x i)
        ≤ (1 / (2 * N)) * (2 * ρ₀ * N) :=
          mul_le_mul_of_nonneg_left hxi (by positivity)
      _ = ρ₀ := by field_simp [hN.ne']
  have hsep := hasSeparableL2Bound_radial_pow hg_mem hD hdec q hq.1 a hρ0 ha_le m
  set K : ι → ι → ℝ := fun i l => (normSq3 (a i - a l)) ^ m
  set FV : X → ℂ := fun xpt => ∑ i, ∑ l,
    ((Real.sqrt (q i * q l) * (V / (2 * N)) * 1 * K i l : ℝ) : ℂ) * (g i xpt * g l xpt)
  set F0 : X → ℂ := fun xpt => ∑ i, ∑ l,
    ((Real.sqrt (q i * q l) * (x i 0 / (2 * N)) * (x l 0) * K i l : ℝ) : ℂ) * (g i xpt * g l xpt)
  set F1 : X → ℂ := fun xpt => ∑ i, ∑ l,
    ((Real.sqrt (q i * q l) * (x i 1 / (2 * N)) * (x l 1) * K i l : ℝ) : ℂ) * (g i xpt * g l xpt)
  set F2 : X → ℂ := fun xpt => ∑ i, ∑ l,
    ((Real.sqrt (q i * q l) * (x i 2 / (2 * N)) * (x l 2) * K i l : ℝ) : ℂ) * (g i xpt * g l xpt)
  have hdecomp : ∀ xpt,
      ∑ i, ∑ l, ((Real.sqrt (q i * q l) * ((dot3 (x i) (x l) + V) / (2 * N)) *
        (normSq3 (a i - a l)) ^ m : ℝ) : ℂ) * (g i xpt * g l xpt) =
          ((FV xpt + F0 xpt) + F1 xpt) + F2 xpt := by
    intro xpt
    simp only [FV, F0, F1, F2, K, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
    have hdot : dot3 (x i) (x l) = x i 0 * x l 0 + x i 1 * x l 1 + x i 2 * x l 2 := by
      simp [dot3, Fin.sum_univ_three]
    rw [hdot]
    push_cast
    ring
  have hnorm_eq :
      (fun xpt => ‖∑ i, ∑ l, ((Real.sqrt (q i * q l) * ((dot3 (x i) (x l) + V) / (2 * N)) *
        (normSq3 (a i - a l)) ^ m : ℝ) : ℂ) * (g i xpt * g l xpt)‖ ^ (2 : ℕ)) =
      fun xpt => ‖((FV xpt + F0 xpt) + F1 xpt) + F2 xpt‖ ^ (2 : ℕ) := by
    ext xpt; rw [hdecomp xpt]
  rw [hnorm_eq]
  have hFV := integrable_norm_bilin_sq hg_mem
    (fun i l => Real.sqrt (q i * q l) * (V / (2 * N)) * 1 * K i l)
  have hF0 := integrable_norm_bilin_sq hg_mem
    (fun i l => Real.sqrt (q i * q l) * (x i 0 / (2 * N)) * x l 0 * K i l)
  have hF1 := integrable_norm_bilin_sq hg_mem
    (fun i l => Real.sqrt (q i * q l) * (x i 1 / (2 * N)) * x l 1 * K i l)
  have hF2 := integrable_norm_bilin_sq hg_mem
    (fun i l => Real.sqrt (q i * q l) * (x i 2 / (2 * N)) * x l 2 * K i l)
  have hS1_m : MeasureTheory.AEStronglyMeasurable (fun xpt => FV xpt + F0 xpt) μ :=
    hFV.1.add hF0.1
  have hS1_i : MeasureTheory.Integrable (fun xpt => ‖FV xpt + F0 xpt‖ ^ (2 : ℕ)) μ :=
    integrable_norm_add_sq hFV.1 hF0.1 hFV.2 hF0.2
  have hS2_m : MeasureTheory.AEStronglyMeasurable (fun xpt => (FV xpt + F0 xpt) + F1 xpt) μ :=
    hS1_m.add hF1.1
  have hS2_i : MeasureTheory.Integrable (fun xpt => ‖(FV xpt + F0 xpt) + F1 xpt‖ ^ (2 : ℕ)) μ :=
    integrable_norm_add_sq hS1_m hF1.1 hS1_i hF1.2
  have htri : Real.sqrt (∫ xpt, ‖((FV xpt + F0 xpt) + F1 xpt) + F2 xpt‖ ^ (2 : ℕ) ∂μ) ≤
      Real.sqrt (∫ xpt, ‖FV xpt‖ ^ (2 : ℕ) ∂μ) + Real.sqrt (∫ xpt, ‖F0 xpt‖ ^ (2 : ℕ) ∂μ) +
      Real.sqrt (∫ xpt, ‖F1 xpt‖ ^ (2 : ℕ) ∂μ) + Real.sqrt (∫ xpt, ‖F2 xpt‖ ^ (2 : ℕ) ∂μ) := by
    have t3 := sqrt_integral_norm_add_sq_le hS2_m hF2.1 hS2_i hF2.2
    have t2 := sqrt_integral_norm_add_sq_le hS1_m hF1.1 hS1_i hF1.2
    have t1 := sqrt_integral_norm_add_sq_le hFV.1 hF0.1 hFV.2 hF0.2
    linarith
  have hV_nn : 0 ≤ V := Finset.sum_nonneg fun i _ => mul_nonneg (hq.1 i) (normSq3_nonneg _)
  have hBV : Real.sqrt (∫ xpt, ‖FV xpt‖ ^ (2 : ℕ) ∂μ) ≤
      (8 * ρ₀ ^ 2) ^ m * D ^ 2 * (V / (2 * N)) := by
    have h1 := hsep (fun _ => V / (2 * N)) (fun _ => 1)
    have hsu : ∑ i, q i * (V / (2 * N)) ^ 2 = (V / (2 * N)) ^ 2 := by
      rw [← Finset.sum_mul, hq.2, one_mul]
    have hsv : ∑ l, q l * (1 : ℝ) ^ 2 = 1 := by
      simp only [one_pow, mul_one, hq.2]
    rw [hsu, hsv, Real.sqrt_sq (by positivity), Real.sqrt_one, mul_one] at h1
    exact h1
  have hBcoord : ∀ ν : Fin 3,
      Real.sqrt (∫ xpt, ‖∑ i, ∑ l, ((Real.sqrt (q i * q l) * (x i ν / (2 * N)) *
          x l ν * K i l : ℝ) : ℂ) * (g i xpt * g l xpt)‖ ^ (2 : ℕ) ∂μ) ≤
        (8 * ρ₀ ^ 2) ^ m * D ^ 2 * ((∑ i, q i * (x i ν) ^ 2) / (2 * N)) := by
    intro ν
    have h1 := hsep (fun i => x i ν / (2 * N)) (fun l => x l ν)
    have hsu : ∑ i, q i * (x i ν / (2 * N)) ^ 2 =
        (1 / (2 * N)) ^ 2 * ∑ i, q i * (x i ν) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_; ring
    have hsq_nn : 0 ≤ ∑ i, q i * (x i ν) ^ 2 :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hq.1 i) (sq_nonneg _)
    rw [hsu, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity : 0 ≤ 1 / (2 * N))] at h1
    have hmul : (8 * ρ₀ ^ 2) ^ m * D ^ 2 * (1 / (2 * N) * Real.sqrt (∑ i, q i * (x i ν) ^ 2)) *
        Real.sqrt (∑ l, q l * (x l ν) ^ 2) =
        (8 * ρ₀ ^ 2) ^ m * D ^ 2 * ((∑ i, q i * (x i ν) ^ 2) / (2 * N)) := by
      calc (8 * ρ₀ ^ 2) ^ m * D ^ 2 * (1 / (2 * N) * Real.sqrt (∑ i, q i * (x i ν) ^ 2)) *
            Real.sqrt (∑ l, q l * (x l ν) ^ 2)
          = (8 * ρ₀ ^ 2) ^ m * D ^ 2 * (1 / (2 * N) *
              (Real.sqrt (∑ i, q i * (x i ν) ^ 2) * Real.sqrt (∑ i, q i * (x i ν) ^ 2))) := by ring
        _ = (8 * ρ₀ ^ 2) ^ m * D ^ 2 * (1 / (2 * N) * (∑ i, q i * (x i ν) ^ 2)) := by
            rw [Real.mul_self_sqrt hsq_nn]
        _ = (8 * ρ₀ ^ 2) ^ m * D ^ 2 * ((∑ i, q i * (x i ν) ^ 2) / (2 * N)) := by ring
    linarith
  have hsum_V : (∑ i, q i * (x i 0) ^ 2) + (∑ i, q i * (x i 1) ^ 2) +
      (∑ i, q i * (x i 2) ^ 2) = V := by
    simp only [V, variance3, normSq3, dot3, Fin.sum_univ_three, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_; ring
  have hB0 := hBcoord 0
  have hB1 := hBcoord 1
  have hB2 := hBcoord 2
  have hcomb :
      (8 * ρ₀ ^ 2) ^ m * D ^ 2 * (V / (2 * N)) +
      (8 * ρ₀ ^ 2) ^ m * D ^ 2 * ((∑ i, q i * (x i 0) ^ 2) / (2 * N)) +
      (8 * ρ₀ ^ 2) ^ m * D ^ 2 * ((∑ i, q i * (x i 1) ^ 2) / (2 * N)) +
      (8 * ρ₀ ^ 2) ^ m * D ^ 2 * ((∑ i, q i * (x i 2) ^ 2) / (2 * N)) =
      (V * D ^ 2 / N) * (8 * ρ₀ ^ 2) ^ m := by
    have hsum3 : ((∑ i, q i * (x i 0) ^ 2) / (2 * N) + (∑ i, q i * (x i 1) ^ 2) / (2 * N) +
        (∑ i, q i * (x i 2) ^ 2) / (2 * N)) = V / (2 * N) := by
      rw [← add_div, ← add_div, hsum_V]
    calc (8 * ρ₀ ^ 2) ^ m * D ^ 2 * (V / (2 * N)) +
          (8 * ρ₀ ^ 2) ^ m * D ^ 2 * ((∑ i, q i * (x i 0) ^ 2) / (2 * N)) +
          (8 * ρ₀ ^ 2) ^ m * D ^ 2 * ((∑ i, q i * (x i 1) ^ 2) / (2 * N)) +
          (8 * ρ₀ ^ 2) ^ m * D ^ 2 * ((∑ i, q i * (x i 2) ^ 2) / (2 * N))
        = (8 * ρ₀ ^ 2) ^ m * D ^ 2 * (V / (2 * N) +
            ((∑ i, q i * (x i 0) ^ 2) / (2 * N) + (∑ i, q i * (x i 1) ^ 2) / (2 * N) +
              (∑ i, q i * (x i 2) ^ 2) / (2 * N))) := by ring
      _ = (8 * ρ₀ ^ 2) ^ m * D ^ 2 * (V / (2 * N) + V / (2 * N)) := by rw [hsum3]
      _ = (V * D ^ 2 / N) * (8 * ρ₀ ^ 2) ^ m := by ring
  linarith

theorem radial_self_bootstrap_bound {ι X : Type*} [Fintype ι] [MeasurableSpace X]
    {μ : MeasureTheory.Measure X} {g : ι → X → ℂ} {D N ρ₀ : ℝ}
    (hg_mem : ∀ i, MeasureTheory.MemLp (g i) 4 μ)
    (hD : 0 ≤ D)
    (hdec : ∀ a : ι → ℝ,
      (∫ x, ‖∑ i, (a i : ℂ) * g i x‖ ^ (4 : ℕ) ∂μ) ≤ D ^ 4 * (∑ i, (a i) ^ 2) ^ 2)
    (b : ι → Vec3) {q : ι → ℝ} (hq : q ∈ simplexSet ι)
    (hN : 0 < N) (hρ0 : 0 < ρ₀) (hρ1 : ρ₀ ≤ 1 / 4)
    (hb_sphere : ∀ i, normSq3 (b i) = N ^ 2)
    (hb_cap : ∀ i, norm3 (b i - N • e3Vec) ≤ ρ₀ * N) :
    2 * ∫ x, ‖∑ i, ∑ l,
      ((Real.sqrt (q i * q l) * phiVal (centroid b q) ((1 / 2 : ℝ) • (b i + b l)) : ℝ) : ℂ) *
        (g i x * g l x)‖ ^ (2 : ℕ) ∂μ ≤
      8 * ρ₀ ^ 2 * D ^ 4 * variance3 b q := by
  set c := centroid b q
  set x := centered b q
  set a : ι → Vec3 := fun i => (1 / (2 * N)) • x i
  set V := variance3 b q
  have hV_nn : 0 ≤ V := Finset.sum_nonneg fun i _ => mul_nonneg (hq.1 i) (normSq3_nonneg _)
  -- Step 1: Identify `phiVal c M_{il}` with the binomial power series in `u_{il} = ‖a_i - a_l‖²`.
  have hV_eq : V = N ^ 2 - normSq3 c := by
    have hid : ∑ i, q i * cnormSq3 (b i - c) =
        ∑ i, q i * cnormSq3 (b i - 0) - cnormSq3 (c - 0) :=
      centroid_variance_identity b q hq.2 0
    have hsum : ∑ i, q i * cnormSq3 (b i - 0) = N ^ 2 := by
      have hbi : ∀ i, cnormSq3 (b i - 0) = N ^ 2 := fun i => by
        rw [sub_zero, ← normSq3_eq_cnormSq3]; exact hb_sphere i
      simp_rw [hbi, ← Finset.sum_mul, hq.2, one_mul]
    have hc0 : cnormSq3 (c - 0) = normSq3 c := by
      rw [sub_zero, ← normSq3_eq_cnormSq3]
    change ∑ i, q i * cnormSq3 (b i - c) = N ^ 2 - normSq3 c
    linarith
  have ha_diff_le : ∀ i l, normSq3 (a i - a l) ≤ ρ₀ ^ 2 := by
    intro i l
    have hdist : norm3 (b i - b l) ≤ 2 * ρ₀ * N := by
      have hsub : b i - b l = (b i - N • e3Vec) - (b l - N • e3Vec) := by ext ν; simp
      have htri : snorm (b i - b l) ≤ snorm (b i - N • e3Vec) + snorm (b l - N • e3Vec) := by
        rw [hsub]; exact snorm_sub_le_add _ _
      rw [norm3_eq_snorm]
      have hi : snorm (b i - N • e3Vec) ≤ ρ₀ * N := hb_cap i
      have hl : snorm (b l - N • e3Vec) ≤ ρ₀ * N := hb_cap l
      linarith
    have hdiff_eq : a i - a l = (1 / (2 * N)) • (b i - b l) := by
      ext ν; simp only [a, x, centered, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hdiff_eq, show normSq3 ((1 / (2 * N)) • (b i - b l)) =
        (1 / (2 * N)) ^ 2 * normSq3 (b i - b l) from snormSq_smul _ _]
    have hsq : normSq3 (b i - b l) ≤ (2 * ρ₀ * N) ^ 2 := by
      rw [← norm3_sq]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hdist 2
    calc (1 / (2 * N)) ^ 2 * normSq3 (b i - b l)
        ≤ (1 / (2 * N)) ^ 2 * (2 * ρ₀ * N) ^ 2 := mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
      _ = ρ₀ ^ 2 := by field_simp [hN.ne']
  have hphi_eq : ∀ i l,
      phiVal c ((1 / 2 : ℝ) • (b i + b l)) =
        ((dot3 (x i) (x l) + V) / (2 * N)) *
          (1 - normSq3 (a i - a l)) ^ (-(1 : ℝ) / 2) := by
    intro i l
    set M := (1 / 2 : ℝ) • (b i + b l)
    have h1 := spherical_chord_identity_left (b i) (b l) c N (hb_sphere i)
    have h2 := spherical_chord_identity_right (b i) (b l) c N (hb_sphere l)
    have hnum : sdot (M - c) M = (dot3 (x i) (x l) + V) / 2 := by
      have havg : 2 * sdot (M - c) M = sdot (b i - c) M + sdot (b l - c) M := by
        simp only [M, sdot_sub_left, sdot_smul_left, sdot_add_left]; ring
      have hx_eq : sdot (b i - c) (b l - c) = dot3 (x i) (x l) := rfl
      have hV_eq' : N ^ 2 - snormSq c = V := hV_eq.symm
      linarith
    have hu_lt : normSq3 (a i - a l) < 1 := by
      have hle := ha_diff_le i l
      nlinarith
    have hmid_sq : snormSq M = N ^ 2 * (1 - normSq3 (a i - a l)) := by
      rw [spherical_midpoint_norm_sq (b i) (b l) N (hb_sphere i) (hb_sphere l)]
      have hdiff_eq : b i - b l = (2 * N) • (a i - a l) := by
        ext ν; simp only [a, x, centered, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        field_simp [hN.ne']; ring
      rw [hdiff_eq, snormSq_smul]
      change N ^ 2 - (2 * N) ^ 2 * normSq3 (a i - a l) / 4 = N ^ 2 * (1 - normSq3 (a i - a l))
      ring
    have hmid_norm : snorm M = N * Real.sqrt (1 - normSq3 (a i - a l)) := by
      rw [snorm, hmid_sq, Real.sqrt_mul (sq_nonneg N), Real.sqrt_sq hN.le]
    have hinv_sqrt : (Real.sqrt (1 - normSq3 (a i - a l)))⁻¹ =
        (1 - normSq3 (a i - a l)) ^ (-(1 : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, show -(1 : ℝ) / 2 = -(1 / 2 : ℝ) by ring,
        Real.rpow_neg (by linarith)]
    unfold phiVal
    rw [hnum, hmid_norm, ← hinv_sqrt]
    field_simp [hN.ne', (Real.sqrt_pos.mpr (by linarith : 0 < 1 - normSq3 (a i - a l))).ne']
  -- Step 2: Partial-sum approximation of `phiVal` and L² triangle inequality.
  let Φ : ι → ι → ℝ := fun i l => phiVal c ((1 / 2 : ℝ) • (b i + b l))
  let ΦM : ℕ → ι → ι → ℝ := fun M i l =>
    ((dot3 (x i) (x l) + V) / (2 * N)) *
      ∑ m ∈ Finset.range M,
        ((Nat.choose (2 * m) m : ℝ) / (4 : ℝ) ^ m) * (normSq3 (a i - a l)) ^ m
  have hΦM_tendsto : ∀ i l, Filter.Tendsto (fun M => ΦM M i l) Filter.atTop (nhds (Φ i l)) := by
    intro i l
    have hu0 : 0 ≤ normSq3 (a i - a l) := normSq3_nonneg _
    have hu1 : normSq3 (a i - a l) < 1 := by nlinarith [ha_diff_le i l]
    have hsum := (centralBinom_hasSum_rpow hu0 hu1).tendsto_sum_nat
    simpa only [Φ, ΦM, hphi_eq i l] using
      hsum.const_mul ((dot3 (x i) (x l) + V) / (2 * N))
  set S : X → ℂ := fun xpt => ∑ i, ∑ l,
    ((Real.sqrt (q i * q l) * Φ i l : ℝ) : ℂ) * (g i xpt * g l xpt)
  let SM : ℕ → X → ℂ := fun M xpt => ∑ i, ∑ l,
    ((Real.sqrt (q i * q l) * ΦM M i l : ℝ) : ℂ) * (g i xpt * g l xpt)
  have hSM_bound : ∀ M : ℕ,
      Real.sqrt (∫ xpt, ‖SM M xpt‖ ^ (2 : ℕ) ∂μ) ≤ 2 * V * D ^ 2 / N := by
    intro M
    let Tm : ℕ → X → ℂ := fun m xpt => ∑ i, ∑ l,
      ((Real.sqrt (q i * q l) * ((dot3 (x i) (x l) + V) / (2 * N)) *
        (((Nat.choose (2 * m) m : ℝ) / (4 : ℝ) ^ m) * (normSq3 (a i - a l)) ^ m) : ℝ) : ℂ) *
          (g i xpt * g l xpt)
    have hSM_eq : ∀ xpt, SM M xpt = ∑ m ∈ Finset.range M, Tm m xpt := by
      intro xpt
      have hterm_exp : ∀ i l : ι,
          ((Real.sqrt (q i * q l) * ΦM M i l : ℝ) : ℂ) * (g i xpt * g l xpt) =
            ∑ m ∈ Finset.range M,
              ((Real.sqrt (q i * q l) * ((dot3 (x i) (x l) + V) / (2 * N)) *
                (((Nat.choose (2 * m) m : ℝ) / (4 : ℝ) ^ m) * (normSq3 (a i - a l)) ^ m) : ℝ) : ℂ) *
                (g i xpt * g l xpt) := by
        intro i l
        dsimp only [ΦM]
        have hrew : Real.sqrt (q i * q l) * (((dot3 (x i) (x l) + V) / (2 * N)) *
            ∑ m ∈ Finset.range M, ((Nat.choose (2 * m) m : ℝ) / (4 : ℝ) ^ m) *
              (normSq3 (a i - a l)) ^ m) =
            ∑ m ∈ Finset.range M, Real.sqrt (q i * q l) * ((dot3 (x i) (x l) + V) / (2 * N)) *
              (((Nat.choose (2 * m) m : ℝ) / (4 : ℝ) ^ m) * (normSq3 (a i - a l)) ^ m) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => ?_; ring
        rw [hrew]
        push_cast
        rw [Finset.sum_mul]
      calc SM M xpt
          = ∑ i : ι, ∑ l : ι, ∑ m ∈ Finset.range M,
              ((Real.sqrt (q i * q l) * ((dot3 (x i) (x l) + V) / (2 * N)) *
                (((Nat.choose (2 * m) m : ℝ) / (4 : ℝ) ^ m) * (normSq3 (a i - a l)) ^ m) : ℝ) : ℂ) *
                (g i xpt * g l xpt) := by
              dsimp only [SM]
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => hterm_exp i l
        _ = ∑ i : ι, ∑ m ∈ Finset.range M, ∑ l : ι,
              ((Real.sqrt (q i * q l) * ((dot3 (x i) (x l) + V) / (2 * N)) *
                (((Nat.choose (2 * m) m : ℝ) / (4 : ℝ) ^ m) * (normSq3 (a i - a l)) ^ m) : ℝ) : ℂ) *
                (g i xpt * g l xpt) := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ m ∈ Finset.range M, Tm m xpt := Finset.sum_comm
    simp_rw [hSM_eq]
    have hTm_int : ∀ m ∈ Finset.range M,
        MeasureTheory.AEStronglyMeasurable (Tm m) μ ∧
        MeasureTheory.Integrable (fun xpt => ‖Tm m xpt‖ ^ (2 : ℕ)) μ := fun m _ =>
      integrable_norm_bilin_sq hg_mem _
    have htri := (sqrt_integral_norm_finset_sum_sq_le (Finset.range M) Tm
      (fun m hm => (hTm_int m hm).1) (fun m hm => (hTm_int m hm).2)).2
    have hTm_le : ∀ m : ℕ, Real.sqrt (∫ xpt, ‖Tm m xpt‖ ^ (2 : ℕ) ∂μ) ≤
        (V * D ^ 2 / N) * (8 * ρ₀ ^ 2) ^ m := by
      intro m
      set cm := (Nat.choose (2 * m) m : ℝ) / (4 : ℝ) ^ m
      have hTm_scale : ∀ xpt, Tm m xpt = (cm : ℂ) * ∑ i, ∑ l,
          ((Real.sqrt (q i * q l) * ((dot3 (x i) (x l) + V) / (2 * N)) *
            (normSq3 (a i - a l)) ^ m : ℝ) : ℂ) * (g i xpt * g l xpt) := by
        intro xpt
        simp only [Tm, cm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
        push_cast; ring
      have hnorm_sc : (fun xpt => ‖Tm m xpt‖ ^ (2 : ℕ)) = fun xpt =>
          cm ^ 2 * ‖∑ i, ∑ l, ((Real.sqrt (q i * q l) * ((dot3 (x i) (x l) + V) / (2 * N)) *
            (normSq3 (a i - a l)) ^ m : ℝ) : ℂ) * (g i xpt * g l xpt)‖ ^ (2 : ℕ) := by
        ext xpt
        rw [hTm_scale xpt, norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
      rw [hnorm_sc, MeasureTheory.integral_const_mul, Real.sqrt_mul (sq_nonneg cm),
        Real.sqrt_sq (centralBinom_nonneg m)]
      have hrad := radial_term_m_L2_bound hg_mem hD hdec b hq hN hρ0.le hb_cap m
      dsimp only at hrad
      calc cm * Real.sqrt (∫ xpt, ‖∑ i, ∑ l,
            ((Real.sqrt (q i * q l) * ((dot3 (x i) (x l) + V) / (2 * N)) *
              (normSq3 (a i - a l)) ^ m : ℝ) : ℂ) * (g i xpt * g l xpt)‖ ^ (2 : ℕ) ∂μ)
          ≤ 1 * ((V * D ^ 2 / N) * (8 * ρ₀ ^ 2) ^ m) :=
            mul_le_mul (centralBinom_le_one m) hrad (Real.sqrt_nonneg _) (by norm_num)
        _ = (V * D ^ 2 / N) * (8 * ρ₀ ^ 2) ^ m := one_mul _
    have hgeom : ∑ m ∈ Finset.range M, (8 * ρ₀ ^ 2) ^ m ≤ 2 := by
      have hr0 : 0 ≤ 8 * ρ₀ ^ 2 := by positivity
      have hr1 : 8 * ρ₀ ^ 2 ≤ 1 / 2 := by nlinarith
      have hgeom_eq := geom_sum_eq (show (8 * ρ₀ ^ 2 : ℝ) ≠ 1 by linarith) M
      rw [hgeom_eq]
      have hnum : (8 * ρ₀ ^ 2) ^ M - 1 ≥ -1 := by
        have : 0 ≤ (8 * ρ₀ ^ 2) ^ M := pow_nonneg hr0 M
        linarith
      have hden : (8 * ρ₀ ^ 2 : ℝ) - 1 ≤ -(1 / 2 : ℝ) := by linarith
      have hdiv : ((8 * ρ₀ ^ 2) ^ M - 1) / (8 * ρ₀ ^ 2 - 1) =
          (1 - (8 * ρ₀ ^ 2) ^ M) / (1 - 8 * ρ₀ ^ 2) := by
        have hne : (8 * ρ₀ ^ 2 : ℝ) - 1 ≠ 0 := by linarith
        have hne' : 1 - (8 * ρ₀ ^ 2 : ℝ) ≠ 0 := by linarith
        field_simp [hne, hne']; ring
      rw [hdiv]
      rw [div_le_iff₀ (by linarith : 0 < 1 - 8 * ρ₀ ^ 2)]
      have : 0 ≤ (8 * ρ₀ ^ 2) ^ M := pow_nonneg hr0 M
      linarith
    calc Real.sqrt (∫ xpt, ‖∑ m ∈ Finset.range M, Tm m xpt‖ ^ (2 : ℕ) ∂μ)
        ≤ ∑ m ∈ Finset.range M, Real.sqrt (∫ xpt, ‖Tm m xpt‖ ^ (2 : ℕ) ∂μ) := htri
      _ ≤ ∑ m ∈ Finset.range M, (V * D ^ 2 / N) * (8 * ρ₀ ^ 2) ^ m :=
          Finset.sum_le_sum fun m _ => hTm_le m
      _ = (V * D ^ 2 / N) * ∑ m ∈ Finset.range M, (8 * ρ₀ ^ 2) ^ m := by rw [← Finset.mul_sum]
      _ ≤ (V * D ^ 2 / N) * 2 := mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = 2 * V * D ^ 2 / N := by ring
  -- Step 3: Show `‖S - SM M‖_{L²} → 0` and conclude `‖S‖_{L²} ≤ 2 V D² / N`.
  let errBound : ℕ → ℝ := fun M =>
    ∑ p : ι × ι, Real.sqrt (q p.1 * q p.2) * |Φ p.1 p.2 - ΦM M p.1 p.2| *
      Real.sqrt (∫ xpt, ‖g p.1 xpt * g p.2 xpt‖ ^ (2 : ℕ) ∂μ)
  have herr_le : ∀ M : ℕ,
      Real.sqrt (∫ xpt, ‖S xpt‖ ^ (2 : ℕ) ∂μ) ≤ 2 * V * D ^ 2 / N + errBound M := by
    intro M
    let Diff : X → ℂ := fun xpt => ∑ i, ∑ l,
      ((Real.sqrt (q i * q l) * (Φ i l - ΦM M i l) : ℝ) : ℂ) * (g i xpt * g l xpt)
    have hS_split : ∀ xpt, S xpt = SM M xpt + Diff xpt := by
      intro xpt
      simp only [S, SM, Diff, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
      push_cast; ring
    have hSM_i := integrable_norm_bilin_sq hg_mem (fun i l => Real.sqrt (q i * q l) * ΦM M i l)
    have hD_i := integrable_norm_bilin_sq hg_mem
      (fun i l => Real.sqrt (q i * q l) * (Φ i l - ΦM M i l))
    have htri1 : Real.sqrt (∫ xpt, ‖S xpt‖ ^ (2 : ℕ) ∂μ) ≤
        Real.sqrt (∫ xpt, ‖SM M xpt‖ ^ (2 : ℕ) ∂μ) +
        Real.sqrt (∫ xpt, ‖Diff xpt‖ ^ (2 : ℕ) ∂μ) := by
      simp_rw [hS_split]
      exact sqrt_integral_norm_add_sq_le hSM_i.1 hD_i.1 hSM_i.2 hD_i.2
    have hDiff_eq : ∀ xpt, Diff xpt = ∑ p : ι × ι,
        ((Real.sqrt (q p.1 * q p.2) * (Φ p.1 p.2 - ΦM M p.1 p.2) : ℝ) : ℂ) *
          (g p.1 xpt * g p.2 xpt) := fun xpt => by
      dsimp only [Diff]
      exact (Fintype.sum_prod_type (fun p : ι × ι =>
        ((Real.sqrt (q p.1 * q p.2) * (Φ p.1 p.2 - ΦM M p.1 p.2) : ℝ) : ℂ) *
          (g p.1 xpt * g p.2 xpt))).symm
    have hDiff_le : Real.sqrt (∫ xpt, ‖Diff xpt‖ ^ (2 : ℕ) ∂μ) ≤ errBound M := by
      simp_rw [hDiff_eq]
      have htm := sqrt_integral_norm_finset_sum_sq_le (Finset.univ : Finset (ι × ι))
        (fun (p : ι × ι) xpt =>
          ((Real.sqrt (q p.1 * q p.2) * (Φ p.1 p.2 - ΦM M p.1 p.2) : ℝ) : ℂ) *
            (g p.1 xpt * g p.2 xpt))
        (fun (p : ι × ι) _ => MeasureTheory.aestronglyMeasurable_const.mul
          ((hg_mem p.1).aestronglyMeasurable.mul (hg_mem p.2).aestronglyMeasurable))
        (fun (p : ι × ι) _ => by
          have hmul := integrable_norm_mul_sq_of_memLp4 (hg_mem p.1) (hg_mem p.2)
          have heq : (fun xpt => ‖((Real.sqrt (q p.1 * q p.2) * (Φ p.1 p.2 - ΦM M p.1 p.2) : ℝ) : ℂ) *
              (g p.1 xpt * g p.2 xpt)‖ ^ (2 : ℕ)) =
              fun xpt => (Real.sqrt (q p.1 * q p.2) * (Φ p.1 p.2 - ΦM M p.1 p.2)) ^ 2 *
                ‖g p.1 xpt * g p.2 xpt‖ ^ (2 : ℕ) := by
            ext xpt; rw [norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
          rw [heq]; exact hmul.const_mul _)
      refine htm.2.trans (Finset.sum_le_sum fun (p : ι × ι) _ => ?_)
      have heq : (fun xpt => ‖((Real.sqrt (q p.1 * q p.2) * (Φ p.1 p.2 - ΦM M p.1 p.2) : ℝ) : ℂ) *
          (g p.1 xpt * g p.2 xpt)‖ ^ (2 : ℕ)) =
          fun xpt => (Real.sqrt (q p.1 * q p.2) * |Φ p.1 p.2 - ΦM M p.1 p.2|) ^ 2 *
            ‖g p.1 xpt * g p.2 xpt‖ ^ (2 : ℕ) := by
        ext xpt
        rw [norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs, mul_pow,
          ← sq_abs (Φ p.1 p.2 - ΦM M p.1 p.2), ← mul_pow]
      rw [heq, MeasureTheory.integral_const_mul, Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _))]
    linarith [hSM_bound M]
  have herr_tendsto : Filter.Tendsto errBound Filter.atTop (nhds 0) := by
    classical
    have hterm : ∀ p : ι × ι, Filter.Tendsto
        (fun M => Real.sqrt (q p.1 * q p.2) * |Φ p.1 p.2 - ΦM M p.1 p.2| *
          Real.sqrt (∫ xpt, ‖g p.1 xpt * g p.2 xpt‖ ^ (2 : ℕ) ∂μ))
        Filter.atTop (nhds 0) := by
      intro p
      have hsub : Filter.Tendsto (fun M => Φ p.1 p.2 - ΦM M p.1 p.2) Filter.atTop (nhds 0) := by
        simpa using (tendsto_const_nhds (x := Φ p.1 p.2)).sub (hΦM_tendsto p.1 p.2)
      have habs : Filter.Tendsto (fun M => |Φ p.1 p.2 - ΦM M p.1 p.2|) Filter.atTop (nhds 0) := by
        simpa using hsub.abs
      have hmul1 := habs.const_mul (Real.sqrt (q p.1 * q p.2))
      have hmul2 := hmul1.mul_const (Real.sqrt (∫ xpt, ‖g p.1 xpt * g p.2 xpt‖ ^ (2 : ℕ) ∂μ))
      simpa using hmul2
    have hsum : ∀ S : Finset (ι × ι), Filter.Tendsto
        (fun M => ∑ p ∈ S, Real.sqrt (q p.1 * q p.2) * |Φ p.1 p.2 - ΦM M p.1 p.2| *
          Real.sqrt (∫ xpt, ‖g p.1 xpt * g p.2 xpt‖ ^ (2 : ℕ) ∂μ))
        Filter.atTop (nhds 0) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        have hadd := (hterm a).add ih
        simpa only [Finset.sum_insert ha, add_zero] using hadd
    exact hsum Finset.univ
  have hS_norm : Real.sqrt (∫ xpt, ‖S xpt‖ ^ (2 : ℕ) ∂μ) ≤ 2 * V * D ^ 2 / N := by
    have htend : Filter.Tendsto (fun M => 2 * V * D ^ 2 / N + errBound M)
        Filter.atTop (nhds (2 * V * D ^ 2 / N)) := by
      simpa using tendsto_const_nhds.add herr_tendsto
    exact ge_of_tendsto' htend herr_le
  -- Step 4: Square, multiply by 2, and apply `V ≤ ρ₀² N²`.
  have hS_sq : ∫ xpt, ‖S xpt‖ ^ (2 : ℕ) ∂μ ≤ (2 * V * D ^ 2 / N) ^ 2 := by
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hS_norm 2
    rwa [Real.sq_sqrt (MeasureTheory.integral_nonneg fun _ => sq_nonneg _)] at hsq
  have hV_le : V ≤ ρ₀ ^ 2 * N ^ 2 := by
    exact variance_le_rho_sq_N_sq b q N ρ₀ hq.1 hq.2 hb_cap
  have hstep : 2 * ∫ xpt, ‖S xpt‖ ^ (2 : ℕ) ∂μ ≤ 8 * V ^ 2 * D ^ 4 / N ^ 2 := by
    have heq : 2 * (2 * V * D ^ 2 / N) ^ 2 = 8 * V ^ 2 * D ^ 4 / N ^ 2 := by ring
    linarith
  have hfinal : 8 * V ^ 2 * D ^ 4 / N ^ 2 ≤ 8 * ρ₀ ^ 2 * D ^ 4 * V := by
    rw [div_le_iff₀ (sq_pos_of_pos hN)]
    have h1 : 0 ≤ 8 * D ^ 4 * V := by positivity
    nlinarith
  exact hstep.trans hfinal

/-! ## Part 2: 3D Spherical Gram Disintegration & Crowning Theorem 1.2 -/

open scoped Classical

/-- Complete 3D spherical cap Gram disintegration package on a genuine measure space `(X, μ)`,
bundling the frequency centers `b_i ∈ N Ω_{ρ₀}(e₃)`, ball-packing bound `M` at radius `64 B`,
finite row disintegration `(a_{r,ij}, h_r)` satisfying the 3D spherical polarization row condition,
and the `L⁴/L²` decoupling family `{g_i}` with constant `D`. -/
structure SphericalGramData (ι α X : Type*) [Fintype ι] [Fintype α]
    [MeasurableSpace X] (μ : MeasureTheory.Measure X) where
  b : ι → Vec3
  B : ℝ
  M : ℝ
  N : ℝ
  ρ₀ : ℝ
  D : ℝ
  hB : 1 ≤ B
  hM : 1 ≤ M
  hN_pos : 0 < N
  hρ0_pos : 0 < ρ₀
  hρ0_le : ρ₀ ≤ 1 / 4
  hD_nonneg : 0 ≤ D
  hb_sphere : ∀ i : ι, normSq3 (b i) = N ^ 2
  hb_cap : ∀ i : ι, norm3 (b i - N • e3Vec) ≤ ρ₀ * N
  hpack : ∀ y : Vec3,
    ((Finset.univ.filter (fun k : ι => norm3 (b k - y) ≤ 64 * B)).card : ℝ) ≤ M
  a : α → ι → ι → ℝ
  h : α → Vec3
  g : ι → X → ℂ
  hg_mem : ∀ i : ι, MeasureTheory.MemLp (g i) 4 μ
  hdec : ∀ c : ι → ℝ,
    (∫ x, ‖∑ i, (c i : ℂ) * g i x‖ ^ (4 : ℕ) ∂μ) ≤ D ^ 4 * (∑ i, (c i) ^ 2) ^ 2
  hG_integral : ∀ i j k l : ι,
    (∑ r : α, a r i j * a r k l) =
      (∫ x, (g i x * g l x) * starRingEnd ℂ (g j x * g k x) ∂μ).re
  hsum_abs_a : ∀ i j k l : ι, ∑ r : α, |a r i j * a r k l| ≤ 1
  hrow_cond : ∀ (r : α) (i j k l : ι), a r i j * a r k l ≠ 0 →
    ∃ v m : Vec3,
      norm3 (h r - (b i - b j)) ≤ B ∧
      norm3 (h r - (b k - b l)) ≤ B ∧
      norm3 (v - (b i - b k)) ≤ B ∧
      norm3 (v - (b j - b l)) ≤ B ∧
      norm3 (m - (1 / 2 : ℝ) • (b i + b l)) ≤ B / 2 ∧
      |dot3 (h r) v| ≤ 2 * B ∧
      |dot3 m (h r)| ≤ B ∧
      |dot3 m v| ≤ B

/-- The real Gram tensor `G_{ijkl} = ∑ r, a_{r,ij} a_{r,kl}`. -/
def SphericalGramData.G {ι α X : Type*} [Fintype ι] [Fintype α]
    [MeasurableSpace X] {μ : MeasureTheory.Measure X}
    (data : SphericalGramData ι α X μ) (i j k l : ι) : ℝ :=
  ∑ r : α, data.a r i j * data.a r k l

lemma SphericalGramData.hb_cap_quarter {ι α X : Type*} [Fintype ι] [Fintype α]
    [MeasurableSpace X] {μ : MeasureTheory.Measure X}
    (data : SphericalGramData ι α X μ) (i : ι) :
    cnorm3 (data.b i - data.N • e3Vec) ≤ (1 / 4 : ℝ) * data.N := by
  have hi : cnorm3 (data.b i - data.N • e3Vec) ≤ data.ρ₀ * data.N := data.hb_cap i
  have hle : data.ρ₀ * data.N ≤ (1 / 4 : ℝ) * data.N :=
    mul_le_mul_of_nonneg_right data.hρ0_le data.hN_pos.le
  exact hi.trans hle

lemma SphericalGramData.G_abs_le_one {ι α X : Type*} [Fintype ι] [Fintype α]
    [MeasurableSpace X] {μ : MeasureTheory.Measure X}
    (data : SphericalGramData ι α X μ) (i j k l : ι) :
    |data.G i j k l| ≤ 1 := by
  unfold SphericalGramData.G
  exact (Finset.abs_sum_le_sum_abs _ _).trans (data.hsum_abs_a i j k l)

lemma snorm_eq_cnorm3 (u : Vec3) : snorm u = cnorm3 u := rfl

lemma integrable_finset_sum_real {α X : Type*} [MeasurableSpace X] {μ : MeasureTheory.Measure X}
    (S : Finset α) (f : α → X → ℝ) (hf : ∀ a ∈ S, MeasureTheory.Integrable (f a) μ) :
    MeasureTheory.Integrable (fun x => ∑ a ∈ S, f a x) μ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs := ih fun b hb => hf b (Finset.mem_insert_of_mem hb)
    have hadd : MeasureTheory.Integrable (fun x => f a x + ∑ b ∈ s, f b x) μ := hfa.add hfs
    simpa only [Finset.sum_insert ha] using hadd

lemma integral_finset_sum_real {α X : Type*} [MeasurableSpace X] {μ : MeasureTheory.Measure X}
    (S : Finset α) (f : α → X → ℝ) (hf : ∀ a ∈ S, MeasureTheory.Integrable (f a) μ) :
    ∫ x, ∑ a ∈ S, f a x ∂μ = ∑ a ∈ S, ∫ x, f a x ∂μ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ b ∈ s, MeasureTheory.Integrable (f b) μ :=
      fun b hb => hf b (Finset.mem_insert_of_mem hb)
    have hsum_int := integrable_finset_sum_real s f hfs
    simp_rw [Finset.sum_insert ha]
    rw [MeasureTheory.integral_add hfa hsum_int, ih hfs]

lemma SphericalGramData.G_symm_jk {ι α X : Type*} [Fintype ι] [Fintype α]
    [MeasurableSpace X] {μ : MeasureTheory.Measure X}
    (data : SphericalGramData ι α X μ) (i j k l : ι) :
    data.G i j k l = data.G i k j l := by
  unfold SphericalGramData.G
  rw [data.hG_integral i j k l, data.hG_integral i k j l]
  congr 1
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [mul_comm (data.g j x) (data.g k x)]

lemma SphericalGramData.integrable_quad {ι α X : Type*} [Fintype ι] [Fintype α]
    [MeasurableSpace X] {μ : MeasureTheory.Measure X}
    (data : SphericalGramData ι α X μ) (i j k l : ι) :
    MeasureTheory.Integrable
      (fun x => (data.g i x * data.g l x) * starRingEnd ℂ (data.g j x * data.g k x)) μ := by
  have h1 := integrable_norm_mul_sq_of_memLp4 (data.hg_mem i) (data.hg_mem l)
  have h2 := integrable_norm_mul_sq_of_memLp4 (data.hg_mem j) (data.hg_mem k)
  have hdom : MeasureTheory.Integrable
      (fun x => (1 / 2 : ℝ) * (‖data.g i x * data.g l x‖ ^ (2 : ℕ) +
        ‖data.g j x * data.g k x‖ ^ (2 : ℕ))) μ :=
    (h1.add h2).const_mul (1 / 2 : ℝ)
  have hmeas : MeasureTheory.AEStronglyMeasurable
      (fun x => (data.g i x * data.g l x) * starRingEnd ℂ (data.g j x * data.g k x)) μ :=
    ((data.hg_mem i).aestronglyMeasurable.mul (data.hg_mem l).aestronglyMeasurable).mul
      (Complex.continuous_conj.comp_aestronglyMeasurable
        ((data.hg_mem j).aestronglyMeasurable.mul (data.hg_mem k).aestronglyMeasurable))
  refine hdom.mono' hmeas (Filter.Eventually.of_forall fun x => ?_)
  rw [norm_mul, RCLike.norm_conj]
  nlinarith [sq_nonneg (‖data.g i x * data.g l x‖ - ‖data.g j x * data.g k x‖)]

lemma SphericalGramData.G_eq_integral_re {ι α X : Type*} [Fintype ι] [Fintype α]
    [MeasurableSpace X] {μ : MeasureTheory.Measure X}
    (data : SphericalGramData ι α X μ) (i j k l : ι) :
    data.G i j k l =
      ∫ x, ((data.g i x * data.g l x) * starRingEnd ℂ (data.g j x * data.g k x)).re ∂μ := by
  unfold SphericalGramData.G
  rw [data.hG_integral i j k l]
  exact (Complex.reCLM.integral_comp_comm (data.integrable_quad i j k l)).symm

lemma SphericalGramData.G_symm_swap {ι α X : Type*} [Fintype ι] [Fintype α]
    [MeasurableSpace X] {μ : MeasureTheory.Measure X}
    (data : SphericalGramData ι α X μ) (i j k l : ι) :
    data.G i j k l = data.G j i l k := by
  rw [data.G_eq_integral_re i j k l, data.G_eq_integral_re j i l k]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  have hconj :
      (data.g j x * data.g k x) * starRingEnd ℂ (data.g i x * data.g l x) =
        starRingEnd ℂ ((data.g i x * data.g l x) * starRingEnd ℂ (data.g j x * data.g k x)) := by
    symm
    rw [map_mul, Complex.conj_conj, mul_comm]
  rw [hconj, Complex.conj_re]

lemma SphericalGramData.G_eq_zero_of_not_adm {ι α X : Type*} [Fintype ι] [Fintype α]
    [MeasurableSpace X] {μ : MeasureTheory.Measure X}
    (data : SphericalGramData ι α X μ) {i j k l : ι}
    (hnot : ¬ AdmissibleQuad data.b data.B i j k l) :
    data.G i j k l = 0 := by
  unfold SphericalGramData.G
  refine Finset.sum_eq_zero fun r _ => ?_
  by_contra hne
  obtain ⟨v, _, h1, h2, h3, h4, _, h6, _, _⟩ := data.hrow_cond r i j k l hne
  exact hnot ⟨data.h r, v, h1, h2, h3, h4, h6⟩

lemma SphericalGramData.radial_symm_eq_integral {ι α X : Type*} [Fintype ι] [Fintype α]
    [MeasurableSpace X] {μ : MeasureTheory.Measure X}
    (data : SphericalGramData ι α X μ) {q : ι → ℝ} (hq : q ∈ simplexSet ι)
    (Φ : ι → ι → ℝ) :
    ∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι,
        Real.sqrt (q i * q j * q k * q l) * data.G i j k l * Φ i l * Φ j k =
      ∫ x, ‖∑ i : ι, ∑ l : ι,
        ((Real.sqrt (q i * q l) * Φ i l : ℝ) : ℂ) * (data.g i x * data.g l x)‖ ^ (2 : ℕ) ∂μ := by
  let c : ι → ι → ℝ := fun i l => Real.sqrt (q i * q l) * Φ i l
  have hcoeff : ∀ i j k l : ι,
      Real.sqrt (q i * q j * q k * q l) * Φ i l * Φ j k = c i l * c j k := by
    intro i j k l
    have hq_mul : q i * q j * q k * q l = (q i * q l) * (q j * q k) := by ring
    rw [hq_mul, Real.sqrt_mul (mul_nonneg (hq.1 i) (hq.1 l))]
    dsimp only [c]; ring
  have hint_re : ∀ i j k l : ι,
      MeasureTheory.Integrable
        (fun x => c i l * c j k *
          ((data.g i x * data.g l x) * starRingEnd ℂ (data.g j x * data.g k x)).re) μ := by
    intro i j k l
    exact (Complex.reCLM.integrable_comp (data.integrable_quad i j k l)).const_mul (c i l * c j k)
  have h1 :
      ∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι,
        Real.sqrt (q i * q j * q k * q l) * data.G i j k l * Φ i l * Φ j k =
      ∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι,
        ∫ x, c i l * c j k *
          ((data.g i x * data.g l x) * starRingEnd ℂ (data.g j x * data.g k x)).re ∂μ := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [data.G_eq_integral_re i j k l]
    have hmul : Real.sqrt (q i * q j * q k * q l) *
        (∫ x, ((data.g i x * data.g l x) * starRingEnd ℂ (data.g j x * data.g k x)).re ∂μ) *
        Φ i l * Φ j k =
        (c i l * c j k) *
        (∫ x, ((data.g i x * data.g l x) * starRingEnd ℂ (data.g j x * data.g k x)).re ∂μ) := by
      rw [← hcoeff i j k l]; ring
    rw [hmul, ← MeasureTheory.integral_const_mul]
  have hint_l : ∀ i j k : ι, MeasureTheory.Integrable
      (fun x => ∑ l : ι, c i l * c j k *
        ((data.g i x * data.g l x) * starRingEnd ℂ (data.g j x * data.g k x)).re) μ :=
    fun i j k => integrable_finset_sum_real Finset.univ _ (fun l _ => hint_re i j k l)
  have hint_kl : ∀ i j : ι, MeasureTheory.Integrable
      (fun x => ∑ k : ι, ∑ l : ι, c i l * c j k *
        ((data.g i x * data.g l x) * starRingEnd ℂ (data.g j x * data.g k x)).re) μ :=
    fun i j => integrable_finset_sum_real Finset.univ _ (fun k _ => hint_l i j k)
  have hint_jkl : ∀ i : ι, MeasureTheory.Integrable
      (fun x => ∑ j : ι, ∑ k : ι, ∑ l : ι, c i l * c j k *
        ((data.g i x * data.g l x) * starRingEnd ℂ (data.g j x * data.g k x)).re) μ :=
    fun i => integrable_finset_sum_real Finset.univ _ (fun j _ => hint_kl i j)
  have h2 :
      ∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι,
        ∫ x, c i l * c j k *
          ((data.g i x * data.g l x) * starRingEnd ℂ (data.g j x * data.g k x)).re ∂μ =
      ∫ x, ∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι,
        c i l * c j k *
          ((data.g i x * data.g l x) * starRingEnd ℂ (data.g j x * data.g k x)).re ∂μ := by
    rw [integral_finset_sum_real Finset.univ _ (fun i _ => hint_jkl i)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finset_sum_real Finset.univ _ (fun j _ => hint_kl i j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finset_sum_real Finset.univ _ (fun k _ => hint_l i j k)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_finset_sum_real Finset.univ _ (fun l _ => hint_re i j k l)]
  rw [h1, h2]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  set z : ℂ := ∑ i : ι, ∑ l : ι, ((c i l : ℝ) : ℂ) * (data.g i x * data.g l x)
  have hz_norm : (z * starRingEnd ℂ z).re = ‖z‖ ^ (2 : ℕ) := by
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  change (∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι,
      c i l * c j k * ((data.g i x * data.g l x) * starRingEnd ℂ (data.g j x * data.g k x)).re) =
    ‖z‖ ^ (2 : ℕ)
  rw [← hz_norm]
  have hz_exp : z * starRingEnd ℂ z =
      ∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι,
        ((c i l * c j k : ℝ) : ℂ) *
          ((data.g i x * data.g l x) * starRingEnd ℂ (data.g j x * data.g k x)) := by
    have hconj_z : starRingEnd ℂ z =
        ∑ j : ι, ∑ k : ι, ((c j k : ℝ) : ℂ) * starRingEnd ℂ (data.g j x * data.g k x) := by
      simp only [z, map_sum, map_mul, Complex.conj_ofReal]
    rw [hconj_z]
    dsimp only [z]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    have hstep :
        (∑ l : ι, ((c i l : ℝ) : ℂ) * (data.g i x * data.g l x) *
          ∑ j : ι, ∑ k : ι, ((c j k : ℝ) : ℂ) * starRingEnd ℂ (data.g j x * data.g k x)) =
        ∑ l : ι, ∑ j : ι, ∑ k : ι,
          ((c i l * c j k : ℝ) : ℂ) *
            ((data.g i x * data.g l x) * starRingEnd ℂ (data.g j x * data.g k x)) := by
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      push_cast; ring
    rw [hstep, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
  rw [hz_exp]
  simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]

lemma admissibleQuad_symm_jk {ι : Type*} (b : ι → Vec3) (B : ℝ) (i j k l : ι) :
    AdmissibleQuad b B i j k l ↔ AdmissibleQuad b B i k j l := by
  constructor
  · rintro ⟨h, v, h1, h2, h3, h4, h5⟩
    exact ⟨v, h, h3, h4, h1, h2, by rwa [cdot3_comm]⟩
  · rintro ⟨h, v, h1, h2, h3, h4, h5⟩
    exact ⟨v, h, h3, h4, h1, h2, by rwa [cdot3_comm]⟩

open scoped Classical in
lemma sum_admQuad_le_two_admLong {ι : Type*} [Fintype ι] (b : ι → Vec3) (B : ℝ)
    (f : ι → ι → ι → ι → ℝ)
    (hf_nn : ∀ i j k l : ι, 0 ≤ f i j k l)
    (hf_symm : ∀ i j k l : ι, f i j k l = f i k j l) :
    ∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι,
        (if AdmissibleQuad b B i j k l then f i j k l else 0) ≤
      2 * ∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι,
        (if AdmissibleLong b B i j k l then f i j k l else 0) := by
  have hpt : ∀ i j k l : ι,
      (if AdmissibleQuad b B i j k l then f i j k l else 0) ≤
      (if AdmissibleLong b B i j k l then f i j k l else 0) +
      (if AdmissibleLong b B i k j l then f i k j l else 0) := by
    intro i j k l
    by_cases hadm : AdmissibleQuad b B i j k l
    · simp only [hadm, ↓reduceIte]
      have hadm' : AdmissibleQuad b B i k j l := (admissibleQuad_symm_jk b B i j k l).mp hadm
      rcases le_total
          (max (cnorm3 (b i - b k)) (cnorm3 (b j - b l)))
          (max (cnorm3 (b i - b j)) (cnorm3 (b k - b l))) with hle | hle
      · have hL : AdmissibleLong b B i j k l := ⟨hadm, hle⟩
        simp only [hL, ↓reduceIte]
        have hnn : 0 ≤ (if AdmissibleLong b B i k j l then f i k j l else 0) := by
          split_ifs
          · exact hf_nn _ _ _ _
          · exact le_rfl
        linarith
      · have hL' : AdmissibleLong b B i k j l := ⟨hadm', hle⟩
        simp only [hL', ↓reduceIte, ← hf_symm i j k l]
        have hnn : 0 ≤ (if AdmissibleLong b B i j k l then f i j k l else 0) := by
          split_ifs
          · exact hf_nn _ _ _ _
          · exact le_rfl
        linarith
    · simp only [hadm, ↓reduceIte]
      have h1 : 0 ≤ (if AdmissibleLong b B i j k l then f i j k l else 0) := by
        split_ifs
        · exact hf_nn _ _ _ _
        · exact le_rfl
      have h2 : 0 ≤ (if AdmissibleLong b B i k j l then f i k j l else 0) := by
        split_ifs
        · exact hf_nn _ _ _ _
        · exact le_rfl
      linarith
  have hsum :
      (∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι,
        if AdmissibleQuad b B i j k l then f i j k l else 0) ≤
      ∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι,
        ((if AdmissibleLong b B i j k l then f i j k l else 0) +
         (if AdmissibleLong b B i k j l then f i k j l else 0)) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => hpt i j k l
  have hswap :
      (∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι,
        if AdmissibleLong b B i k j l then f i k j l else 0) =
      (∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι,
        if AdmissibleLong b B i j k l then f i j k l else 0) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    exact Finset.sum_comm
  simp_rw [Finset.sum_add_distrib] at hsum
  rw [hswap] at hsum
  linarith

lemma SphericalGramData.tildeK_kernel_bound {ι α X : Type*} [Fintype ι] [Fintype α]
    [MeasurableSpace X] {μ : MeasureTheory.Measure X}
    (data : SphericalGramData ι α X μ) (_hN_ge : 4 * data.B ≤ data.N)
    {q : ι → ℝ} (i j k l : ι) (hlong : AdmissibleLong data.b data.B i j k l) :
    let x := centered data.b q
    let T : ι → ι → ι → ι → ℝ := fun i' j' k' l' =>
      ∑ r : α, data.a r i' j' * data.a r k' l' * sdot (x i') (refl3 (data.h r) (x l'))
    let Ktilde : ℝ := T i j k l + T i k j l +
      2 * data.G i j k l * (phiVal (centroid data.b q) ((1 / 2 : ℝ) • (data.b i + data.b l))) ^ 2
    |Ktilde| ≤
      35 * data.B *
        ((if max (cnorm3 (data.b i - data.b k)) (cnorm3 (data.b j - data.b l)) ≤ 4 * data.B
          then (1 : ℝ) else 0) +
          1 / (1 + max (cnorm3 (data.b i - data.b j)) (cnorm3 (data.b k - data.b l)))) *
        cnorm3 (x i) * cnorm3 (x l) := by
  dsimp only
  set x := centered data.b q
  set c := centroid data.b q
  set M := (1 / 2 : ℝ) • (data.b i + data.b l)
  set d := data.b i - data.b j
  set R := max (cnorm3 (data.b i - data.b j)) (cnorm3 (data.b k - data.b l))
  set r := max (cnorm3 (data.b i - data.b k)) (cnorm3 (data.b j - data.b l))
  set T : ι → ι → ι → ι → ℝ := fun i' j' k' l' =>
    ∑ r' : α, data.a r' i' j' * data.a r' k' l' * sdot (x i') (refl3 (data.h r') (x l'))
  set Ktilde : ℝ := T i j k l + T i k j l + 2 * data.G i j k l * (phiVal c M) ^ 2
  have hM_ge : data.N / 2 ≤ snorm M := by
    have hdist : snorm (data.b i - data.b l) ≤ 2 * data.ρ₀ * data.N := by
      have hsub : data.b i - data.b l =
          (data.b i - data.N • e3Vec) - (data.b l - data.N • e3Vec) := by ext ν; simp
      have htri : snorm (data.b i - data.b l) ≤
          snorm (data.b i - data.N • e3Vec) + snorm (data.b l - data.N • e3Vec) := by
        rw [hsub]; exact snorm_sub_le_add _ _
      have hi : snorm (data.b i - data.N • e3Vec) ≤ data.ρ₀ * data.N := data.hb_cap i
      have hl : snorm (data.b l - data.N • e3Vec) ≤ data.ρ₀ * data.N := data.hb_cap l
      linarith
    exact spherical_midpoint_norm_ge (data.b i) (data.b l) data.N data.ρ₀
      data.hN_pos.le data.hρ0_pos.le data.hρ0_le (data.hb_sphere i) (data.hb_sphere l) hdist
  have hM_pos : 0 < snorm M := by linarith [data.hN_pos]
  have hphi_prod : (phiVal c M) ^ 2 =
      sdot (x i) ((snorm M)⁻¹ • M) * sdot (x l) ((snorm M)⁻¹ • M) :=
    (spherical_chord_prod_eq_phi_sq (data.b i) (data.b l) c data.N
      (data.hb_sphere i) (data.hb_sphere l)).symm
  have hR_nn : 0 ≤ R := le_trans (cnorm3_nonneg _) (le_max_left _ _)
  by_cases hr_le : r ≤ 4 * data.B
  · simp only [hr_le, ↓reduceIte]
    have hT1 : |T i j k l| ≤ snorm (x i) * snorm (x l) := by
      dsimp only [T]
      calc |∑ idx : α, data.a idx i j * data.a idx k l * sdot (x i) (refl3 (data.h idx) (x l))|
          ≤ ∑ idx : α, |data.a idx i j * data.a idx k l * sdot (x i) (refl3 (data.h idx) (x l))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ idx : α, |data.a idx i j * data.a idx k l| * (snorm (x i) * snorm (x l)) := by
            refine Finset.sum_le_sum fun idx _ => ?_
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left
              (by simpa [snorm_refl3] using snorm_sdot_le (x i) (refl3 (data.h idx) (x l)))
              (abs_nonneg _)
        _ = (∑ idx : α, |data.a idx i j * data.a idx k l|) * (snorm (x i) * snorm (x l)) := by
            rw [← Finset.sum_mul]
        _ ≤ 1 * (snorm (x i) * snorm (x l)) :=
            mul_le_mul_of_nonneg_right (data.hsum_abs_a i j k l)
              (mul_nonneg (snorm_nonneg _) (snorm_nonneg _))
        _ = snorm (x i) * snorm (x l) := one_mul _
    have hT2 : |T i k j l| ≤ snorm (x i) * snorm (x l) := by
      dsimp only [T]
      calc |∑ idx : α, data.a idx i k * data.a idx j l * sdot (x i) (refl3 (data.h idx) (x l))|
          ≤ ∑ idx : α, |data.a idx i k * data.a idx j l * sdot (x i) (refl3 (data.h idx) (x l))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ idx : α, |data.a idx i k * data.a idx j l| * (snorm (x i) * snorm (x l)) := by
            refine Finset.sum_le_sum fun idx _ => ?_
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left
              (by simpa [snorm_refl3] using snorm_sdot_le (x i) (refl3 (data.h idx) (x l)))
              (abs_nonneg _)
        _ = (∑ idx : α, |data.a idx i k * data.a idx j l|) * (snorm (x i) * snorm (x l)) := by
            rw [← Finset.sum_mul]
        _ ≤ 1 * (snorm (x i) * snorm (x l)) :=
            mul_le_mul_of_nonneg_right (data.hsum_abs_a i k j l)
              (mul_nonneg (snorm_nonneg _) (snorm_nonneg _))
        _ = snorm (x i) * snorm (x l) := one_mul _
    have hT3 : |2 * data.G i j k l * (phiVal c M) ^ 2| ≤ 2 * (snorm (x i) * snorm (x l)) := by
      rw [hphi_prod, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_mul]
      have hMu : snorm ((snorm M)⁻¹ • M) = 1 := snorm_unit hM_pos
      have hxi : |sdot (x i) ((snorm M)⁻¹ • M)| ≤ snorm (x i) := by
        simpa [hMu] using snorm_sdot_le (x i) ((snorm M)⁻¹ • M)
      have hxl : |sdot (x l) ((snorm M)⁻¹ • M)| ≤ snorm (x l) := by
        simpa [hMu] using snorm_sdot_le (x l) ((snorm M)⁻¹ • M)
      have hprod : |sdot (x i) ((snorm M)⁻¹ • M)| * |sdot (x l) ((snorm M)⁻¹ • M)| ≤
          snorm (x i) * snorm (x l) :=
        mul_le_mul hxi hxl (abs_nonneg _) (snorm_nonneg _)
      have hG1 : |data.G i j k l| ≤ 1 := data.G_abs_le_one i j k l
      have h2G : 2 * |data.G i j k l| ≤ 2 := by linarith
      exact mul_le_mul h2G hprod (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by norm_num)
    have hK_le4 : |Ktilde| ≤ 4 * (snorm (x i) * snorm (x l)) := by
      dsimp only [Ktilde]
      have h1 := abs_add_le (T i j k l + T i k j l) (2 * data.G i j k l * (phiVal c M) ^ 2)
      have h2 := abs_add_le (T i j k l) (T i k j l)
      linarith
    have h1R_nn : 0 ≤ 1 / (1 + R) := div_nonneg (by norm_num) (by linarith)
    have hcoeff : (4 : ℝ) ≤ 35 * data.B * (1 + 1 / (1 + R)) := by nlinarith [data.hB]
    have hstep := mul_le_mul_of_nonneg_right hcoeff
      (mul_nonneg (snorm_nonneg (x i)) (snorm_nonneg (x l)))
    rw [← snorm_eq_cnorm3 (x i), ← snorm_eq_cnorm3 (x l)]
    linarith
  · simp only [hr_le, ↓reduceIte, zero_add]
    have hr_gt : 4 * data.B < r := lt_of_not_ge hr_le
    have hR_ge : r ≤ R := hlong.2
    have hd_ge : R - 2 * data.B ≤ snorm d := by
      rcases hlong.1 with ⟨h0, _, hh1, hh2, _, _, _⟩
      have hdd' : snorm (data.b k - data.b l) ≤ snorm d + 2 * data.B := by
        have heq : data.b k - data.b l =
            d + (-(h0 - (data.b k - data.b l)) + (h0 - d)) := by dsimp [d]; abel
        rw [heq]
        have t1 := snorm_add_le d (-(h0 - (data.b k - data.b l)) + (h0 - d))
        have t2 := snorm_add_le (-(h0 - (data.b k - data.b l))) (h0 - d)
        rw [snorm_neg] at t2
        have h1' : snorm (h0 - d) ≤ data.B := hh1
        have h2' : snorm (h0 - (data.b k - data.b l)) ≤ data.B := hh2
        linarith
      have hmax : R ≤ snorm d + 2 * data.B := by
        dsimp only [R]
        rw [← snorm_eq_cnorm3, ← snorm_eq_cnorm3]
        exact max_le (by linarith [data.hB]) hdd'
      linarith
    have hd_le : snorm d ≤ data.N / 2 := by
      have hsub : d = (data.b i - data.N • e3Vec) - (data.b j - data.N • e3Vec) := by
        dsimp [d]; ext ν; simp
      have htri : snorm d ≤ snorm (data.b i - data.N • e3Vec) + snorm (data.b j - data.N • e3Vec) := by
        rw [hsub]; exact snorm_sub_le_add _ _
      have hi : snorm (data.b i - data.N • e3Vec) ≤ data.ρ₀ * data.N := data.hb_cap i
      have hj : snorm (data.b j - data.N • e3Vec) ≤ data.ρ₀ * data.N := data.hb_cap j
      nlinarith [data.hρ0_le, data.hN_pos]
    have hd_gt2B : 2 * data.B < snorm d := by linarith
    have hd_pos : 0 < snorm d := by linarith [data.hB]
    -- Split Ktilde using `G i j k l = G i k j l`:
    set M_hat := (snorm M)⁻¹ • M
    set E1 : ℝ := ∑ idx : α, data.a idx i j * data.a idx k l *
      sdot (x i) (refl3 (data.h idx) (x l) - refl3 d (x l))
    set E2 : ℝ := ∑ idx : α, data.a idx i k * data.a idx j l *
      sdot (x i) (refl3 (data.h idx) (x l) + refl3 d (x l) + (2 * sdot M_hat (x l)) • M_hat)
    have hK_split : Ktilde = E1 + E2 := by
      have hE1 : E1 = T i j k l - data.G i j k l * sdot (x i) (refl3 d (x l)) := by
        dsimp only [E1, T, SphericalGramData.G]
        simp_rw [sdot_sub_right, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      have hE2 : E2 = T i k j l + data.G i k j l * sdot (x i) (refl3 d (x l)) +
          2 * data.G i k j l * (phiVal c M) ^ 2 := by
        dsimp only [E2, T, SphericalGramData.G]
        have hterm : ∀ idx : α,
            data.a idx i k * data.a idx j l *
              sdot (x i) (refl3 (data.h idx) (x l) + refl3 d (x l) + (2 * sdot M_hat (x l)) • M_hat) =
            data.a idx i k * data.a idx j l * sdot (x i) (refl3 (data.h idx) (x l)) +
            data.a idx i k * data.a idx j l * sdot (x i) (refl3 d (x l)) +
            data.a idx i k * data.a idx j l * (2 * (phiVal c M) ^ 2) := by
          intro idx
          rw [sdot_add_right, sdot_add_right, sdot_smul_right, hphi_prod]
          dsimp only [M_hat]
          rw [sdot_comm ((snorm M)⁻¹ • M) (x l)]
          ring
        simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul]
        ring
      rw [hE1, hE2, ← data.G_symm_jk i j k l]
      dsimp only [Ktilde]
      ring
    have hE1_le : |E1| ≤ (2 * data.B / snorm d) * snorm (x i) * snorm (x l) := by
      dsimp only [E1]
      calc |∑ idx : α, data.a idx i j * data.a idx k l *
              sdot (x i) (refl3 (data.h idx) (x l) - refl3 d (x l))|
          ≤ ∑ idx : α, |data.a idx i j * data.a idx k l *
              sdot (x i) (refl3 (data.h idx) (x l) - refl3 d (x l))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ idx : α, |data.a idx i j * data.a idx k l| *
              ((2 * data.B / snorm d) * snorm (x i) * snorm (x l)) := by
            refine Finset.sum_le_sum fun idx _ => ?_
            by_cases hne : data.a idx i j * data.a idx k l = 0
            · simp [hne]
            · rw [abs_mul]
              obtain ⟨_, _, hh1, _, _, _, _, _, _, _⟩ := data.hrow_cond idx i j k l hne
              have hh_pos : 0 < snorm (data.h idx) := by
                have htri := abs_snorm_sub_le (data.h idx) d
                have hge := (abs_le.mp htri).1
                have hh1' : snorm (data.h idx - d) ≤ data.B := hh1
                linarith
              have hbnd := reflection_diff_bilinear_bound (data.h idx) d (x i) (x l) data.B
                hd_pos hh_pos hh1
              exact mul_le_mul_of_nonneg_left hbnd (abs_nonneg _)
        _ = (∑ idx : α, |data.a idx i j * data.a idx k l|) *
              ((2 * data.B / snorm d) * snorm (x i) * snorm (x l)) := by rw [← Finset.sum_mul]
        _ ≤ 1 * ((2 * data.B / snorm d) * snorm (x i) * snorm (x l)) :=
            mul_le_mul_of_nonneg_right (data.hsum_abs_a i j k l)
              (mul_nonneg (mul_nonneg (div_nonneg (by linarith [data.hB]) hd_pos.le)
                (snorm_nonneg _)) (snorm_nonneg _))
        _ = (2 * data.B / snorm d) * snorm (x i) * snorm (x l) := one_mul _
    have hE2_le : |E2| ≤ ((19 / 2 : ℝ) * data.B / snorm d) * snorm (x i) * snorm (x l) := by
      dsimp only [E2]
      calc |∑ idx : α, data.a idx i k * data.a idx j l *
              sdot (x i) (refl3 (data.h idx) (x l) + refl3 d (x l) + (2 * sdot M_hat (x l)) • M_hat)|
          ≤ ∑ idx : α, |data.a idx i k * data.a idx j l *
              sdot (x i) (refl3 (data.h idx) (x l) + refl3 d (x l) + (2 * sdot M_hat (x l)) • M_hat)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ idx : α, |data.a idx i k * data.a idx j l| *
              (((19 / 2 : ℝ) * data.B / snorm d) * snorm (x i) * snorm (x l)) := by
            refine Finset.sum_le_sum fun idx _ => ?_
            by_cases hne : data.a idx i k * data.a idx j l = 0
            · simp [hne]
            · rw [abs_mul]
              obtain ⟨h', m', hv1, hv2, hh1, _, hmM, hvh, hmv, hmh⟩ :=
                data.hrow_cond idx i k j l hne
              have hv_ge : r - data.B ≤ snorm (data.h idx) := by
                have h1 : snorm (data.b i - data.b k) - data.B ≤ snorm (data.h idx) := by
                  have := (abs_le.mp (abs_snorm_sub_le (data.h idx) (data.b i - data.b k))).1
                  have hv1' : snorm (data.h idx - (data.b i - data.b k)) ≤ data.B := hv1
                  linarith
                have h2 : snorm (data.b j - data.b l) - data.B ≤ snorm (data.h idx) := by
                  have := (abs_le.mp (abs_snorm_sub_le (data.h idx) (data.b j - data.b l))).1
                  have hv2' : snorm (data.h idx - (data.b j - data.b l)) ≤ data.B := hv2
                  linarith
                have hmax : r ≤ snorm (data.h idx) + data.B := by
                  dsimp only [r]
                  rw [← snorm_eq_cnorm3, ← snorm_eq_cnorm3]
                  exact max_le (by linarith) (by linarith)
                linarith
              have hmM' : snorm (M - m') ≤ data.B / 2 := by
                rw [snorm_sub_comm]; exact hmM
              have hhv' : |sdot h' (data.h idx)| ≤ 2 * data.B := by
                rw [sdot_comm]; exact hvh
              have hbnd := thin_rectangle_E2_bound h' (data.h idx) d m' M (x i) (x l)
                r R data.N data.B data.hB hr_gt hR_ge hd_ge hd_le hM_ge hv_ge
                hh1 hmM' hhv' hmh hmv
              exact mul_le_mul_of_nonneg_left hbnd (abs_nonneg _)
        _ = (∑ idx : α, |data.a idx i k * data.a idx j l|) *
              (((19 / 2 : ℝ) * data.B / snorm d) * snorm (x i) * snorm (x l)) := by
            rw [← Finset.sum_mul]
        _ ≤ 1 * (((19 / 2 : ℝ) * data.B / snorm d) * snorm (x i) * snorm (x l)) :=
            mul_le_mul_of_nonneg_right (data.hsum_abs_a i k j l)
              (mul_nonneg (mul_nonneg (div_nonneg (by linarith [data.hB]) hd_pos.le)
                (snorm_nonneg _)) (snorm_nonneg _))
        _ = ((19 / 2 : ℝ) * data.B / snorm d) * snorm (x i) * snorm (x l) := one_mul _
    have h23 : |Ktilde| ≤ ((23 / 2 : ℝ) * data.B / snorm d) * snorm (x i) * snorm (x l) := by
      rw [hK_split]
      have htri := abs_add_le E1 E2
      have hsum : (2 * data.B / snorm d) * snorm (x i) * snorm (x l) +
          ((19 / 2 : ℝ) * data.B / snorm d) * snorm (x i) * snorm (x l) =
          ((23 / 2 : ℝ) * data.B / snorm d) * snorm (x i) * snorm (x l) := by ring
      linarith
    have h1R_pos : 0 < 1 + R := by linarith
    have hcoeff : (23 / 2 : ℝ) * data.B / snorm d ≤ 35 * data.B * (1 / (1 + R)) := by
      rw [show 35 * data.B * (1 / (1 + R)) = 35 * data.B / (1 + R) by ring]
      rw [div_le_div_iff₀ hd_pos h1R_pos]
      have h1R_le : 1 + R < (5 / 2 : ℝ) * snorm d := by linarith [data.hB]
      nlinarith [data.hB]
    have hstep := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcoeff (snorm_nonneg (x i))) (snorm_nonneg (x l))
    exact h23.trans hstep

/-- Helper 2A: Bound on `∑ r, ‖U_r - W_r‖²` via `projPerp3` and the 3D row condition. -/
lemma SphericalGramData.laplacian_UW_diff_bound {ι α X : Type*} [Fintype ι] [Fintype α]
    [MeasurableSpace X] {μ : MeasureTheory.Measure X}
    (data : SphericalGramData ι α X μ) {q : ι → ℝ} (hq : q ∈ simplexSet ι) :
    let x := centered data.b q
    let U : α → Vec3 := fun r ν =>
      ∑ i : ι, ∑ j : ι, Real.sqrt (q i * q j) * data.a r i j * projPerp3 (data.h r) (x i) ν
    let W : α → Vec3 := fun r ν =>
      ∑ k : ι, ∑ l : ι, Real.sqrt (q k * q l) * data.a r k l * projPerp3 (data.h r) (x l) ν
    ∑ r : α, snormSq (U r - W r) ≤
      data.B ^ 2 * ∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι,
        if AdmissibleQuad data.b data.B i j k l then Real.sqrt (q i * q j * q k * q l) else 0 := by
  dsimp only
  set x := centered data.b q
  let w : ι → ι → ι → ι → ℝ := fun i j k l => Real.sqrt (q i * q j * q k * q l)
  let U : α → Vec3 := fun r ν =>
    ∑ i : ι, ∑ j : ι, Real.sqrt (q i * q j) * data.a r i j * projPerp3 (data.h r) (x i) ν
  let W : α → Vec3 := fun r ν =>
    ∑ k : ι, ∑ l : ι, Real.sqrt (q k * q l) * data.a r k l * projPerp3 (data.h r) (x l) ν
  have hdiff_exp : ∀ r : α,
      snormSq (U r - W r) =
        ∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι,
          w i j k l * (data.a r i j * data.a r k l) *
            sdot (projPerp3 (data.h r) (data.b i - data.b j))
              (projPerp3 (data.h r) (data.b k - data.b l)) := by
    intro r
    have hUmW : ∀ ν : Fin 3,
        (U r - W r) ν =
          ∑ i : ι, ∑ j : ι, Real.sqrt (q i * q j) * data.a r i j *
            projPerp3 (data.h r) (data.b i - data.b j) ν := by
      intro ν
      dsimp only [Pi.sub_apply, U, W]
      simp_rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hlin : projPerp3 (data.h r) (x i) ν - projPerp3 (data.h r) (x j) ν =
          projPerp3 (data.h r) (data.b i - data.b j) ν := by
        unfold projPerp3
        split_ifs
        · simp
        · have hsub : x i - x j = data.b i - data.b j := by
            ext μ; simp [x, centered]
          rw [← hsub, sdot_sub_right]
          simp only [Pi.sub_apply]
          ring
      rw [← mul_sub, hlin]
    dsimp only [snormSq, sdot]
    have hsq_coord : ∀ ν : Fin 3,
        (U r - W r) ν * (U r - W r) ν =
          ∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι,
            w i j k l * (data.a r i j * data.a r k l) *
              (projPerp3 (data.h r) (data.b i - data.b j) ν *
                projPerp3 (data.h r) (data.b k - data.b l) ν) := by
      intro ν
      rw [hUmW ν, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      have hw : w i j k l = Real.sqrt (q i * q j) * Real.sqrt (q k * q l) := by
        dsimp only [w]
        rw [show q i * q j * q k * q l = (q i * q j) * (q k * q l) by ring,
          Real.sqrt_mul (mul_nonneg (hq.1 i) (hq.1 j))]
      rw [hw]; ring
    simp_rw [hsq_coord]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.mul_sum]
  change ∑ r : α, snormSq (U r - W r) ≤
    data.B ^ 2 * ∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι,
      if AdmissibleQuad data.b data.B i j k l then w i j k l else 0
  simp_rw [hdiff_exp]
  rw [Finset.sum_comm]
  have hcomm :
      (∑ i : ι, ∑ r : α, ∑ j : ι, ∑ k : ι, ∑ l : ι,
        w i j k l * (data.a r i j * data.a r k l) *
          sdot (projPerp3 (data.h r) (data.b i - data.b j))
            (projPerp3 (data.h r) (data.b k - data.b l))) =
      ∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι,
        w i j k l * ∑ r : α, (data.a r i j * data.a r k l) *
          sdot (projPerp3 (data.h r) (data.b i - data.b j))
            (projPerp3 (data.h r) (data.b k - data.b l)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => by ring
  rw [hcomm, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ => ?_
  by_cases hadm : AdmissibleQuad data.b data.B i j k l
  · simp only [hadm, ↓reduceIte]
    have hinner :
        ∑ r : α, (data.a r i j * data.a r k l) *
          sdot (projPerp3 (data.h r) (data.b i - data.b j))
            (projPerp3 (data.h r) (data.b k - data.b l)) ≤ data.B ^ 2 := by
      calc ∑ r : α, (data.a r i j * data.a r k l) *
            sdot (projPerp3 (data.h r) (data.b i - data.b j))
              (projPerp3 (data.h r) (data.b k - data.b l))
          ≤ ∑ r : α, |data.a r i j * data.a r k l| * data.B ^ 2 := by
            refine Finset.sum_le_sum fun r _ => ?_
            by_cases hne : data.a r i j * data.a r k l = 0
            · simp [hne]
            · obtain ⟨_, _, hh1, hh2, _, _, _, _, _, _⟩ := data.hrow_cond r i j k l hne
              have h1 : snorm (projPerp3 (data.h r) (data.b i - data.b j)) ≤ data.B := by
                rw [projPerp3_sub_self]
                exact (snorm_projPerp3_le _ _).trans (by rw [snorm_sub_comm]; exact hh1)
              have h2 : snorm (projPerp3 (data.h r) (data.b k - data.b l)) ≤ data.B := by
                rw [projPerp3_sub_self]
                exact (snorm_projPerp3_le _ _).trans (by rw [snorm_sub_comm]; exact hh2)
              have hdot : |sdot (projPerp3 (data.h r) (data.b i - data.b j))
                  (projPerp3 (data.h r) (data.b k - data.b l))| ≤ data.B ^ 2 := by
                have hcs := snorm_sdot_le (projPerp3 (data.h r) (data.b i - data.b j))
                  (projPerp3 (data.h r) (data.b k - data.b l))
                have hmul := mul_le_mul h1 h2 (snorm_nonneg _) (by linarith [data.hB])
                nlinarith
              have hle := le_abs_self ((data.a r i j * data.a r k l) *
                sdot (projPerp3 (data.h r) (data.b i - data.b j))
                  (projPerp3 (data.h r) (data.b k - data.b l)))
              rw [abs_mul] at hle
              exact hle.trans (mul_le_mul_of_nonneg_left hdot (abs_nonneg _))
        _ = (∑ r : α, |data.a r i j * data.a r k l|) * data.B ^ 2 := by rw [← Finset.sum_mul]
        _ ≤ 1 * data.B ^ 2 := mul_le_mul_of_nonneg_right (data.hsum_abs_a i j k l) (sq_nonneg _)
        _ = data.B ^ 2 := one_mul _
    exact mul_le_mul_of_nonneg_left hinner (Real.sqrt_nonneg _) |> fun h => by
      have : data.B ^ 2 * w i j k l = w i j k l * data.B ^ 2 := mul_comm _ _
      linarith
  · simp only [hadm, ↓reduceIte, mul_zero]
    have hzero : ∀ r : α, data.a r i j * data.a r k l = 0 := by
      intro r; by_contra hne
      obtain ⟨v, _, h1, h2, h3, h4, _, h6, _, _⟩ := data.hrow_cond r i j k l hne
      exact hadm ⟨data.h r, v, h1, h2, h3, h4, h6⟩
    simp [hzero]

/-- Helper 2B: Bound on `(1/4) * ∑ w G ‖d - d'‖²` and `∑ w G (Φ(i,l) - Φ(j,k))²`. -/
lemma SphericalGramData.laplacian_diff_and_phi_bounds {ι α X : Type*} [Fintype ι] [Fintype α]
    [MeasurableSpace X] {μ : MeasureTheory.Measure X}
    (data : SphericalGramData ι α X μ) {q : ι → ℝ} (hq : q ∈ simplexSet ι) :
    let c := centroid data.b q
    let Φ : ι → ι → ℝ := fun i l => phiVal c ((1 / 2 : ℝ) • (data.b i + data.b l))
    ((1 / 4 : ℝ) * (∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι,
        Real.sqrt (q i * q j * q k * q l) * data.G i j k l *
          normSq3 (fun ν => data.b i ν - data.b j ν - data.b k ν + data.b l ν)) ≤
      data.B ^ 2 * ∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι,
        if AdmissibleQuad data.b data.B i j k l then Real.sqrt (q i * q j * q k * q l) else 0) ∧
    ((∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι,
        Real.sqrt (q i * q j * q k * q l) * data.G i j k l * (Φ i l - Φ j k) ^ 2) ≤
      4 * data.B ^ 2 * ∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι,
        if AdmissibleQuad data.b data.B i j k l then Real.sqrt (q i * q j * q k * q l) else 0) := by
  dsimp only
  set c := centroid data.b q
  let w : ι → ι → ι → ι → ℝ := fun i j k l => Real.sqrt (q i * q j * q k * q l)
  let Φ : ι → ι → ℝ := fun i l => phiVal c ((1 / 2 : ℝ) • (data.b i + data.b l))
  constructor
  · simp_rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => ?_
    by_cases hadm : AdmissibleQuad data.b data.B i j k l
    · simp only [hadm, ↓reduceIte]
      rcases hadm with ⟨h0, _, hh1, hh2, _, _, _⟩
      have hvec : (fun ν => data.b i ν - data.b j ν - data.b k ν + data.b l ν) =
          (h0 - (data.b k - data.b l)) - (h0 - (data.b i - data.b j)) := by
        ext ν; simp; ring
      have hnorm : snorm (fun ν => data.b i ν - data.b j ν - data.b k ν + data.b l ν) ≤
          2 * data.B := by
        rw [hvec]
        have htri := snorm_sub_le_add (h0 - (data.b k - data.b l)) (h0 - (data.b i - data.b j))
        have h1' : snorm (h0 - (data.b i - data.b j)) ≤ data.B := hh1
        have h2' : snorm (h0 - (data.b k - data.b l)) ≤ data.B := hh2
        linarith
      have hsq : normSq3 (fun ν => data.b i ν - data.b j ν - data.b k ν + data.b l ν) ≤
          4 * data.B ^ 2 := by
        rw [normSq3_eq_snormSq, ← sq_snorm]
        nlinarith [snorm_nonneg (fun ν => data.b i ν - data.b j ν - data.b k ν + data.b l ν),
          data.hB]
      have hG1 : data.G i j k l ≤ 1 := (abs_le.mp (data.G_abs_le_one i j k l)).2
      have hwnn : 0 ≤ w i j k l := Real.sqrt_nonneg _
      have hnn_sq : 0 ≤ normSq3 (fun ν => data.b i ν - data.b j ν - data.b k ν + data.b l ν) :=
        normSq3_nonneg _
      have hGsq : data.G i j k l *
          normSq3 (fun ν => data.b i ν - data.b j ν - data.b k ν + data.b l ν) ≤ 4 * data.B ^ 2 := by
        nlinarith
      have hmul := mul_le_mul_of_nonneg_left hGsq hwnn
      linarith
    · simp only [hadm, ↓reduceIte, data.G_eq_zero_of_not_adm hadm, mul_zero, zero_mul, le_rfl]
  · have hc_cap : snorm (c - data.N • e3Vec) ≤ data.ρ₀ * data.N := by
      have hid : ∑ i, q i * cnormSq3 (data.b i - c) =
          ∑ i, q i * cnormSq3 (data.b i - data.N • e3Vec) - cnormSq3 (c - data.N • e3Vec) :=
        centroid_variance_identity data.b q hq.2 (data.N • e3Vec)
      have hV_nn' : 0 ≤ ∑ i, q i * cnormSq3 (data.b i - c) :=
        Finset.sum_nonneg fun i _ => mul_nonneg (hq.1 i) (cnormSq3_nonneg _)
      have hsum_le : ∑ i, q i * cnormSq3 (data.b i - data.N • e3Vec) ≤ (data.ρ₀ * data.N) ^ 2 := by
        calc ∑ i, q i * cnormSq3 (data.b i - data.N • e3Vec)
            ≤ ∑ i, q i * (data.ρ₀ * data.N) ^ 2 := by
              refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hq.1 i)
              rw [← normSq3_eq_cnormSq3, ← norm3_sq]
              exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (data.hb_cap i) 2
          _ = (data.ρ₀ * data.N) ^ 2 := by rw [← Finset.sum_mul, hq.2, one_mul]
      have hcsq : snormSq (c - data.N • e3Vec) ≤ (data.ρ₀ * data.N) ^ 2 := by
        change cnormSq3 (c - data.N • e3Vec) ≤ (data.ρ₀ * data.N) ^ 2
        linarith
      calc snorm (c - data.N • e3Vec)
          ≤ Real.sqrt ((data.ρ₀ * data.N) ^ 2) := Real.sqrt_le_sqrt hcsq
        _ = data.ρ₀ * data.N := Real.sqrt_sq (mul_nonneg data.hρ0_pos.le data.hN_pos.le)
    simp_rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => ?_
    by_cases hadm : AdmissibleQuad data.b data.B i j k l
    · simp only [hadm, ↓reduceIte]
      set M1 := (1 / 2 : ℝ) • (data.b i + data.b l)
      set M2 := (1 / 2 : ℝ) • (data.b j + data.b k)
      have hM_dist : ∀ i' l' : ι, snorm (data.b i' - data.b l') ≤ 2 * data.ρ₀ * data.N := by
        intro i' l'
        have hsub : data.b i' - data.b l' =
            (data.b i' - data.N • e3Vec) - (data.b l' - data.N • e3Vec) := by ext ν; simp
        have htri := snorm_sub_le_add (data.b i' - data.N • e3Vec) (data.b l' - data.N • e3Vec)
        rw [← hsub] at htri
        have hi' : snorm (data.b i' - data.N • e3Vec) ≤ data.ρ₀ * data.N := data.hb_cap i'
        have hl' : snorm (data.b l' - data.N • e3Vec) ≤ data.ρ₀ * data.N := data.hb_cap l'
        linarith
      have hM1 : data.N / 2 ≤ snorm M1 :=
        spherical_midpoint_norm_ge (data.b i) (data.b l) data.N data.ρ₀
          data.hN_pos.le data.hρ0_pos.le data.hρ0_le
          (data.hb_sphere i) (data.hb_sphere l) (hM_dist i l)
      have hM2 : data.N / 2 ≤ snorm M2 :=
        spherical_midpoint_norm_ge (data.b j) (data.b k) data.N data.ρ₀
          data.hN_pos.le data.hρ0_pos.le data.hρ0_le
          (data.hb_sphere j) (data.hb_sphere k) (hM_dist j k)
      have hM12 : snorm (M1 - M2) ≤ data.B := by
        rcases hadm with ⟨h0, _, hh1, hh2, _, _, _⟩
        have hsub : M1 - M2 =
            (1 / 2 : ℝ) • ((h0 - (data.b k - data.b l)) - (h0 - (data.b i - data.b j))) := by
          ext ν; simp [M1, M2]; ring
        rw [hsub, snorm_smul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        have htri := snorm_sub_le_add (h0 - (data.b k - data.b l)) (h0 - (data.b i - data.b j))
        have h1' : snorm (h0 - (data.b i - data.b j)) ≤ data.B := hh1
        have h2' : snorm (h0 - (data.b k - data.b l)) ≤ data.B := hh2
        linarith
      have hmid_dist : snorm (c - (1 / 2 : ℝ) • (M1 + M2)) ≤ data.N / 2 := by
        have hsub : c - (1 / 2 : ℝ) • (M1 + M2) =
            (c - data.N • e3Vec) -
              (1 / 4 : ℝ) • (((data.b i - data.N • e3Vec) + (data.b l - data.N • e3Vec)) +
                ((data.b j - data.N • e3Vec) + (data.b k - data.N • e3Vec))) := by
          ext ν; simp [M1, M2]; ring
        rw [hsub]
        have htri := snorm_sub_le_add (c - data.N • e3Vec)
          ((1 / 4 : ℝ) • (((data.b i - data.N • e3Vec) + (data.b l - data.N • e3Vec)) +
            ((data.b j - data.N • e3Vec) + (data.b k - data.N • e3Vec))))
        rw [snorm_smul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)] at htri
        have ht1 := snorm_add_le
          ((data.b i - data.N • e3Vec) + (data.b l - data.N • e3Vec))
          ((data.b j - data.N • e3Vec) + (data.b k - data.N • e3Vec))
        have ht2 := snorm_add_le (data.b i - data.N • e3Vec) (data.b l - data.N • e3Vec)
        have ht3 := snorm_add_le (data.b j - data.N • e3Vec) (data.b k - data.N • e3Vec)
        have hi : snorm (data.b i - data.N • e3Vec) ≤ data.ρ₀ * data.N := data.hb_cap i
        have hj : snorm (data.b j - data.N • e3Vec) ≤ data.ρ₀ * data.N := data.hb_cap j
        have hk : snorm (data.b k - data.N • e3Vec) ≤ data.ρ₀ * data.N := data.hb_cap k
        have hl : snorm (data.b l - data.N • e3Vec) ≤ data.ρ₀ * data.N := data.hb_cap l
        nlinarith [data.hρ0_le, data.hN_pos]
      have hphi2B := spherical_phi_diff_le_two_B M1 M2 c data.N data.B
        data.hN_pos hM1 hM2 hM12 hmid_dist
      have hphisq : (Φ i l - Φ j k) ^ 2 ≤ 4 * data.B ^ 2 := by
        have h := pow_le_pow_left₀ (abs_nonneg _) hphi2B 2
        rw [sq_abs] at h
        linarith
      have hG1 : data.G i j k l ≤ 1 := (abs_le.mp (data.G_abs_le_one i j k l)).2
      have hwnn : 0 ≤ w i j k l := Real.sqrt_nonneg _
      have hGphi : data.G i j k l * (Φ i l - Φ j k) ^ 2 ≤ 4 * data.B ^ 2 := by
        nlinarith [sq_nonneg (Φ i l - Φ j k)]
      have hmul := mul_le_mul_of_nonneg_left hGphi hwnn
      linarith
    · simp only [hadm, ↓reduceIte, data.G_eq_zero_of_not_adm hadm, mul_zero, zero_mul, le_rfl]

/-- Helper 2C: Bound on `-∑ w Ktilde ≤ 490 * B * M² * V` via `tildeK_kernel_bound` and `slab_I2_bound`. -/
lemma SphericalGramData.laplacian_Ktilde_bound {ι α X : Type*} [Fintype ι] [Fintype α]
    [MeasurableSpace X] {μ : MeasureTheory.Measure X}
    (data : SphericalGramData ι α X μ) (hN_ge : 4 * data.B ≤ data.N)
    {q : ι → ℝ} (hq : q ∈ simplexSet ι) :
    let x := centered data.b q
    let Φ : ι → ι → ℝ := fun i l => phiVal (centroid data.b q) ((1 / 2 : ℝ) • (data.b i + data.b l))
    let T : ι → ι → ι → ι → ℝ := fun i j k l =>
      ∑ r : α, data.a r i j * data.a r k l * sdot (x i) (refl3 (data.h r) (x l))
    let Ktilde : ι → ι → ι → ι → ℝ := fun i j k l =>
      T i j k l + T i k j l + 2 * data.G i j k l * (Φ i l) ^ 2
    (-(∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι,
        Real.sqrt (q i * q j * q k * q l) * Ktilde i j k l)) ≤
      490 * data.B * data.M ^ 2 * variance3 data.b q := by
  dsimp only
  set x := centered data.b q
  let w : ι → ι → ι → ι → ℝ := fun i j k l => Real.sqrt (q i * q j * q k * q l)
  let Φ : ι → ι → ℝ := fun i l => phiVal (centroid data.b q) ((1 / 2 : ℝ) • (data.b i + data.b l))
  let T : ι → ι → ι → ι → ℝ := fun i j k l =>
    ∑ r : α, data.a r i j * data.a r k l * sdot (x i) (refl3 (data.h r) (x l))
  let Ktilde : ι → ι → ι → ι → ℝ := fun i j k l =>
    T i j k l + T i k j l + 2 * data.G i j k l * (Φ i l) ^ 2
  have hK_zero : ∀ i j k l : ι, ¬ AdmissibleQuad data.b data.B i j k l → Ktilde i j k l = 0 := by
    intro i j k l hnot
    have hnot' : ¬ AdmissibleQuad data.b data.B i k j l := by
      rwa [← admissibleQuad_symm_jk]
    have hT1 : T i j k l = 0 := by
      dsimp only [T]
      refine Finset.sum_eq_zero fun r _ => ?_
      have h0 : data.a r i j * data.a r k l = 0 := by
        by_contra hne
        obtain ⟨v, _, h1, h2, h3, h4, _, h6, _, _⟩ := data.hrow_cond r i j k l hne
        exact hnot ⟨data.h r, v, h1, h2, h3, h4, h6⟩
      rw [h0, zero_mul]
    have hT2 : T i k j l = 0 := by
      dsimp only [T]
      refine Finset.sum_eq_zero fun r _ => ?_
      have h0 : data.a r i k * data.a r j l = 0 := by
        by_contra hne
        obtain ⟨v, _, h1, h2, h3, h4, _, h6, _, _⟩ := data.hrow_cond r i k j l hne
        exact hnot' ⟨data.h r, v, h1, h2, h3, h4, h6⟩
      rw [h0, zero_mul]
    dsimp only [Ktilde]
    rw [hT1, hT2, data.G_eq_zero_of_not_adm hnot]
    ring
  have hK_symm : ∀ i j k l : ι, w i j k l * |Ktilde i j k l| = w i k j l * |Ktilde i k j l| := by
    intro i j k l
    have hw : w i j k l = w i k j l := by dsimp only [w]; congr 1; ring
    have hKt : Ktilde i j k l = Ktilde i k j l := by
      dsimp only [Ktilde]
      rw [data.G_symm_jk i j k l]
      ring
    rw [hw, hKt]
  have hle_abs :
      -(∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι, w i j k l * Ktilde i j k l) ≤
      ∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι,
        if AdmissibleQuad data.b data.B i j k l then w i j k l * |Ktilde i j k l| else 0 := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun l _ => ?_
    by_cases hadm : AdmissibleQuad data.b data.B i j k l
    · simp only [hadm, ↓reduceIte]
      have h1 : -Ktilde i j k l ≤ |Ktilde i j k l| := neg_le_abs _
      have hwnn : 0 ≤ w i j k l := Real.sqrt_nonneg _
      nlinarith
    · simp only [hadm, ↓reduceIte, hK_zero i j k l hadm, mul_zero, neg_zero, le_rfl]
  have h2 := sum_admQuad_le_two_admLong data.b data.B
    (fun i j k l => w i j k l * |Ktilde i j k l|)
    (fun _ _ _ _ => mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _))
    hK_symm
  have hI2 := slab_I2_bound data.b q data.N data.B data.M data.hN_pos data.hB data.hM
    hq.1 hq.2 data.hb_sphere data.hb_cap_quarter data.hpack
  dsimp only at hI2
  have hstep :
      (∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι,
        if AdmissibleLong data.b data.B i j k l then w i j k l * |Ktilde i j k l| else 0) ≤
      35 * data.B * (∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι,
        w i j k l *
          (if AdmissibleLong data.b data.B i j k l then
            ((if max (cnorm3 (data.b i - data.b k)) (cnorm3 (data.b j - data.b l)) ≤ 4 * data.B
              then (1 : ℝ) else 0) +
              1 / (1 + max (cnorm3 (data.b i - data.b j)) (cnorm3 (data.b k - data.b l))))
          else 0) * cnorm3 (x i) * cnorm3 (x l)) := by
    simp_rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => ?_
    by_cases hl : AdmissibleLong data.b data.B i j k l
    · simp only [hl, ↓reduceIte]
      have hkb := data.tildeK_kernel_bound hN_ge (q := q) i j k l hl
      dsimp only at hkb
      have hmul := mul_le_mul_of_nonneg_left hkb (Real.sqrt_nonneg (q i * q j * q k * q l))
      linarith
    · simp [hl]
  have hlong_bound := hstep.trans (mul_le_mul_of_nonneg_left hI2 (by linarith [data.hB]))
  have hV_eq : ∑ i : ι, q i * cnormSq3 (data.b i - fun ν => ∑ j, q j * data.b j ν) =
      variance3 data.b q := rfl
  rw [hV_eq] at hlong_bound
  linarith

/-- Part 2(1): Uniform fourth-form upper bound and 3D simplex Laplacian lower bound on `N Ω_{ρ₀}(e₃)`. -/
theorem spherical_gram_laplacian_lower_bound {ι α X : Type*} [Fintype ι] [Fintype α]
    [MeasurableSpace X] {μ : MeasureTheory.Measure X}
    (data : SphericalGramData ι α X μ) (hN_ge : 4 * data.B ≤ data.N) :
    (∀ q ∈ simplexSet ι,
      fourthForm data.G q ≤ 562 * data.B ^ 2 * data.M ^ 2 * (1 + variance3 data.b q)) ∧
    (∀ q ∈ simplexSet ι,
      laplacian3 data.b (fourthForm data.G) q ≥
        -(562 * data.B ^ 2 * data.M ^ 2 * (1 + variance3 data.b q) +
          8 * data.ρ₀ ^ 2 * data.D ^ 4 * variance3 data.b q)) := by
  have hsum_adm_le : ∀ q ∈ simplexSet ι,
      (∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι,
        if AdmissibleQuad data.b data.B i j k l
        then Real.sqrt (q i * q j * q k * q l) else 0) ≤
      12 * data.M ^ 2 * (2 + variance3 data.b q) := by
    intro q hq
    have hI1 := slab_I1_bound data.b q data.N data.B data.M data.hN_pos data.hB data.hM
      hq.1 hq.2 data.hb_sphere data.hb_cap_quarter data.hpack
    dsimp only at hI1
    have h2 := sum_admQuad_le_two_admLong data.b data.B
      (fun i j k l => Real.sqrt (q i * q j * q k * q l))
      (fun _ _ _ _ => Real.sqrt_nonneg _)
      (fun i j k l => by congr 1; ring)
    have hrew : (∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι,
        if AdmissibleLong data.b data.B i j k l then Real.sqrt (q i * q j * q k * q l) else 0) =
      ∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι,
        Real.sqrt (q i * q j * q k * q l) *
          (if AdmissibleLong data.b data.B i j k l then (1 : ℝ) else 0) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      split_ifs <;> ring
    rw [hrew] at h2
    have hV_eq : ∑ i : ι, q i * cnormSq3 (data.b i - fun ν => ∑ j, q j * data.b j ν) =
        variance3 data.b q := rfl
    rw [hV_eq] at hI1
    linarith
  refine ⟨fun q hq => ?_, fun q hq => ?_⟩
  · -- Upper bound on `fourthForm data.G q`
    have hle_adm : fourthForm data.G q ≤
        ∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι,
          if AdmissibleQuad data.b data.B i j k l
          then Real.sqrt (q i * q j * q k * q l) else 0 := by
      unfold fourthForm
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => ?_
      by_cases hadm : AdmissibleQuad data.b data.B i j k l
      · simp only [hadm, ↓reduceIte]
        have hG1 : data.G i j k l ≤ 1 := (abs_le.mp (data.G_abs_le_one i j k l)).2
        have hw : 0 ≤ Real.sqrt (q i * q j * q k * q l) := Real.sqrt_nonneg _
        nlinarith
      · simp only [hadm, ↓reduceIte, data.G_eq_zero_of_not_adm hadm, mul_zero, le_rfl]
    have hV_nn : 0 ≤ variance3 data.b q :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hq.1 i) (normSq3_nonneg _)
    have h1 := hle_adm.trans (hsum_adm_le q hq)
    have h2 : 12 * data.M ^ 2 * (2 + variance3 data.b q) ≤
        562 * data.M ^ 2 * (1 + variance3 data.b q) := by
      nlinarith [sq_nonneg data.M, hV_nn]
    have hB2 : 1 ≤ data.B ^ 2 := by nlinarith [data.hB]
    have h3 : 562 * data.M ^ 2 * (1 + variance3 data.b q) ≤
        562 * data.B ^ 2 * data.M ^ 2 * (1 + variance3 data.b q) := by
      have hnn : 0 ≤ 562 * data.M ^ 2 * (1 + variance3 data.b q) := by positivity
      nlinarith
    linarith
  · -- Lower bound on `laplacian3 data.b (fourthForm data.G) q`
    set c := centroid data.b q
    set x := centered data.b q
    set V := variance3 data.b q
    have hV_nn : 0 ≤ V := Finset.sum_nonneg fun i _ => mul_nonneg (hq.1 i) (normSq3_nonneg _)
    let w : ι → ι → ι → ι → ℝ := fun i j k l => Real.sqrt (q i * q j * q k * q l)
    let Φ : ι → ι → ℝ := fun i l => phiVal c ((1 / 2 : ℝ) • (data.b i + data.b l))
    let T : ι → ι → ι → ι → ℝ := fun i j k l =>
      ∑ r : α, data.a r i j * data.a r k l * sdot (x i) (refl3 (data.h r) (x l))
    let Ktilde : ι → ι → ι → ι → ℝ := fun i j k l =>
      T i j k l + T i k j l + 2 * data.G i j k l * (Φ i l) ^ 2
    let U : α → Vec3 := fun r ν =>
      ∑ i : ι, ∑ j : ι, Real.sqrt (q i * q j) * data.a r i j * projPerp3 (data.h r) (x i) ν
    let W : α → Vec3 := fun r ν =>
      ∑ k : ι, ∑ l : ι, Real.sqrt (q k * q l) * data.a r k l * projPerp3 (data.h r) (x l) ν
    have hswap_dot :
        (∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι, w i j k l * data.G i j k l * dot3 (x j) (x k)) =
        ∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι, w i j k l * data.G i j k l * dot3 (x i) (x l) := by
      calc (∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι, w i j k l * data.G i j k l * dot3 (x j) (x k))
          = ∑ p : ι × ι, ∑ s : ι × ι,
              w p.1 p.2 s.1 s.2 * data.G p.1 p.2 s.1 s.2 * dot3 (x p.2) (x s.1) := by
            simp [Fintype.sum_prod_type]
        _ = ∑ p : ι × ι, ∑ s : ι × ι,
              w p.2 p.1 s.2 s.1 * data.G p.2 p.1 s.2 s.1 * dot3 (x p.1) (x s.2) := by
            refine Fintype.sum_equiv (Equiv.prodComm ι ι) _ _ fun p => ?_
            refine Fintype.sum_equiv (Equiv.prodComm ι ι) _ _ fun s => ?_
            simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
        _ = ∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι,
              w i j k l * data.G i j k l * dot3 (x i) (x l) := by
            simp only [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
              Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
            have hw : w j i l k = w i j k l := by dsimp only [w]; congr 1; ring
            rw [hw, ← data.G_symm_swap i j k l]
    have hsplit1 :
        ∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι, w i j k l * data.G i j k l * dot3 (x i) (x l) =
          (∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι, w i j k l * T i j k l) +
          2 * ∑ r : α, sdot (U r) (W r) := by
      have hterm : ∀ i j k l : ι,
          w i j k l * data.G i j k l * dot3 (x i) (x l) =
            w i j k l * T i j k l +
            2 * ∑ r : α, (Real.sqrt (q i * q j) * data.a r i j) *
              (Real.sqrt (q k * q l) * data.a r k l) *
              sdot (projPerp3 (data.h r) (x i)) (projPerp3 (data.h r) (x l)) := by
        intro i j k l
        have hw : w i j k l = Real.sqrt (q i * q j) * Real.sqrt (q k * q l) := by
          dsimp only [w]
          rw [show q i * q j * q k * q l = (q i * q j) * (q k * q l) by ring,
            Real.sqrt_mul (mul_nonneg (hq.1 i) (hq.1 j))]
        dsimp only [T, SphericalGramData.G]
        rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        have hsp : dot3 (x i) (x l) = sdot (x i) (refl3 (data.h r) (x l)) +
            2 * sdot (projPerp3 (data.h r) (x i)) (projPerp3 (data.h r) (x l)) :=
          sdot_refl3_split (data.h r) (x i) (x l)
        rw [hsp, hw]
        ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 2
      have hUW : ∀ r : α,
          sdot (U r) (W r) =
            ∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι,
              (Real.sqrt (q i * q j) * data.a r i j) *
              (Real.sqrt (q k * q l) * data.a r k l) *
              sdot (projPerp3 (data.h r) (x i)) (projPerp3 (data.h r) (x l)) := by
        intro r
        dsimp only [sdot, U, W]
        have hcoord : ∀ ν : Fin 3,
            (∑ i : ι, ∑ j : ι, Real.sqrt (q i * q j) * data.a r i j * projPerp3 (data.h r) (x i) ν) *
            (∑ k : ι, ∑ l : ι, Real.sqrt (q k * q l) * data.a r k l * projPerp3 (data.h r) (x l) ν) =
            ∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι,
              (Real.sqrt (q i * q j) * data.a r i j) *
              (Real.sqrt (q k * q l) * data.a r k l) *
              (projPerp3 (data.h r) (x i) ν * projPerp3 (data.h r) (x l) ν) := by
          intro ν
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => by ring
        simp_rw [hcoord]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [← Finset.mul_sum]
      simp_rw [hUW]
      symm
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      exact Finset.sum_comm
    have hT_jk :
        (∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι, w i j k l * T i k j l) =
        ∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι, w i j k l * T i j k l := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
        Finset.sum_congr rfl fun l _ => ?_
      have hw : w i k j l = w i j k l := by dsimp only [w]; congr 1; ring
      rw [hw]
    have hpol_UW : ∀ r : α,
        4 * sdot (U r) (W r) = snormSq (U r + W r) - snormSq (U r - W r) := by
      intro r
      rw [snormSq_add, snormSq_sub]; ring
    have hphi_symm :
        2 * ∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι, w i j k l * data.G i j k l * (Φ i l) ^ 2 =
          2 * (∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι, w i j k l * data.G i j k l * Φ i l * Φ j k) +
          ∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι,
            w i j k l * data.G i j k l * (Φ i l - Φ j k) ^ 2 := by
      have hswap_phi :
          (∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι, w i j k l * data.G i j k l * (Φ j k) ^ 2) =
          ∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι, w i j k l * data.G i j k l * (Φ i l) ^ 2 := by
        calc (∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι, w i j k l * data.G i j k l * (Φ j k) ^ 2)
            = ∑ p : ι × ι, ∑ s : ι × ι,
                w p.1 p.2 s.1 s.2 * data.G p.1 p.2 s.1 s.2 * (Φ p.2 s.1) ^ 2 := by
              simp [Fintype.sum_prod_type]
          _ = ∑ p : ι × ι, ∑ s : ι × ι,
                w p.2 p.1 s.2 s.1 * data.G p.2 p.1 s.2 s.1 * (Φ p.1 s.2) ^ 2 := by
              refine Fintype.sum_equiv (Equiv.prodComm ι ι) _ _ fun p => ?_
              refine Fintype.sum_equiv (Equiv.prodComm ι ι) _ _ fun s => ?_
              simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
          _ = ∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι,
                w i j k l * data.G i j k l * (Φ i l) ^ 2 := by
              simp [Fintype.sum_prod_type]
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
                Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
              have hw : w j i l k = w i j k l := by dsimp only [w]; congr 1; ring
              rw [hw, ← data.G_symm_swap i j k l]
      have hadd :
          (∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι, w i j k l * data.G i j k l * (Φ i l) ^ 2) +
          (∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι, w i j k l * data.G i j k l * (Φ j k) ^ 2) =
          2 * (∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι, w i j k l * data.G i j k l * Φ i l * Φ j k) +
          ∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι,
            w i j k l * data.G i j k l * (Φ i l - Φ j k) ^ 2 := by
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
      linarith
    have hlap_eq :
        laplacian3 data.b (fourthForm data.G) q =
          (∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι, w i j k l * Ktilde i j k l)
          - 2 * (∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι, w i j k l * data.G i j k l * Φ i l * Φ j k)
          - (∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι, w i j k l * data.G i j k l * (Φ i l - Φ j k) ^ 2)
          + (∑ r : α, snormSq (U r + W r))
          - (∑ r : α, snormSq (U r - W r))
          - (1 / 4 : ℝ) * (∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι,
              w i j k l * data.G i j k l * normSq3 (fun ν => data.b i ν - data.b j ν - data.b k ν + data.b l ν)) := by
      rw [laplacian3_fourth_form data.b data.G hq]
      have hL1 :
          (∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι,
            w i j k l * data.G i j k l *
              (dot3 (x i) (x l) + dot3 (x j) (x k) -
                (1 / 4 : ℝ) * normSq3 (fun ν => data.b i ν - data.b j ν - data.b k ν + data.b l ν))) =
          (∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι, w i j k l * data.G i j k l * dot3 (x i) (x l)) +
          (∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι, w i j k l * data.G i j k l * dot3 (x j) (x k)) -
          (1 / 4 : ℝ) * (∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι,
            w i j k l * data.G i j k l * normSq3 (fun ν => data.b i ν - data.b j ν - data.b k ν + data.b l ν)) := by
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
      have hK_sum :
          (∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι, w i j k l * Ktilde i j k l) =
            (∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι, w i j k l * T i j k l) +
            (∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι, w i j k l * T i k j l) +
            2 * ∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι, w i j k l * data.G i j k l * (Φ i l) ^ 2 := by
        dsimp only [Ktilde]
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
      have hUW_sum :
          4 * ∑ r : α, sdot (U r) (W r) =
            (∑ r : α, snormSq (U r + W r)) - (∑ r : α, snormSq (U r - W r)) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun r _ => hpol_UW r
      linarith [hL1, hswap_dot, hsplit1, hT_jk, hK_sum, hphi_symm, hUW_sum]
    have hUW_pos : 0 ≤ ∑ r : α, snormSq (U r + W r) :=
      Finset.sum_nonneg fun r _ => snormSq_nonneg _
    have hUW_neg := data.laplacian_UW_diff_bound hq
    dsimp only at hUW_neg
    have ⟨hdiff4_le, hphi_diff_le⟩ := data.laplacian_diff_and_phi_bounds hq
    dsimp only at hdiff4_le hphi_diff_le
    have hKtilde_le := data.laplacian_Ktilde_bound hN_ge hq
    dsimp only at hKtilde_le
    have hrad_le :
        2 * (∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι, w i j k l * data.G i j k l * Φ i l * Φ j k) ≤
          8 * data.ρ₀ ^ 2 * data.D ^ 4 * V := by
      rw [data.radial_symm_eq_integral hq Φ]
      exact radial_self_bootstrap_bound data.hg_mem data.hD_nonneg data.hdec
        data.b hq data.hN_pos data.hρ0_pos data.hρ0_le data.hb_sphere data.hb_cap
    have hsum_adm := hsum_adm_le q hq
    have hB_le_B2 : data.B ≤ data.B ^ 2 := by nlinarith [data.hB]
    have hM2V : 0 ≤ data.M ^ 2 * V := mul_nonneg (sq_nonneg _) hV_nn
    have h490 : 490 * data.B * data.M ^ 2 * V ≤ 490 * data.B ^ 2 * data.M ^ 2 * V := by
      nlinarith [hB_le_B2, hM2V]
    have h6B2 :
        6 * data.B ^ 2 * (∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι,
          if AdmissibleQuad data.b data.B i j k l then w i j k l else 0) ≤
        72 * data.B ^ 2 * data.M ^ 2 * (2 + V) := by
      have hmul := mul_le_mul_of_nonneg_left hsum_adm (by positivity : 0 ≤ 6 * data.B ^ 2)
      linarith
    have hcomb :
        72 * data.B ^ 2 * data.M ^ 2 * (2 + V) + 490 * data.B ^ 2 * data.M ^ 2 * V ≤
          562 * data.B ^ 2 * data.M ^ 2 * (1 + V) := by
      nlinarith [sq_nonneg data.B, sq_nonneg data.M]
    linarith [hlap_eq, hUW_pos, hUW_neg, hdiff4_le, hphi_diff_le, hKtilde_le, hrad_le,
      h490, h6B2, hcomb]

/-- Part 2(2): Pre-bootstrap Shannon entropy bound via the 3D variational entropy comparison. -/
theorem spherical_cap_pre_bootstrap_entropy {ι α X : Type*} [Fintype ι] [Fintype α]
    [MeasurableSpace X] {μ : MeasureTheory.Measure X}
    (data : SphericalGramData ι α X μ) (hN_ge : 4 * data.B ≤ data.N) :
    ∀ q ∈ simplexSet ι,
      fourthForm data.G q ≤
        1124 * data.B ^ 2 * data.M ^ 2 * (1 + shannonEntropy q) +
          16 * data.ρ₀ ^ 2 * data.D ^ 4 * shannonEntropy q := by
  have ⟨hF_le, hlap⟩ := spherical_gram_laplacian_lower_bound data hN_ge
  set U := 562 * data.B ^ 2 * data.M ^ 2
  set W := 562 * data.B ^ 2 * data.M ^ 2 + 8 * data.ρ₀ ^ 2 * data.D ^ 4
  have hU : 0 ≤ U := by positivity
  have hW : 0 ≤ W := by positivity
  have hF' : ∀ q ∈ simplexSet ι, fourthForm data.G q ≤ U + W * variance3 data.b q := by
    intro q hq
    have hV_nn : 0 ≤ variance3 data.b q :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hq.1 i) (normSq3_nonneg _)
    have h1 := hF_le q hq
    have h2 : 0 ≤ 8 * data.ρ₀ ^ 2 * data.D ^ 4 * variance3 data.b q := by positivity
    dsimp only [U, W]; linarith
  have hlap' : ∀ q ∈ simplexSet ι,
      laplacian3 data.b (fourthForm data.G) q ≥ -(U + W * variance3 data.b q) := by
    intro q hq
    have h1 := hlap q hq
    dsimp only [U, W]; linarith
  have hent := fourth_form_entropy_comparison_3d data.b data.G U W hU hW hF' hlap'
  intro q hq
  have h1 := hent q hq
  dsimp only [U, W] at h1
  linarith

lemma log_fintype_card_nonneg (ι : Type*) [Fintype ι] :
    0 ≤ Real.log (Fintype.card ι : ℝ) := by
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | hpos
  · rw [h0, Nat.cast_zero, Real.log_zero]
  · exact Real.log_nonneg (by exact_mod_cast hpos)

/-- Part 2(3): Self-bootstrap closure of `D⁴` once `ρ₀ ≤ (6 √(1 + log #ι))⁻¹`. -/
theorem spherical_cap_self_bootstrap_D4_closure {ι : Type*} [Fintype ι]
    {B M D ρ₀ : ℝ} (_hB : 0 ≤ B) (_hM : 0 ≤ M) (_hD : 0 ≤ D) (hρ0 : 0 ≤ ρ₀)
    (hρ_small : ρ₀ ≤ 1 / (6 * Real.sqrt (1 + Real.log (Fintype.card ι : ℝ))))
    (hD4 : D ^ 4 ≤ 1124 * B ^ 2 * M ^ 2 * (1 + Real.log (Fintype.card ι : ℝ)) +
      16 * ρ₀ ^ 2 * Real.log (Fintype.card ι : ℝ) * D ^ 4) :
    D ^ 4 ≤ 2248 * B ^ 2 * M ^ 2 * (1 + Real.log (Fintype.card ι : ℝ)) := by
  set L := Real.log (Fintype.card ι : ℝ)
  have hL_nn : 0 ≤ L := log_fintype_card_nonneg ι
  have h1L_pos : 0 < 1 + L := by linarith
  have hρ_sq : ρ₀ ^ 2 ≤ 1 / (36 * (1 + L)) := by
    have h := pow_le_pow_left₀ hρ0 hρ_small 2
    rw [div_pow, one_pow, mul_pow, Real.sq_sqrt h1L_pos.le] at h
    linarith
  have hcoeff : 16 * ρ₀ ^ 2 * L ≤ 1 / 2 := by
    have h1 : 16 * ρ₀ ^ 2 * L ≤ 16 * (1 / (36 * (1 + L))) * L := by
      have h16L : 0 ≤ 16 * L := by positivity
      nlinarith
    have h2 : 16 * (1 / (36 * (1 + L))) * L ≤ 1 / 2 := by
      have hrew : 16 * (1 / (36 * (1 + L))) * L = (16 * L) / (36 * (1 + L)) := by ring
      rw [hrew, div_le_iff₀ (by linarith : 0 < 36 * (1 + L))]
      linarith
    exact h1.trans h2
  have hD4_nn : 0 ≤ D ^ 4 := by positivity
  nlinarith

/-- Part 2(4) (CROWNING THEOREM 1.2): Self-bootstrapping Shannon-entropy decoupling bound
on `N Ω_{ρ₀}(e₃)` for `N ≥ 4 B` and `ρ₀ ≤ min(1/4, (6 √(1 + log #ι))⁻¹)`. -/
theorem spherical_cap_entropy_bootstrap_theorem {ι α X : Type*} [Fintype ι] [Fintype α]
    [MeasurableSpace X] {μ : MeasureTheory.Measure X}
    (data : SphericalGramData ι α X μ) (hN_ge : 4 * data.B ≤ data.N)
    (hρ_small : data.ρ₀ ≤ min (1 / 4) (1 / (6 * Real.sqrt (1 + Real.log (Fintype.card ι : ℝ)))))
    (hD_sup : data.D ^ 4 ≤
      1124 * data.B ^ 2 * data.M ^ 2 * (1 + Real.log (Fintype.card ι : ℝ)) +
        16 * data.ρ₀ ^ 2 * Real.log (Fintype.card ι : ℝ) * data.D ^ 4) :
    data.D ^ 4 ≤ 2248 * data.B ^ 2 * data.M ^ 2 * (1 + Real.log (Fintype.card ι : ℝ)) ∧
    ∀ q ∈ simplexSet ι,
      fourthForm data.G q ≤ 2248 * data.B ^ 2 * data.M ^ 2 * (1 + shannonEntropy q) := by
  have hρ_log : data.ρ₀ ≤ 1 / (6 * Real.sqrt (1 + Real.log (Fintype.card ι : ℝ))) :=
    hρ_small.trans (min_le_right _ _)
  have hD4_closed := spherical_cap_self_bootstrap_D4_closure
    (by linarith [data.hB]) (by linarith [data.hM]) data.hD_nonneg data.hρ0_pos.le
    hρ_log hD_sup
  refine ⟨hD4_closed, fun q hq => ?_⟩
  have hpre := spherical_cap_pre_bootstrap_entropy data hN_ge q hq
  set L := Real.log (Fintype.card ι : ℝ)
  have hL_nn : 0 ≤ L := log_fintype_card_nonneg ι
  have h1L_pos : 0 < 1 + L := by linarith
  have hρ_sq : data.ρ₀ ^ 2 ≤ 1 / (36 * (1 + L)) := by
    have h := pow_le_pow_left₀ data.hρ0_pos.le hρ_log 2
    rw [div_pow, one_pow, mul_pow, Real.sq_sqrt h1L_pos.le] at h
    linarith
  have h16_bound : 16 * data.ρ₀ ^ 2 * data.D ^ 4 ≤ 1124 * data.B ^ 2 * data.M ^ 2 := by
    have h1 : 16 * data.ρ₀ ^ 2 * data.D ^ 4 ≤
        16 * (1 / (36 * (1 + L))) * (2248 * data.B ^ 2 * data.M ^ 2 * (1 + L)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hρ_sq (by norm_num)) hD4_closed
        (by positivity) (by positivity)
    have h2 : 16 * (1 / (36 * (1 + L))) * (2248 * data.B ^ 2 * data.M ^ 2 * (1 + L)) =
        (16 / 36 : ℝ) * (2248 * data.B ^ 2 * data.M ^ 2) := by
      field_simp [h1L_pos.ne']
    have hBM : 0 ≤ data.B ^ 2 * data.M ^ 2 := by positivity
    linarith
  have hH_nn : 0 ≤ shannonEntropy q := shannonEntropy_nonneg hq
  have hterm : 16 * data.ρ₀ ^ 2 * data.D ^ 4 * shannonEntropy q ≤
      1124 * data.B ^ 2 * data.M ^ 2 * shannonEntropy q :=
    mul_le_mul_of_nonneg_right h16_bound hH_nn
  have hBM : 0 ≤ data.B ^ 2 * data.M ^ 2 := by positivity
  linarith

/-- Part 2(5): Small-radius regime `0 < N < 4 B` on `N Ω_{1/4}(e₃)` with packing `M` at `64 B`. -/
theorem spherical_cap_small_N_trivial {ι : Type*} [Fintype ι]
    (b : ι → Vec3) (G : ι → ι → ι → ι → ℝ) (N B M : ℝ)
    (_hN_pos : 0 < N) (hN_lt : N < 4 * B) (hB : 1 ≤ B) (hM : 1 ≤ M)
    (hb_cap : ∀ i : ι, norm3 (b i - N • e3Vec) ≤ (1 / 4 : ℝ) * N)
    (hpack : ∀ y : Vec3,
      ((Finset.univ.filter (fun k : ι => norm3 (b k - y) ≤ 64 * B)).card : ℝ) ≤ M)
    (hG : ∀ i j k l : ι, |G i j k l| ≤ 1) :
    (Fintype.card ι : ℝ) ≤ M ∧
    ∀ q ∈ simplexSet ι,
      fourthForm G q ≤ 2248 * B ^ 2 * M ^ 2 * (1 + shannonEntropy q) := by
  have hall : Finset.univ =
      Finset.univ.filter (fun k : ι => norm3 (b k - N • e3Vec) ≤ 64 * B) := by
    ext k
    simp only [Finset.mem_univ, Finset.mem_filter, true_and, true_iff]
    have hk := hb_cap k
    linarith
  have hcard : (Fintype.card ι : ℝ) ≤ M := by
    have h1 := hpack (N • e3Vec)
    rw [← hall, Finset.card_univ] at h1
    exact h1
  refine ⟨hcard, fun q hq => ?_⟩
  have hle_sum : fourthForm G q ≤ (∑ i : ι, Real.sqrt (q i)) ^ 4 := by
    have hprod :
        ∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι, Real.sqrt (q i * q j * q k * q l) =
          (∑ i : ι, Real.sqrt (q i)) ^ 4 := by
      have hsplit : ∀ i j k l : ι,
          Real.sqrt (q i * q j * q k * q l) =
            Real.sqrt (q i) * Real.sqrt (q j) * Real.sqrt (q k) * Real.sqrt (q l) := by
        intro i j k l
        rw [Real.sqrt_mul (mul_nonneg (mul_nonneg (hq.1 i) (hq.1 j)) (hq.1 k)),
          Real.sqrt_mul (mul_nonneg (hq.1 i) (hq.1 j)),
          Real.sqrt_mul (hq.1 i)]
      calc ∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι, Real.sqrt (q i * q j * q k * q l)
          = ∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι,
              Real.sqrt (q i) * (Real.sqrt (q j) * (Real.sqrt (q k) * Real.sqrt (q l))) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
              Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by
                rw [hsplit i j k l]; ring
        _ = (∑ i : ι, Real.sqrt (q i)) * ((∑ j : ι, Real.sqrt (q j)) *
              ((∑ k : ι, Real.sqrt (q k)) * (∑ l : ι, Real.sqrt (q l)))) := by
            simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
        _ = (∑ i : ι, Real.sqrt (q i)) ^ 4 := by ring
    rw [← hprod]
    unfold fourthForm
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => ?_
    have hG1 : G i j k l ≤ 1 := (abs_le.mp (hG i j k l)).2
    have hw : 0 ≤ Real.sqrt (q i * q j * q k * q l) := Real.sqrt_nonneg _
    nlinarith
  have hcs : (∑ i : ι, Real.sqrt (q i)) ^ 2 ≤ (Fintype.card ι : ℝ) := by
    have h1 : (∑ i : ι, Real.sqrt (q i) * (1 : ℝ)) ^ 2 ≤
        (∑ i : ι, (Real.sqrt (q i)) ^ 2) * (∑ _i : ι, (1 : ℝ) ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => Real.sqrt (q i)) (fun _ => (1 : ℝ))
    have hsq : ∑ i : ι, (Real.sqrt (q i)) ^ 2 = 1 := by
      calc ∑ i : ι, (Real.sqrt (q i)) ^ 2 = ∑ i : ι, q i :=
            Finset.sum_congr rfl fun i _ => Real.sq_sqrt (hq.1 i)
        _ = 1 := hq.2
    simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
    rw [hsq, one_mul] at h1
    exact h1
  have hpow4 : (∑ i : ι, Real.sqrt (q i)) ^ 4 ≤ M ^ 2 := by
    have hsq_le : (∑ i : ι, Real.sqrt (q i)) ^ 2 ≤ M := hcs.trans hcard
    have hnn : 0 ≤ (∑ i : ι, Real.sqrt (q i)) ^ 2 := sq_nonneg _
    have h := pow_le_pow_left₀ hnn hsq_le 2
    linarith
  have hH_nn : 0 ≤ shannonEntropy q := shannonEntropy_nonneg hq
  have hB2 : 1 ≤ B ^ 2 := by nlinarith
  have hM2 : 0 ≤ M ^ 2 := sq_nonneg M
  have hBM2 : M ^ 2 ≤ B ^ 2 * M ^ 2 := by nlinarith
  have hBM2_nn : 0 ≤ B ^ 2 * M ^ 2 := by positivity
  nlinarith

end

end SphereDecoupling
