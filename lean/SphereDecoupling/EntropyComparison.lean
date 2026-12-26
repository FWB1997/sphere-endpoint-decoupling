module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.Order.Compact

@[expose] public section

namespace SphereDecoupling

/-- Canonical 3D real vector type used across the sphere decoupling formalization. -/
abbrev Vec3 := Fin 3 → ℝ

/-- Standard Euclidean inner product on `Vec3`. -/
def dot3 (u v : Vec3) : ℝ := ∑ ν : Fin 3, u ν * v ν

/-- Squared Euclidean norm on `Vec3`. -/
def normSq3 (u : Vec3) : ℝ := dot3 u u

/-- Euclidean norm on `Vec3`. -/
noncomputable def norm3 (u : Vec3) : ℝ := Real.sqrt (normSq3 u)

/-- The standard probability simplex on a finite index type `ι`. -/
def simplexSet (ι : Type*) [Fintype ι] : Set (ι → ℝ) :=
  { q | (∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1 }

/-- The barycenter `∑ i, q i • b i` in `Vec3`. -/
def centroid {ι : Type*} [Fintype ι] (b : ι → Vec3) (q : ι → ℝ) : Vec3 :=
  fun ν => ∑ i, q i * b i ν

/-- The centered vectors `b i - centroid b q` in `Vec3`. -/
def centered {ι : Type*} [Fintype ι] (b : ι → Vec3) (q : ι → ℝ) (i : ι) : Vec3 :=
  fun ν => b i ν - centroid b q ν

/-- Variance `∑ i, q i * ‖b i - μ‖²`. -/
def variance3 {ι : Type*} [Fintype ι] (b : ι → Vec3) (q : ι → ℝ) : ℝ :=
  ∑ i, q i * normSq3 (centered b q i)

/-- Squared-weight variance `∑ i, (q i)² * ‖b i - μ‖²`. -/
def variance3Sq {ι : Type*} [Fintype ι] (b : ι → Vec3) (q : ι → ℝ) : ℝ :=
  ∑ i, (q i) ^ 2 * normSq3 (centered b q i)

/-- Purity (squared `ℓ²` norm) `∑ i, (q i)²`. -/
def purity2 {ι : Type*} [Fintype ι] (q : ι → ℝ) : ℝ :=
  ∑ i, (q i) ^ 2

/-- Shannon entropy `- ∑ i, q i * log (q i)`. -/
noncomputable def shannonEntropy {ι : Type*} [Fintype ι] (q : ι → ℝ) : ℝ :=
  - ∑ i, q i * Real.log (q i)

/-- One-parameter linear tilt of `q` along coordinate `ν` of the centered vectors. -/
def lineVar {ι : Type*} [Fintype ι] (b : ι → Vec3) (q : ι → ℝ) (ν : Fin 3) (s : ℝ) : ι → ℝ :=
  fun i => q i * (1 + s * centered b q i ν)

/-- Second-order 3D simplex Laplacian along the tilted lines `lineVar b q ν`. -/
noncomputable def laplacian3 {ι : Type*} [Fintype ι] (b : ι → Vec3)
    (F : (ι → ℝ) → ℝ) (q : ι → ℝ) : ℝ :=
  ∑ ν : Fin 3, deriv (deriv (fun s => F (lineVar b q ν s))) 0

/-- Twice differentiability of a 1D curve at `0`, sufficient for the 2nd derivative test. -/
def TwiceDiffAtZero (g : ℝ → ℝ) : Prop :=
  (∀ᶠ s in nhds (0 : ℝ), DifferentiableAt ℝ g s) ∧ DifferentiableAt ℝ (deriv g) 0

/-- Fourth-order square-root weight `√(q i * q j * q k * q l)`. -/
noncomputable def quadWeight {ι : Type*} (i j k l : ι) (q : ι → ℝ) : ℝ :=
  Real.sqrt (q i * q j * q k * q l)

/-- Fourth-order tensor form `∑ i j k l, √(q i * q j * q k * q l) * G i j k l`. -/
noncomputable def fourthForm {ι : Type*} [Fintype ι] (G : ι → ι → ι → ι → ℝ) (q : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ l, Real.sqrt (q i * q j * q k * q l) * G i j k l

/-! ### Elementary properties of `Vec3` and `simplexSet` -/

lemma normSq3_nonneg (u : Vec3) : 0 ≤ normSq3 u := by
  unfold normSq3 dot3
  exact Finset.sum_nonneg fun ν _ => mul_self_nonneg (u ν)

lemma simplexSet_le_one {ι : Type*} [Fintype ι] {q : ι → ℝ} (hq : q ∈ simplexSet ι) (i : ι) :
    q i ≤ 1 := by
  calc
    q i ≤ ∑ j : ι, q j :=
      Finset.single_le_sum (f := q) (fun j _ => hq.1 j) (Finset.mem_univ i)
    _ = 1 := hq.2

lemma simplexSet_card_pos {ι : Type*} [Fintype ι] {q : ι → ℝ} (hq : q ∈ simplexSet ι) :
    0 < Fintype.card ι := by
  by_contra h
  have h0 : Fintype.card ι = 0 := Nat.eq_zero_of_not_pos h
  have : IsEmpty ι := Fintype.card_eq_zero_iff.mp h0
  have hsum : ∑ i : ι, q i = 0 := Finset.sum_eq_zero fun i _ => isEmptyElim i
  linarith [hq.2]

lemma isCompact_simplexSet (ι : Type*) [Fintype ι] : IsCompact (simplexSet ι) := by
  have hbox : IsCompact (Set.univ.pi fun _ : ι => Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hcont_sum : Continuous (fun q : ι → ℝ => ∑ i : ι, q i) := by fun_prop
  have hclosed : IsClosed { q : ι → ℝ | ∑ i : ι, q i = 1 } :=
    isClosed_eq hcont_sum continuous_const
  have heq : simplexSet ι = (Set.univ.pi fun _ : ι => Set.Icc (0 : ℝ) 1) ∩
      { q : ι → ℝ | ∑ i : ι, q i = 1 } := by
    ext q
    simp only [simplexSet, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_pi, Set.mem_univ,
      Set.mem_Icc, true_implies]
    constructor
    · intro hq
      exact ⟨fun i => ⟨hq.1 i, simplexSet_le_one hq i⟩, hq.2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun i => (h1 i).1, h2⟩
  rw [heq]
  exact hbox.inter_right hclosed

lemma sum_mul_centered_eq_zero {ι : Type*} [Fintype ι] (b : ι → Vec3) {q : ι → ℝ}
    (hq : q ∈ simplexSet ι) (ν : Fin 3) :
    ∑ i : ι, q i * centered b q i ν = 0 := by
  unfold centered centroid
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hq.2, one_mul, sub_self]

lemma lineVar_zero {ι : Type*} [Fintype ι] (b : ι → Vec3) (q : ι → ℝ) (ν : Fin 3) :
    lineVar b q ν 0 = q := by
  ext i
  simp [lineVar]

lemma lineVar_factor_pos {ι : Type*} [Fintype ι] (b : ι → Vec3) (q : ι → ℝ) :
    ∃ ε > 0, ∀ ν : Fin 3, ∀ s : ℝ, |s| < ε → ∀ i : ι, 0 < 1 + s * centered b q i ν := by
  set M : ℝ := 1 + ∑ i : ι, ∑ ν : Fin 3, |centered b q i ν|
  have hsum_nonneg : 0 ≤ ∑ i : ι, ∑ ν : Fin 3, |centered b q i ν| :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hM_pos : 0 < M := by linarith
  refine ⟨1 / M, one_div_pos.mpr hM_pos, fun ν s hs i => ?_⟩
  have hle_inner : |centered b q i ν| ≤ ∑ μ : Fin 3, |centered b q i μ| :=
    Finset.single_le_sum (f := fun μ => |centered b q i μ|)
      (fun μ _ => abs_nonneg _) (Finset.mem_univ ν)
  have hle_outer : ∑ μ : Fin 3, |centered b q i μ| ≤ ∑ j : ι, ∑ μ : Fin 3, |centered b q j μ| :=
    Finset.single_le_sum (f := fun j => ∑ μ : Fin 3, |centered b q j μ|)
      (fun j _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  have hle : |centered b q i ν| ≤ M - 1 := by linarith
  have hbound : |s * centered b q i ν| < 1 := by
    rw [abs_mul]
    calc
      |s| * |centered b q i ν| ≤ (1 / M) * |centered b q i ν| :=
        mul_le_mul_of_nonneg_right hs.le (abs_nonneg _)
      _ ≤ (1 / M) * (M - 1) :=
        mul_le_mul_of_nonneg_left hle (one_div_nonneg.mpr hM_pos.le)
      _ = 1 - 1 / M := by field_simp [hM_pos.ne']
      _ < 1 := by linarith [one_div_pos.mpr hM_pos]
  linarith [(abs_lt.mp hbound).1]

/-- Theorem 1: For `q ∈ simplexSet ι`, small tilts `lineVar b q ν s` stay in the simplex. -/
theorem lineVar_mem_simplex {ι : Type*} [Fintype ι] (b : ι → Vec3) {q : ι → ℝ}
    (hq : q ∈ simplexSet ι) :
    ∃ ε > 0, ∀ ν : Fin 3, ∀ s : ℝ, |s| < ε → lineVar b q ν s ∈ simplexSet ι := by
  obtain ⟨ε, hε, hpos⟩ := lineVar_factor_pos b q
  refine ⟨ε, hε, fun ν s hs => ⟨fun i => ?_, ?_⟩⟩
  · exact mul_nonneg (hq.1 i) (hpos ν s hs i).le
  · unfold lineVar
    calc
      ∑ i : ι, q i * (1 + s * centered b q i ν)
          = ∑ i : ι, (q i + s * (q i * centered b q i ν)) := by
              refine Finset.sum_congr rfl fun i _ => ?_; ring
      _ = (∑ i : ι, q i) + s * ∑ i : ι, q i * centered b q i ν := by
              rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ = 1 := by rw [hq.2, sum_mul_centered_eq_zero b hq ν, mul_zero, add_zero]

/-- Theorem 2: Shannon entropy is nonnegative on the probability simplex. -/
theorem shannonEntropy_nonneg {ι : Type*} [Fintype ι] {q : ι → ℝ}
    (hq : q ∈ simplexSet ι) : 0 ≤ shannonEntropy q := by
  unfold shannonEntropy
  rw [neg_nonneg]
  refine Finset.sum_nonpos fun i _ => ?_
  rcases eq_or_lt_of_le (hq.1 i) with hi | hi
  · simp [← hi]
  · exact mul_nonpos_of_nonneg_of_nonpos hi.le (Real.log_nonpos hi.le (simplexSet_le_one hq i))

/-- Theorem 3: Shannon entropy is bounded above by `log |ι|`. -/
theorem shannonEntropy_le_log_card {ι : Type*} [Fintype ι] {q : ι → ℝ}
    (hq : q ∈ simplexSet ι) : shannonEntropy q ≤ Real.log (Fintype.card ι) := by
  have hN_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr (simplexSet_card_pos hq)
  have hterm : ∀ i : ι, - q i * Real.log (Fintype.card ι) - q i * Real.log (q i) ≤
      (1 : ℝ) / Fintype.card ι - q i := by
    intro i
    rcases eq_or_lt_of_le (hq.1 i) with hi | hi
    · rw [← hi]
      simp only [neg_zero, zero_mul, sub_zero]
      exact one_div_nonneg.mpr hN_pos.le
    · have hpos : 0 < 1 / ((Fintype.card ι : ℝ) * q i) :=
        one_div_pos.mpr (mul_pos hN_pos hi)
      have hlog := Real.log_le_sub_one_of_pos hpos
      have hlog_eq : Real.log (1 / ((Fintype.card ι : ℝ) * q i)) =
          - Real.log (Fintype.card ι) - Real.log (q i) := by
        rw [one_div, Real.log_inv, Real.log_mul hN_pos.ne' hi.ne']
        ring
      rw [hlog_eq] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hi.le
      have hrhs : q i * (1 / ((Fintype.card ι : ℝ) * q i) - 1) =
          1 / (Fintype.card ι : ℝ) - q i := by
        field_simp [hi.ne', hN_pos.ne']
      linarith
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm i
  have hlhs : ∑ i : ι, (- q i * Real.log (Fintype.card ι) - q i * Real.log (q i)) =
      - Real.log (Fintype.card ι) + shannonEntropy q := by
    rw [Finset.sum_sub_distrib]
    have h1 : ∑ i : ι, - q i * Real.log (Fintype.card ι) = - Real.log (Fintype.card ι) := by
      calc
        ∑ i : ι, - q i * Real.log (Fintype.card ι)
            = - (∑ i : ι, q i) * Real.log (Fintype.card ι) := by
                simp_rw [neg_mul, Finset.sum_neg_distrib, ← Finset.sum_mul]
        _ = - Real.log (Fintype.card ι) := by rw [hq.2, neg_one_mul]
    rw [h1]
    unfold shannonEntropy
    ring
  have hrhs : ∑ i : ι, ((1 : ℝ) / Fintype.card ι - q i) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hq.2]
    field_simp [hN_pos.ne']
    ring
  linarith

/-- Theorem 4: Purity is at most `1` on the probability simplex. -/
theorem purity2_le_one {ι : Type*} [Fintype ι] {q : ι → ℝ}
    (hq : q ∈ simplexSet ι) : purity2 q ≤ 1 := by
  unfold purity2
  calc
    ∑ i : ι, (q i) ^ 2 ≤ ∑ i : ι, q i := by
      refine Finset.sum_le_sum fun i _ => ?_
      have h0 : 0 ≤ q i := hq.1 i
      have h1 : q i ≤ 1 := simplexSet_le_one hq i
      nlinarith
    _ = 1 := hq.2

lemma purity2_nonneg {ι : Type*} [Fintype ι] (q : ι → ℝ) : 0 ≤ purity2 q :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma variance3Sq_nonneg {ι : Type*} [Fintype ι] (b : ι → Vec3) (q : ι → ℝ) :
    0 ≤ variance3Sq b q :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (normSq3_nonneg _)

/-- Theorem 5: Vanishing squared-weight variance implies vanishing variance on the simplex. -/
theorem variance3_eq_zero_of_variance3Sq_eq_zero {ι : Type*} [Fintype ι] (b : ι → Vec3)
    {q : ι → ℝ} (_hq : q ∈ simplexSet ι) (h : variance3Sq b q = 0) :
    variance3 b q = 0 := by
  unfold variance3Sq at h
  have hterm : ∀ i ∈ (Finset.univ : Finset ι), (q i) ^ 2 * normSq3 (centered b q i) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (normSq3_nonneg _)).mp h
  unfold variance3
  refine Finset.sum_eq_zero fun i hi => ?_
  rcases mul_eq_zero.mp (hterm i hi) with hq0 | hv0
  · rw [sq_eq_zero_iff.mp hq0, zero_mul]
  · rw [hv0, mul_zero]

/-! ### Continuity of `shannonEntropy`, `purity2`, and `fourthForm` -/

lemma continuous_shannonEntropy {ι : Type*} [Fintype ι] :
    Continuous (shannonEntropy (ι := ι)) := by
  unfold shannonEntropy
  have hsum : ∀ (S : Finset ι), Continuous (fun q : ι → ℝ => ∑ i ∈ S, q i * Real.log (q i)) := by
    classical
    intro S
    induction S using Finset.induction_on with
    | empty =>
      simpa using (continuous_const : Continuous (fun _ : ι → ℝ => (0 : ℝ)))
    | @insert a s ha ih =>
      have ha_cont : Continuous (fun q : ι → ℝ => q a * Real.log (q a)) :=
        Real.continuous_mul_log.comp (continuous_apply a)
      have hadd : Continuous (fun q : ι → ℝ => q a * Real.log (q a) +
          ∑ i ∈ s, q i * Real.log (q i)) := ha_cont.add ih
      simpa only [Finset.sum_insert ha] using hadd
  exact (hsum Finset.univ).neg

lemma continuous_purity2 {ι : Type*} [Fintype ι] :
    Continuous (purity2 (ι := ι)) := by
  unfold purity2
  fun_prop

lemma continuous_fourthForm {ι : Type*} [Fintype ι] (G : ι → ι → ι → ι → ℝ) :
    Continuous (fourthForm G) := by
  unfold fourthForm
  fun_prop

/-! ### 1D twice-differentiability calculus and second-derivative test -/

lemma eventually_abs_lt_nhds_zero {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in nhds (0 : ℝ), |s| < ε := by
  rw [Metric.eventually_nhds_iff]
  refine ⟨ε, hε, fun s hs => ?_⟩
  simpa [Real.dist_eq] using hs

lemma TwiceDiffAtZero.of_hasDerivAt {g g' : ℝ → ℝ} {d : ℝ}
    (h1 : ∀ᶠ s in nhds (0 : ℝ), HasDerivAt g (g' s) s)
    (h2 : HasDerivAt g' d 0) :
    TwiceDiffAtZero g ∧ deriv (deriv g) 0 = d := by
  have hdiff : ∀ᶠ s in nhds (0 : ℝ), DifferentiableAt ℝ g s :=
    h1.mono fun _ hs => hs.differentiableAt
  have heq : deriv g =ᶠ[nhds (0 : ℝ)] g' :=
    h1.mono fun _ hs => hs.deriv
  have h2' : HasDerivAt (deriv g) d 0 := h2.congr_of_eventuallyEq heq
  exact ⟨⟨hdiff, h2'.differentiableAt⟩, h2'.deriv⟩

lemma TwiceDiffAtZero.add {f g : ℝ → ℝ} (hf : TwiceDiffAtZero f) (hg : TwiceDiffAtZero g) :
    TwiceDiffAtZero (fun s => f s + g s) ∧
      deriv (deriv (fun s => f s + g s)) 0 = deriv (deriv f) 0 + deriv (deriv g) 0 := by
  have h1 : ∀ᶠ s in nhds (0 : ℝ),
      HasDerivAt (fun t => f t + g t) (deriv f s + deriv g s) s :=
    (hf.1.and hg.1).mono fun _ ⟨hfs, hgs⟩ => hfs.hasDerivAt.add hgs.hasDerivAt
  have h2 : HasDerivAt (fun s => deriv f s + deriv g s)
      (deriv (deriv f) 0 + deriv (deriv g) 0) 0 :=
    hf.2.hasDerivAt.add hg.2.hasDerivAt
  exact TwiceDiffAtZero.of_hasDerivAt h1 h2

lemma TwiceDiffAtZero.sub {f g : ℝ → ℝ} (hf : TwiceDiffAtZero f) (hg : TwiceDiffAtZero g) :
    TwiceDiffAtZero (fun s => f s - g s) ∧
      deriv (deriv (fun s => f s - g s)) 0 = deriv (deriv f) 0 - deriv (deriv g) 0 := by
  have h1 : ∀ᶠ s in nhds (0 : ℝ),
      HasDerivAt (fun t => f t - g t) (deriv f s - deriv g s) s :=
    (hf.1.and hg.1).mono fun _ ⟨hfs, hgs⟩ => hfs.hasDerivAt.sub hgs.hasDerivAt
  have h2 : HasDerivAt (fun s => deriv f s - deriv g s)
      (deriv (deriv f) 0 - deriv (deriv g) 0) 0 :=
    hf.2.hasDerivAt.sub hg.2.hasDerivAt
  exact TwiceDiffAtZero.of_hasDerivAt h1 h2

lemma TwiceDiffAtZero.neg {f : ℝ → ℝ} (hf : TwiceDiffAtZero f) :
    TwiceDiffAtZero (fun s => - f s) ∧
      deriv (deriv (fun s => - f s)) 0 = - deriv (deriv f) 0 := by
  have h1 : ∀ᶠ s in nhds (0 : ℝ), HasDerivAt (fun t => - f t) (- deriv f s) s :=
    hf.1.mono fun _ hfs => hfs.hasDerivAt.neg
  have h2 : HasDerivAt (fun s => - deriv f s) (- deriv (deriv f) 0) 0 :=
    hf.2.hasDerivAt.neg
  exact TwiceDiffAtZero.of_hasDerivAt h1 h2

lemma TwiceDiffAtZero.const_mul {f : ℝ → ℝ} (c : ℝ) (hf : TwiceDiffAtZero f) :
    TwiceDiffAtZero (fun s => c * f s) ∧
      deriv (deriv (fun s => c * f s)) 0 = c * deriv (deriv f) 0 := by
  have h1 : ∀ᶠ s in nhds (0 : ℝ), HasDerivAt (fun t => c * f t) (c * deriv f s) s :=
    hf.1.mono fun _ hfs => hfs.hasDerivAt.const_mul c
  have h2 : HasDerivAt (fun s => c * deriv f s) (c * deriv (deriv f) 0) 0 :=
    hf.2.hasDerivAt.const_mul c
  exact TwiceDiffAtZero.of_hasDerivAt h1 h2

lemma TwiceDiffAtZero.mul_const {f : ℝ → ℝ} (c : ℝ) (hf : TwiceDiffAtZero f) :
    TwiceDiffAtZero (fun s => f s * c) ∧
      deriv (deriv (fun s => f s * c)) 0 = deriv (deriv f) 0 * c := by
  have h1 : ∀ᶠ s in nhds (0 : ℝ), HasDerivAt (fun t => f t * c) (deriv f s * c) s :=
    hf.1.mono fun _ hfs => hfs.hasDerivAt.mul_const c
  have h2 : HasDerivAt (fun s => deriv f s * c) (deriv (deriv f) 0 * c) 0 :=
    hf.2.hasDerivAt.mul_const c
  exact TwiceDiffAtZero.of_hasDerivAt h1 h2

lemma TwiceDiffAtZero.const (c : ℝ) :
    TwiceDiffAtZero (fun _ : ℝ => c) ∧ deriv (deriv (fun _ : ℝ => c)) 0 = 0 := by
  have h1 : ∀ᶠ s in nhds (0 : ℝ), HasDerivAt (fun _ : ℝ => c) 0 s :=
    Filter.Eventually.of_forall fun s => hasDerivAt_const s c
  have h2 : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 0 := hasDerivAt_const 0 0
  exact TwiceDiffAtZero.of_hasDerivAt h1 h2

lemma TwiceDiffAtZero.finset_sum {α : Type*} (S : Finset α) (f : α → ℝ → ℝ)
    (hf : ∀ a ∈ S, TwiceDiffAtZero (f a)) :
    TwiceDiffAtZero (fun s => ∑ a ∈ S, f a s) ∧
      deriv (deriv (fun s => ∑ a ∈ S, f a s)) 0 = ∑ a ∈ S, deriv (deriv (f a)) 0 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simpa using TwiceDiffAtZero.const 0
  | @insert a s ha ih =>
    have hfa : TwiceDiffAtZero (f a) := hf a (Finset.mem_insert_self a s)
    have hfs := ih fun b hb => hf b (Finset.mem_insert_of_mem hb)
    have hadd := TwiceDiffAtZero.add hfa hfs.1
    refine ⟨?_, ?_⟩
    · simpa [Finset.sum_insert ha] using hadd.1
    · simpa [Finset.sum_insert ha, hfs.2] using hadd.2

/-- 1D second-derivative test at `0`: a local maximum has nonpositive second derivative. -/
theorem TwiceDiffAtZero.deriv_deriv_nonpos_of_isLocalMax {g : ℝ → ℝ}
    (hg : TwiceDiffAtZero g) (hmax : IsLocalMax g 0) :
    deriv (deriv g) 0 ≤ 0 := by
  by_contra hlt
  push Not at hlt
  have hd0 : deriv g 0 = 0 := hmax.deriv_eq_zero
  have hslope := hg.2.hasDerivAt.tendsto_slope_zero_right
  have hev_pos : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      0 < t⁻¹ • (deriv g (0 + t) - deriv g 0) :=
    hslope.eventually (Ioi_mem_nhds hlt)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_pos
  obtain ⟨r₁, hr₁, hpos_r₁⟩ := hev_pos
  have hdiff_ev := hg.1
  rw [Metric.eventually_nhds_iff] at hdiff_ev
  obtain ⟨r₂, hr₂, hdiff_r₂⟩ := hdiff_ev
  have hmax_ev : ∀ᶠ s in nhds (0 : ℝ), g s ≤ g 0 := hmax
  rw [Metric.eventually_nhds_iff] at hmax_ev
  obtain ⟨r₃, hr₃, hmax_r₃⟩ := hmax_ev
  set δ : ℝ := min r₁ (min r₂ r₃) / 2 with hδ_def
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt_r₁ : δ < r₁ := by
    have : min r₁ (min r₂ r₃) ≤ r₁ := min_le_left _ _
    linarith [hδ_def]
  have hδ_lt_r₂ : δ < r₂ := by
    have : min r₁ (min r₂ r₃) ≤ r₂ := le_trans (min_le_right _ _) (min_le_left _ _)
    linarith [hδ_def]
  have hδ_lt_r₃ : δ < r₃ := by
    have : min r₁ (min r₂ r₃) ≤ r₃ := le_trans (min_le_right _ _) (min_le_right _ _)
    linarith [hδ_def]
  have hdiff_Icc : ∀ s ∈ Set.Icc (0 : ℝ) δ, DifferentiableAt ℝ g s := by
    intro s hs
    apply hdiff_r₂
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
    exact lt_of_le_of_lt hs.2 hδ_lt_r₂
  have hcont : ContinuousOn g (Set.Icc 0 δ) :=
    fun s hs => (hdiff_Icc s hs).continuousAt.continuousWithinAt
  have hdiff_Ioo : DifferentiableOn ℝ g (Set.Ioo 0 δ) :=
    fun s hs => (hdiff_Icc s ⟨hs.1.le, hs.2.le⟩).differentiableWithinAt
  obtain ⟨c, ⟨hc0, hcδ⟩, hslope_c⟩ := exists_deriv_eq_slope g hδ_pos hcont hdiff_Ioo
  have hc_pos : 0 < deriv g c := by
    have hdist : dist c 0 < r₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hc0]
      exact lt_trans hcδ hδ_lt_r₁
    have hmul := hpos_r₁ hdist hc0
    rw [smul_eq_mul, zero_add, hd0, sub_zero] at hmul
    exact (mul_pos_iff_of_pos_left (inv_pos.mpr hc0)).mp hmul
  have hg_gt : g 0 < g δ := by
    rw [sub_zero] at hslope_c
    have h1 : 0 < (g δ - g 0) / δ := hslope_c ▸ hc_pos
    have h2 : 0 < g δ - g 0 := (div_pos_iff_of_pos_right hδ_pos).mp h1
    linarith
  have hg_le : g δ ≤ g 0 := by
    apply hmax_r₃
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
    exact hδ_lt_r₃
  linarith

/-! ### Theorem 6: Laplacian of Shannon entropy -/

lemma shannonEntropy_term_twiceDiff {ι : Type*} [Fintype ι] (b : ι → Vec3) {q : ι → ℝ}
    (hq : q ∈ simplexSet ι) (ν : Fin 3) (i : ι) :
    TwiceDiffAtZero (fun s => lineVar b q ν s i * Real.log (lineVar b q ν s i)) ∧
      deriv (deriv (fun s => lineVar b q ν s i * Real.log (lineVar b q ν s i))) 0 =
        q i * (centered b q i ν) ^ 2 := by
  set c : ℝ := centered b q i ν
  rcases eq_or_lt_of_le (hq.1 i) with hi0 | hi_pos
  · have hfn : (fun s => lineVar b q ν s i * Real.log (lineVar b q ν s i)) = fun _ => 0 := by
      ext s
      simp [lineVar, ← hi0]
    rw [hfn, ← hi0, zero_mul]
    exact TwiceDiffAtZero.const 0
  · obtain ⟨ε, hε, hpos⟩ := lineVar_factor_pos b q
    have h1 : ∀ᶠ s in nhds (0 : ℝ),
        HasDerivAt (fun t => lineVar b q ν t i * Real.log (lineVar b q ν t i))
          (q i * c * (Real.log (q i * (1 + s * c)) + 1)) s := by
      refine (eventually_abs_lt_nhds_zero hε).mono fun s hs => ?_
      have hu_pos : 0 < q i * (1 + s * c) := mul_pos hi_pos (hpos ν s hs i)
      have hu_deriv : HasDerivAt (fun t => q i * (1 + t * c)) (q i * c) s := by
        have hlin : HasDerivAt (fun t => 1 + t * c) c s := by
          simpa using (hasDerivAt_id s).mul_const c |>.const_add 1
        simpa [mul_comm] using hlin.const_mul (q i)
      have hlog : HasDerivAt (fun t => Real.log (q i * (1 + t * c)))
          ((q i * c) / (q i * (1 + s * c))) s :=
        hu_deriv.log hu_pos.ne'
      have hprod : HasDerivAt (fun t => q i * (1 + t * c) * Real.log (q i * (1 + t * c)))
          (q i * c * Real.log (q i * (1 + s * c)) +
            q i * (1 + s * c) * ((q i * c) / (q i * (1 + s * c)))) s :=
        hu_deriv.mul hlog
      have hsimp : q i * c * Real.log (q i * (1 + s * c)) +
          q i * (1 + s * c) * ((q i * c) / (q i * (1 + s * c))) =
          q i * c * (Real.log (q i * (1 + s * c)) + 1) := by
        rw [mul_div_cancel₀ _ hu_pos.ne']
        ring
      exact hprod.congr_deriv hsimp
    have h2 : HasDerivAt (fun s => q i * c * (Real.log (q i * (1 + s * c)) + 1))
        (q i * c ^ 2) 0 := by
      have hu0 : q i * (1 + (0 : ℝ) * c) ≠ 0 := by simpa using hi_pos.ne'
      have hu_deriv0 : HasDerivAt (fun t => q i * (1 + t * c)) (q i * c) 0 := by
        have hlin : HasDerivAt (fun t => 1 + t * c) c 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).mul_const c |>.const_add 1
        simpa [mul_comm] using hlin.const_mul (q i)
      have hlog0 : HasDerivAt (fun t => Real.log (q i * (1 + t * c)) + 1)
          ((q i * c) / (q i * (1 + (0 : ℝ) * c))) 0 := by
        simpa using (hu_deriv0.log hu0).add_const 1
      have hmul0 := hlog0.const_mul (q i * c)
      have hval : q i * c * ((q i * c) / (q i * (1 + (0 : ℝ) * c))) = q i * c ^ 2 := by
        field_simp [hi_pos.ne']
        ring
      exact hmul0.congr_deriv hval
    exact TwiceDiffAtZero.of_hasDerivAt h1 h2

lemma twiceDiffAtZero_shannonEntropy {ι : Type*} [Fintype ι] (b : ι → Vec3) {q : ι → ℝ}
    (hq : q ∈ simplexSet ι) (ν : Fin 3) :
    TwiceDiffAtZero (fun s => shannonEntropy (lineVar b q ν s)) ∧
      deriv (deriv (fun s => shannonEntropy (lineVar b q ν s))) 0 =
        - ∑ i : ι, q i * (centered b q i ν) ^ 2 := by
  have hsum := TwiceDiffAtZero.finset_sum Finset.univ
    (fun i s => lineVar b q ν s i * Real.log (lineVar b q ν s i))
    (fun i _ => (shannonEntropy_term_twiceDiff b hq ν i).1)
  have hneg := TwiceDiffAtZero.neg hsum.1
  unfold shannonEntropy
  refine ⟨hneg.1, ?_⟩
  rw [hneg.2, hsum.2]
  congr 1
  refine Finset.sum_congr rfl fun i _ => (shannonEntropy_term_twiceDiff b hq ν i).2

/-- Theorem 6: The 3D simplex Laplacian of Shannon entropy is `- variance3 b q`. -/
theorem laplacian3_shannonEntropy {ι : Type*} [Fintype ι] (b : ι → Vec3) {q : ι → ℝ}
    (hq : q ∈ simplexSet ι) :
    laplacian3 b shannonEntropy q = - variance3 b q := by
  unfold laplacian3
  calc
    ∑ ν : Fin 3, deriv (deriv (fun s => shannonEntropy (lineVar b q ν s))) 0
        = ∑ ν : Fin 3, - ∑ i : ι, q i * (centered b q i ν) ^ 2 := by
            refine Finset.sum_congr rfl fun ν _ => (twiceDiffAtZero_shannonEntropy b hq ν).2
    _ = - ∑ ν : Fin 3, ∑ i : ι, q i * (centered b q i ν) ^ 2 := by
            rw [Finset.sum_neg_distrib]
    _ = - ∑ i : ι, ∑ ν : Fin 3, q i * (centered b q i ν) ^ 2 := by
            rw [Finset.sum_comm]
    _ = - ∑ i : ι, q i * normSq3 (centered b q i) := by
            congr 1
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Finset.mul_sum]
            unfold normSq3 dot3
            congr 1
            refine Finset.sum_congr rfl fun ν _ => sq (centered b q i ν)
    _ = - variance3 b q := rfl

/-! ### Theorem 7: Laplacian of purity -/

lemma purity2_term_twiceDiff {ι : Type*} [Fintype ι] (b : ι → Vec3) (q : ι → ℝ)
    (ν : Fin 3) (i : ι) :
    TwiceDiffAtZero (fun s => (lineVar b q ν s i) ^ 2) ∧
      deriv (deriv (fun s => (lineVar b q ν s i) ^ 2)) 0 =
        2 * (q i) ^ 2 * (centered b q i ν) ^ 2 := by
  set c : ℝ := centered b q i ν
  have h1 : ∀ᶠ s in nhds (0 : ℝ),
      HasDerivAt (fun t => (lineVar b q ν t i) ^ 2)
        (2 * (q i * (1 + s * c)) * (q i * c)) s := by
    refine Filter.Eventually.of_forall fun s => ?_
    have hu : HasDerivAt (fun t => q i * (1 + t * c)) (q i * c) s := by
      have hlin : HasDerivAt (fun t => 1 + t * c) c s := by
        simpa using (hasDerivAt_id s).mul_const c |>.const_add 1
      simpa [mul_comm] using hlin.const_mul (q i)
    have hpow : HasDerivAt (fun t => (q i * (1 + t * c)) ^ 2)
        ((2 : ℕ) * (q i * (1 + s * c)) ^ (2 - 1) * (q i * c)) s :=
      hu.pow 2
    exact hpow.congr_deriv (by ring)
  have h2 : HasDerivAt (fun s => 2 * (q i * (1 + s * c)) * (q i * c))
      (2 * (q i) ^ 2 * c ^ 2) 0 := by
    have hu : HasDerivAt (fun t => q i * (1 + t * c)) (q i * c) 0 := by
      have hlin : HasDerivAt (fun t => 1 + t * c) c 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).mul_const c |>.const_add 1
      simpa [mul_comm] using hlin.const_mul (q i)
    have hmul := (hu.const_mul 2).mul_const (q i * c)
    have hval : 2 * (q i * c) * (q i * c) = 2 * (q i) ^ 2 * c ^ 2 := by ring
    exact hmul.congr_deriv hval
  exact TwiceDiffAtZero.of_hasDerivAt h1 h2

lemma twiceDiffAtZero_purity2 {ι : Type*} [Fintype ι] (b : ι → Vec3) (q : ι → ℝ) (ν : Fin 3) :
    TwiceDiffAtZero (fun s => purity2 (lineVar b q ν s)) ∧
      deriv (deriv (fun s => purity2 (lineVar b q ν s))) 0 =
        2 * ∑ i : ι, (q i) ^ 2 * (centered b q i ν) ^ 2 := by
  have hsum := TwiceDiffAtZero.finset_sum Finset.univ
    (fun i s => (lineVar b q ν s i) ^ 2)
    (fun i _ => (purity2_term_twiceDiff b q ν i).1)
  unfold purity2
  refine ⟨hsum.1, ?_⟩
  rw [hsum.2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(purity2_term_twiceDiff b q ν i).2]
  ring

/-- Theorem 7: The 3D simplex Laplacian of purity is `2 * variance3Sq b q`. -/
theorem laplacian3_purity2 {ι : Type*} [Fintype ι] (b : ι → Vec3) (q : ι → ℝ) :
    laplacian3 b purity2 q = 2 * variance3Sq b q := by
  unfold laplacian3
  calc
    ∑ ν : Fin 3, deriv (deriv (fun s => purity2 (lineVar b q ν s))) 0
        = ∑ ν : Fin 3, 2 * ∑ i : ι, (q i) ^ 2 * (centered b q i ν) ^ 2 := by
            refine Finset.sum_congr rfl fun ν _ => (twiceDiffAtZero_purity2 b q ν).2
    _ = 2 * ∑ ν : Fin 3, ∑ i : ι, (q i) ^ 2 * (centered b q i ν) ^ 2 := by
            rw [← Finset.mul_sum]
    _ = 2 * ∑ i : ι, ∑ ν : Fin 3, (q i) ^ 2 * (centered b q i ν) ^ 2 := by
            rw [Finset.sum_comm]
    _ = 2 * ∑ i : ι, (q i) ^ 2 * normSq3 (centered b q i) := by
            congr 1
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Finset.mul_sum]
            unfold normSq3 dot3
            congr 1
            refine Finset.sum_congr rfl fun ν _ => sq (centered b q i ν)
    _ = 2 * variance3Sq b q := rfl

/-! ### Theorem 8: Laplacian of fourth-order square-root weights -/

lemma hasDerivAt_sqrt_comp {f : ℝ → ℝ} {f' s : ℝ} (hf : HasDerivAt f f' s) (hpos : 0 < f s) :
    HasDerivAt (fun t => Real.sqrt (f t)) (f' / (2 * Real.sqrt (f s))) s := by
  have heq : (fun t => Real.sqrt (f t)) = fun t => (f t) ^ (1 / 2 : ℝ) := by
    ext t; exact Real.sqrt_eq_rpow (f t)
  rw [heq]
  have hrpow := hf.rpow_const (p := (1 / 2 : ℝ)) (Or.inl hpos.ne')
  refine hrpow.congr_deriv ?_
  have hneg : (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) := by norm_num
  rw [hneg, Real.rpow_neg hpos.le, ← Real.sqrt_eq_rpow]
  simp_rw [div_eq_mul_inv]
  rw [mul_inv]
  ring

lemma quadWeight_line_twiceDiff {ι : Type*} [Fintype ι] (b : ι → Vec3) {q : ι → ℝ}
    (hq : q ∈ simplexSet ι) (i j k l : ι) (ν : Fin 3) :
    TwiceDiffAtZero (fun s => quadWeight i j k l (lineVar b q ν s)) ∧
      deriv (deriv (fun s => quadWeight i j k l (lineVar b q ν s))) 0 =
        quadWeight i j k l q *
          (centered b q i ν * centered b q l ν + centered b q j ν * centered b q k ν -
            (1 / 4 : ℝ) * (b i ν - b j ν - b k ν + b l ν) ^ 2) := by
  set a : ℝ := centered b q i ν
  set b' : ℝ := centered b q j ν
  set c : ℝ := centered b q k ν
  set d : ℝ := centered b q l ν
  set Q : ℝ := q i * q j * q k * q l
  have hQ_nonneg : 0 ≤ Q := by
    exact mul_nonneg (mul_nonneg (mul_nonneg (hq.1 i) (hq.1 j)) (hq.1 k)) (hq.1 l)
  rcases eq_or_lt_of_le hQ_nonneg with hQ0 | hQ_pos
  · have hfn : (fun s => quadWeight i j k l (lineVar b q ν s)) = fun _ => 0 := by
      ext s
      unfold quadWeight lineVar
      have hprod : q i * (1 + s * a) * (q j * (1 + s * b')) * (q k * (1 + s * c)) *
          (q l * (1 + s * d)) = Q * ((1 + s * a) * (1 + s * b') * (1 + s * c) * (1 + s * d)) := by
        ring
      rw [hprod, ← hQ0, zero_mul, Real.sqrt_zero]
    rw [hfn]
    have hq0 : quadWeight i j k l q = 0 := by
      unfold quadWeight
      dsimp [Q] at hQ0
      rw [← hQ0, Real.sqrt_zero]
    rw [hq0, zero_mul]
    exact TwiceDiffAtZero.const 0
  · obtain ⟨ε, hε, hpos⟩ := lineVar_factor_pos b q
    set e₁ : ℝ := a + b' + c + d
    set e₂ : ℝ := a * b' + a * c + a * d + b' * c + b' * d + c * d
    set e₃ : ℝ := a * b' * c + a * b' * d + a * c * d + b' * c * d
    set e₄ : ℝ := a * b' * c * d
    let p : ℝ → ℝ := fun s => 1 + e₁ * s + e₂ * s ^ 2 + e₃ * s ^ 3 + e₄ * s ^ 4
    let p' : ℝ → ℝ := fun s => e₁ + 2 * e₂ * s + 3 * e₃ * s ^ 2 + 4 * e₄ * s ^ 3
    have hp_eq : ∀ s : ℝ, p s = (1 + s * a) * (1 + s * b') * (1 + s * c) * (1 + s * d) := by
      intro s; dsimp [p, e₁, e₂, e₃, e₄]; ring
    have hp_deriv : ∀ s : ℝ, HasDerivAt p (p' s) s := by
      intro s
      have hd1 : HasDerivAt (fun t : ℝ => e₁ * t) e₁ s := by
        simpa using (hasDerivAt_id s).const_mul e₁
      have hd2 : HasDerivAt (fun t : ℝ => e₂ * t ^ 2) (2 * e₂ * s) s := by
        have h := ((hasDerivAt_pow 2 s).const_mul e₂)
        convert h using 1; ring
      have hd3 : HasDerivAt (fun t : ℝ => e₃ * t ^ 3) (3 * e₃ * s ^ 2) s := by
        have h := ((hasDerivAt_pow 3 s).const_mul e₃)
        convert h using 1; ring
      have hd4 : HasDerivAt (fun t : ℝ => e₄ * t ^ 4) (4 * e₄ * s ^ 3) s := by
        have h := ((hasDerivAt_pow 4 s).const_mul e₄)
        convert h using 1; ring
      have hall := (((hasDerivAt_const s (1 : ℝ)).add hd1).add hd2).add hd3 |>.add hd4
      convert hall using 1
      dsimp [p']; ring
    have hp'_deriv0 : HasDerivAt p' (2 * e₂) 0 := by
      have hd1 : HasDerivAt (fun t : ℝ => 2 * e₂ * t) (2 * e₂) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 * e₂)
      have hd2 : HasDerivAt (fun t : ℝ => 3 * e₃ * t ^ 2) 0 0 := by
        have h := (hasDerivAt_pow 2 (0 : ℝ)).const_mul (3 * e₃)
        convert h using 1; ring
      have hd3 : HasDerivAt (fun t : ℝ => 4 * e₄ * t ^ 3) 0 0 := by
        have h := (hasDerivAt_pow 3 (0 : ℝ)).const_mul (4 * e₄)
        convert h using 1; ring
      have hall := (((hasDerivAt_const (0 : ℝ) e₁).add hd1).add hd2).add hd3
      convert hall using 1
      ring
    have hsqrt_p_1 : ∀ᶠ s in nhds (0 : ℝ),
        HasDerivAt (fun t => Real.sqrt (p t)) (p' s / (2 * Real.sqrt (p s))) s := by
      refine (eventually_abs_lt_nhds_zero hε).mono fun s hs => ?_
      have hps_pos : 0 < p s := by
        rw [hp_eq s]
        exact mul_pos (mul_pos (mul_pos (hpos ν s hs i) (hpos ν s hs j))
          (hpos ν s hs k)) (hpos ν s hs l)
      exact hasDerivAt_sqrt_comp (hp_deriv s) hps_pos
    have hp0 : p 0 = 1 := by dsimp [p]; ring
    have hp'0 : p' 0 = e₁ := by dsimp [p']; ring
    have hsqrt_p_2 : HasDerivAt (fun s => p' s / (2 * Real.sqrt (p s)))
        (a * d + b' * c - (1 / 4 : ℝ) * (b i ν - b j ν - b k ν + b l ν) ^ 2) 0 := by
      have hden0 : 2 * Real.sqrt (p 0) ≠ 0 := by rw [hp0, Real.sqrt_one]; norm_num
      have hsqrt0 : HasDerivAt (fun t => Real.sqrt (p t)) (e₁ / 2) 0 := by
        have hcomp := hasDerivAt_sqrt_comp (hp_deriv 0) (by rw [hp0]; norm_num)
        exact hcomp.congr_deriv (by rw [hp0, hp'0, Real.sqrt_one]; ring)
      have hden_deriv : HasDerivAt (fun t => 2 * Real.sqrt (p t)) e₁ 0 := by
        convert hsqrt0.const_mul 2 using 1; ring
      have hquot := hp'_deriv0.div hden_deriv hden0
      convert hquot using 1
      rw [hp0, hp'0, Real.sqrt_one]
      have hdiff : b i ν - b j ν - b k ν + b l ν = a - b' - c + d := by
        dsimp [a, b', c, d, centered]; ring
      rw [hdiff]
      dsimp [e₁, e₂]
      ring
    have hsqrt_td := TwiceDiffAtZero.of_hasDerivAt hsqrt_p_1 hsqrt_p_2
    have hscaled := TwiceDiffAtZero.const_mul (quadWeight i j k l q) hsqrt_td.1
    have hfn : (fun s => quadWeight i j k l (lineVar b q ν s)) =
        (fun s => quadWeight i j k l q * Real.sqrt (p s)) := by
      ext s
      unfold quadWeight lineVar
      have hprod : q i * (1 + s * a) * (q j * (1 + s * b')) * (q k * (1 + s * c)) *
          (q l * (1 + s * d)) = Q * p s := by
        rw [hp_eq s]; ring
      rw [hprod, Real.sqrt_mul hQ_pos.le]
    rw [hfn]
    exact ⟨hscaled.1, by rw [hscaled.2, hsqrt_td.2]⟩

/-- Theorem 8: The 3D simplex Laplacian of `√(q_i q_j q_k q_l)`. -/
theorem laplacian3_quadWeight {ι : Type*} [Fintype ι] (b : ι → Vec3) {q : ι → ℝ}
    (hq : q ∈ simplexSet ι) (i j k l : ι) :
    laplacian3 b (quadWeight i j k l) q =
      quadWeight i j k l q *
        (dot3 (centered b q i) (centered b q l) +
          dot3 (centered b q j) (centered b q k) -
          (1 / 4 : ℝ) * normSq3 (fun ν => b i ν - b j ν - b k ν + b l ν)) := by
  unfold laplacian3
  calc
    ∑ ν : Fin 3, deriv (deriv (fun s => quadWeight i j k l (lineVar b q ν s))) 0
        = ∑ ν : Fin 3, quadWeight i j k l q *
            (centered b q i ν * centered b q l ν + centered b q j ν * centered b q k ν -
              (1 / 4 : ℝ) * (b i ν - b j ν - b k ν + b l ν) ^ 2) := by
            refine Finset.sum_congr rfl fun ν _ => (quadWeight_line_twiceDiff b hq i j k l ν).2
    _ = quadWeight i j k l q *
          ∑ ν : Fin 3, (centered b q i ν * centered b q l ν +
            centered b q j ν * centered b q k ν -
            (1 / 4 : ℝ) * (b i ν - b j ν - b k ν + b l ν) ^ 2) := by
            rw [← Finset.mul_sum]
    _ = quadWeight i j k l q *
          (dot3 (centered b q i) (centered b q l) +
            dot3 (centered b q j) (centered b q k) -
            (1 / 4 : ℝ) * normSq3 (fun ν => b i ν - b j ν - b k ν + b l ν)) := by
            congr 1
            rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
            unfold dot3 normSq3
            congr 2
            refine Finset.sum_congr rfl fun ν _ => sq (b i ν - b j ν - b k ν + b l ν)

/-! ### Theorem 9: Laplacian and regularity of fourth-order forms -/

lemma continuousOn_fourthForm {ι : Type*} [Fintype ι] (G : ι → ι → ι → ι → ℝ) :
    ContinuousOn (fourthForm G) (simplexSet ι) :=
  (continuous_fourthForm G).continuousOn

lemma twiceDiffAtZero_fourthForm {ι : Type*} [Fintype ι] (b : ι → Vec3)
    (G : ι → ι → ι → ι → ℝ) {q : ι → ℝ} (hq : q ∈ simplexSet ι) (ν : Fin 3) :
    TwiceDiffAtZero (fun s => fourthForm G (lineVar b q ν s)) ∧
      deriv (deriv (fun s => fourthForm G (lineVar b q ν s))) 0 =
        ∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι,
          deriv (deriv (fun s => quadWeight i j k l (lineVar b q ν s))) 0 * G i j k l := by
  have h1 := TwiceDiffAtZero.finset_sum Finset.univ
    (fun i s => ∑ j : ι, ∑ k : ι, ∑ l : ι, quadWeight i j k l (lineVar b q ν s) * G i j k l)
    (fun i _ => by
      have h2 := TwiceDiffAtZero.finset_sum Finset.univ
        (fun j s => ∑ k : ι, ∑ l : ι, quadWeight i j k l (lineVar b q ν s) * G i j k l)
        (fun j _ => by
          have h3 := TwiceDiffAtZero.finset_sum Finset.univ
            (fun k s => ∑ l : ι, quadWeight i j k l (lineVar b q ν s) * G i j k l)
            (fun k _ => by
              have h4 := TwiceDiffAtZero.finset_sum Finset.univ
                (fun l s => quadWeight i j k l (lineVar b q ν s) * G i j k l)
                (fun l _ => (TwiceDiffAtZero.mul_const (G i j k l)
                  (quadWeight_line_twiceDiff b hq i j k l ν).1).1)
              exact h4.1)
          exact h3.1)
      exact h2.1)
  have hfourth : (fun s => fourthForm G (lineVar b q ν s)) =
      (fun s => ∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι,
        quadWeight i j k l (lineVar b q ν s) * G i j k l) := rfl
  rw [hfourth]
  refine ⟨h1.1, ?_⟩
  rw [h1.2]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h2 := TwiceDiffAtZero.finset_sum Finset.univ
    (fun j s => ∑ k : ι, ∑ l : ι, quadWeight i j k l (lineVar b q ν s) * G i j k l)
    (fun j _ => by
      have h3 := TwiceDiffAtZero.finset_sum Finset.univ
        (fun k s => ∑ l : ι, quadWeight i j k l (lineVar b q ν s) * G i j k l)
        (fun k _ => by
          have h4 := TwiceDiffAtZero.finset_sum Finset.univ
            (fun l s => quadWeight i j k l (lineVar b q ν s) * G i j k l)
            (fun l _ => (TwiceDiffAtZero.mul_const (G i j k l)
              (quadWeight_line_twiceDiff b hq i j k l ν).1).1)
          exact h4.1)
      exact h3.1)
  rw [h2.2]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h3 := TwiceDiffAtZero.finset_sum Finset.univ
    (fun k s => ∑ l : ι, quadWeight i j k l (lineVar b q ν s) * G i j k l)
    (fun k _ => by
      have h4 := TwiceDiffAtZero.finset_sum Finset.univ
        (fun l s => quadWeight i j k l (lineVar b q ν s) * G i j k l)
        (fun l _ => (TwiceDiffAtZero.mul_const (G i j k l)
          (quadWeight_line_twiceDiff b hq i j k l ν).1).1)
      exact h4.1)
  rw [h3.2]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h4 := TwiceDiffAtZero.finset_sum Finset.univ
    (fun l s => quadWeight i j k l (lineVar b q ν s) * G i j k l)
    (fun l _ => (TwiceDiffAtZero.mul_const (G i j k l)
      (quadWeight_line_twiceDiff b hq i j k l ν).1).1)
  rw [h4.2]
  refine Finset.sum_congr rfl fun l _ => ?_
  exact (TwiceDiffAtZero.mul_const (G i j k l)
    (quadWeight_line_twiceDiff b hq i j k l ν).1).2

/-- Theorem 9: Exact 3D simplex Laplacian of a fourth-order tensor form. -/
theorem laplacian3_fourth_form {ι : Type*} [Fintype ι] (b : ι → Vec3)
    (G : ι → ι → ι → ι → ℝ) {q : ι → ℝ} (hq : q ∈ simplexSet ι) :
    laplacian3 b (fourthForm G) q =
      ∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι,
        Real.sqrt (q i * q j * q k * q l) * G i j k l *
          (dot3 (centered b q i) (centered b q l) +
            dot3 (centered b q j) (centered b q k) -
            (1 / 4 : ℝ) * normSq3 (fun ν => b i ν - b j ν - b k ν + b l ν)) := by
  unfold laplacian3
  have hstep : ∑ ν : Fin 3, deriv (deriv (fun s => fourthForm G (lineVar b q ν s))) 0 =
      ∑ ν : Fin 3, ∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι,
        deriv (deriv (fun s => quadWeight i j k l (lineVar b q ν s))) 0 * G i j k l :=
    Finset.sum_congr rfl fun ν _ => (twiceDiffAtZero_fourthForm b G hq ν).2
  rw [hstep]
  calc
    ∑ ν : Fin 3, ∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι,
        deriv (deriv (fun s => quadWeight i j k l (lineVar b q ν s))) 0 * G i j k l
        = ∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι,
            (∑ ν : Fin 3, deriv (deriv (fun s => quadWeight i j k l (lineVar b q ν s))) 0) *
              G i j k l := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [Finset.sum_mul]
    _ = ∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι,
          Real.sqrt (q i * q j * q k * q l) * G i j k l *
            (dot3 (centered b q i) (centered b q l) +
              dot3 (centered b q j) (centered b q k) -
              (1 / 4 : ℝ) * normSq3 (fun ν => b i ν - b j ν - b k ν + b l ν)) := by
            refine Finset.sum_congr rfl fun i _ =>
              Finset.sum_congr rfl fun j _ =>
                Finset.sum_congr rfl fun k _ =>
                  Finset.sum_congr rfl fun l _ => ?_
            have hlap := laplacian3_quadWeight b hq i j k l
            unfold laplacian3 at hlap
            rw [hlap]
            unfold quadWeight
            ring

/-! ### Theorem 10: Variational entropy comparison on the 3D simplex -/

lemma laplacian3_perturbation {ι : Type*} [Fintype ι] (b : ι → Vec3)
    (F : (ι → ℝ) → ℝ) (B δ : ℝ) {q : ι → ℝ} (hq : q ∈ simplexSet ι)
    (hF_diff : ∀ ν : Fin 3, TwiceDiffAtZero (fun s => F (lineVar b q ν s))) :
    (∀ ν : Fin 3, TwiceDiffAtZero (fun s =>
      F (lineVar b q ν s) - B * shannonEntropy (lineVar b q ν s) +
        δ * purity2 (lineVar b q ν s))) ∧
      laplacian3 b (fun r => F r - B * shannonEntropy r + δ * purity2 r) q =
        laplacian3 b F q + B * variance3 b q + 2 * δ * variance3Sq b q := by
  have hcoord : ∀ ν : Fin 3,
      TwiceDiffAtZero (fun s =>
        F (lineVar b q ν s) - B * shannonEntropy (lineVar b q ν s) +
          δ * purity2 (lineVar b q ν s)) ∧
        deriv (deriv (fun s =>
          F (lineVar b q ν s) - B * shannonEntropy (lineVar b q ν s) +
            δ * purity2 (lineVar b q ν s))) 0 =
          deriv (deriv (fun s => F (lineVar b q ν s))) 0 -
            B * deriv (deriv (fun s => shannonEntropy (lineVar b q ν s))) 0 +
            δ * deriv (deriv (fun s => purity2 (lineVar b q ν s))) 0 := by
    intro ν
    have hH := TwiceDiffAtZero.const_mul B (twiceDiffAtZero_shannonEntropy b hq ν).1
    have hP := TwiceDiffAtZero.const_mul δ (twiceDiffAtZero_purity2 b q ν).1
    have hsub := TwiceDiffAtZero.sub (hF_diff ν) hH.1
    have hadd := TwiceDiffAtZero.add hsub.1 hP.1
    exact ⟨hadd.1, by rw [hadd.2, hsub.2, hH.2, hP.2]⟩
  refine ⟨fun ν => (hcoord ν).1, ?_⟩
  unfold laplacian3
  calc
    ∑ ν : Fin 3, deriv (deriv (fun s =>
        F (lineVar b q ν s) - B * shannonEntropy (lineVar b q ν s) +
          δ * purity2 (lineVar b q ν s))) 0
        = ∑ ν : Fin 3, (deriv (deriv (fun s => F (lineVar b q ν s))) 0 -
            B * deriv (deriv (fun s => shannonEntropy (lineVar b q ν s))) 0 +
            δ * deriv (deriv (fun s => purity2 (lineVar b q ν s))) 0) :=
            Finset.sum_congr rfl fun ν _ => (hcoord ν).2
    _ = (∑ ν : Fin 3, deriv (deriv (fun s => F (lineVar b q ν s))) 0) -
          B * (∑ ν : Fin 3, deriv (deriv (fun s => shannonEntropy (lineVar b q ν s))) 0) +
          δ * (∑ ν : Fin 3, deriv (deriv (fun s => purity2 (lineVar b q ν s))) 0) := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ = laplacian3 b F q - B * (- variance3 b q) + δ * (2 * variance3Sq b q) := by
            have hH := laplacian3_shannonEntropy b hq
            have hP := laplacian3_purity2 b q
            unfold laplacian3 at hH hP ⊢
            rw [hH, hP]
    _ = laplacian3 b F q + B * variance3 b q + 2 * δ * variance3Sq b q := by ring

/-- Theorem 10(a): General variational entropy comparison via the 3D simplex maximum principle. -/
theorem variational_entropy_comparison_3d_general {ι : Type*} [Fintype ι] (b : ι → Vec3)
    (F : (ι → ℝ) → ℝ) (B C : ℝ)
    (hF_cont : ContinuousOn F (simplexSet ι))
    (hF_diff : ∀ q ∈ simplexSet ι, ∀ ν : Fin 3, TwiceDiffAtZero (fun s => F (lineVar b q ν s)))
    (hB : 0 ≤ B)
    (hdeg : ∀ q ∈ simplexSet ι, variance3Sq b q = 0 → F q ≤ C)
    (hlap : ∀ q ∈ simplexSet ι, F q > C → laplacian3 b F q ≥ - B * variance3 b q) :
    ∀ q ∈ simplexSet ι, F q ≤ C + B * shannonEntropy q := by
  intro q hq
  have hbound_delta : ∀ δ : ℝ, 0 < δ → F q - B * shannonEntropy q ≤ C + δ := by
    intro δ hδ
    let Φ : (ι → ℝ) → ℝ := fun r => F r - B * shannonEntropy r + δ * purity2 r
    have hΦ_cont : ContinuousOn Φ (simplexSet ι) := by
      refine (hF_cont.sub (continuousOn_const.mul continuous_shannonEntropy.continuousOn)).add
        (continuousOn_const.mul continuous_purity2.continuousOn)
    obtain ⟨qstar, hqstar, hmax⟩ :=
      (isCompact_simplexSet ι).exists_isMaxOn ⟨q, hq⟩ hΦ_cont
    have hF_qstar_le : F qstar ≤ C := by
      rcases eq_or_lt_of_le (variance3Sq_nonneg b qstar) with hv0 | hv_pos
      · exact hdeg qstar hqstar hv0.symm
      · by_contra hgt
        push Not at hgt
        have hlap_F : laplacian3 b F qstar ≥ - B * variance3 b qstar := hlap qstar hqstar hgt
        have hpert := laplacian3_perturbation b F B δ hqstar (hF_diff qstar hqstar)
        have hlap_pos : 0 < laplacian3 b Φ qstar := by
          have h1 : laplacian3 b Φ qstar =
              laplacian3 b F qstar + B * variance3 b qstar + 2 * δ * variance3Sq b qstar := hpert.2
          have h2 : 0 < 2 * δ * variance3Sq b qstar := by positivity
          linarith
        obtain ⟨ε, hε, hmem⟩ := lineVar_mem_simplex b hqstar
        have hlap_nonpos : laplacian3 b Φ qstar ≤ 0 := by
          unfold laplacian3
          refine Finset.sum_nonpos fun ν _ => ?_
          have hloc : IsLocalMax (fun s => Φ (lineVar b qstar ν s)) 0 := by
            show ∀ᶠ s in nhds (0 : ℝ), Φ (lineVar b qstar ν s) ≤ Φ (lineVar b qstar ν 0)
            rw [lineVar_zero]
            exact (eventually_abs_lt_nhds_zero hε).mono fun s hs => hmax (hmem ν s hs)
          exact (hpert.1 ν).deriv_deriv_nonpos_of_isLocalMax hloc
        linarith
    have hΦ_qstar_le : Φ qstar ≤ C + δ := by
      have hH_nn : 0 ≤ shannonEntropy qstar := shannonEntropy_nonneg hqstar
      have hP_le : purity2 qstar ≤ 1 := purity2_le_one hqstar
      have h1 : 0 ≤ B * shannonEntropy qstar := mul_nonneg hB hH_nn
      have h2 : δ * purity2 qstar ≤ δ := by nlinarith
      dsimp [Φ]
      linarith
    have hΦ_q_le : Φ q ≤ Φ qstar := hmax hq
    have hP_q_nn : 0 ≤ δ * purity2 q := mul_nonneg hδ.le (purity2_nonneg q)
    dsimp [Φ] at hΦ_q_le
    linarith
  by_contra hlt
  push Not at hlt
  set δ : ℝ := (F q - B * shannonEntropy q - C) / 2 with hδ_def
  have hδ : 0 < δ := by linarith [hδ_def]
  have hle := hbound_delta δ hδ
  linarith [hδ_def]

/-- Theorem 10(b): Variational entropy comparison with linear variance upper/lower bounds. -/
theorem variational_entropy_comparison_3d {ι : Type*} [Fintype ι] (b : ι → Vec3)
    (F : (ι → ℝ) → ℝ) (U W : ℝ)
    (hF_cont : ContinuousOn F (simplexSet ι))
    (hF_diff : ∀ q ∈ simplexSet ι, ∀ ν : Fin 3, TwiceDiffAtZero (fun s => F (lineVar b q ν s)))
    (hU : 0 ≤ U) (hW : 0 ≤ W)
    (hF_le : ∀ q ∈ simplexSet ι, F q ≤ U + W * variance3 b q)
    (hlap : ∀ q ∈ simplexSet ι, laplacian3 b F q ≥ - (U + W * variance3 b q)) :
    ∀ q ∈ simplexSet ι, F q ≤ 2 * U + 2 * W * shannonEntropy q := by
  refine variational_entropy_comparison_3d_general b F (2 * W) (2 * U) hF_cont hF_diff
    (by linarith) ?_ ?_
  · intro q hq hv0
    have hv := variance3_eq_zero_of_variance3Sq_eq_zero b hq hv0
    have hle := hF_le q hq
    rw [hv, mul_zero, add_zero] at hle
    linarith
  · intro q hq hgt
    have hle := hF_le q hq
    have hl := hlap q hq
    linarith

/-- Specialized general variational entropy comparison for fourth-order forms. -/
theorem fourth_form_entropy_comparison_3d_general {ι : Type*} [Fintype ι] (b : ι → Vec3)
    (G : ι → ι → ι → ι → ℝ) (B C : ℝ)
    (hB : 0 ≤ B)
    (hdeg : ∀ q ∈ simplexSet ι, variance3Sq b q = 0 → fourthForm G q ≤ C)
    (hlap : ∀ q ∈ simplexSet ι, fourthForm G q > C →
      laplacian3 b (fourthForm G) q ≥ - B * variance3 b q) :
    ∀ q ∈ simplexSet ι, fourthForm G q ≤ C + B * shannonEntropy q :=
  variational_entropy_comparison_3d_general b (fourthForm G) B C
    (continuousOn_fourthForm G)
    (fun _ hq ν => (twiceDiffAtZero_fourthForm b G hq ν).1)
    hB hdeg hlap

/-- Specialized variational entropy comparison for fourth-order forms (automatic regularity). -/
theorem fourth_form_entropy_comparison_3d {ι : Type*} [Fintype ι] (b : ι → Vec3)
    (G : ι → ι → ι → ι → ℝ) (U W : ℝ)
    (hU : 0 ≤ U) (hW : 0 ≤ W)
    (hF_le : ∀ q ∈ simplexSet ι, fourthForm G q ≤ U + W * variance3 b q)
    (hlap : ∀ q ∈ simplexSet ι, laplacian3 b (fourthForm G) q ≥ - (U + W * variance3 b q)) :
    ∀ q ∈ simplexSet ι, fourthForm G q ≤ 2 * U + 2 * W * shannonEntropy q :=
  variational_entropy_comparison_3d b (fourthForm G) U W
    (continuousOn_fourthForm G)
    (fun _ hq ν => (twiceDiffAtZero_fourthForm b G hq ν).1)
    hU hW hF_le hlap

end SphereDecoupling

