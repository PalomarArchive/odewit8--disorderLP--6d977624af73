module

public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.Probability.Process.Filtration
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# T2-2a: increment toolkit for the generator martingale theorem

Conditional/Z-weighted moments of Brownian increments with respect to a filtration, and second-order
Taylor lemmas with uniform remainder.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Kuramoto.T2

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

section Gaussian

/-- Standard-Gaussian absolute moment. -/
def gmom (k : ℕ) : ℝ := ∫ x, |x| ^ k ∂(gaussianReal 0 1)

lemma gaussianReal_eq_map (v : ℝ≥0) :
    gaussianReal 0 v = (gaussianReal 0 1).map (fun x => Real.sqrt v * x) := by
  rw [gaussianReal_map_const_mul]
  congr 1
  · simp
  · ext
    simp [Real.sq_sqrt]

lemma integral_abs_pow_gaussianReal (v : ℝ≥0) (k : ℕ) :
    ∫ x, |x| ^ k ∂(gaussianReal 0 v) = (Real.sqrt v) ^ k * gmom k := by
  rw [gaussianReal_eq_map, integral_map (by fun_prop) (by fun_prop)]
  simp only [gmom, abs_mul, mul_pow, abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [integral_const_mul]

lemma integrable_abs_pow_gaussianReal (v : ℝ≥0) (k : ℕ) :
    Integrable (fun x : ℝ => |x| ^ k) (gaussianReal 0 v) := by
  have := (memLp_id_gaussianReal (μ := 0) (v := v) (k : ℝ≥0)).integrable_norm_pow'
  simpa using this

lemma gmom_nonneg (k : ℕ) : 0 ≤ gmom k :=
  integral_nonneg fun _ => by positivity

lemma integral_sq_gaussianReal (v : ℝ≥0) : ∫ x, x ^ 2 ∂(gaussianReal 0 v) = v := by
  have h := variance_fun_id_gaussianReal (μ := 0) (v := v)
  rw [variance_eq_integral (by fun_prop), integral_id_gaussianReal] at h
  simpa using h

lemma nndist_coe_sub {s t : ℝ≥0} (h : s ≤ t) : nndist (t : ℝ) (s : ℝ) = t - s := by
  ext
  rw [coe_nndist, Real.dist_eq, NNReal.coe_sub h, abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 h))]

end Gaussian

section Setup

variable {Ω : Type*} [m : MeasurableSpace Ω] {n : ℕ}

/-- Brownian motions `B_j` w.r.t. a filtration `ℱ`: adapted, increment vector independent of `ℱ s`,
increment coordinates mutually independent. -/
structure BrownianFiltration (μ : Measure Ω) (n : ℕ) where
  ℱ : Filtration ℝ≥0 m
  B : Fin n → ℝ≥0 → Ω → ℝ
  isBM : ∀ j, IsBrownianReal (B j) μ
  adapted : ∀ (j : Fin n) (t : ℝ≥0), StronglyMeasurable[ℱ t] (B j t)
  indep_vec : ∀ s t : ℝ≥0, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω (j : Fin n) => B j t ω - B j s ω) MeasurableSpace.pi)
      (ℱ s) μ
  iIndep_inc : ∀ s t : ℝ≥0, s ≤ t → iIndepFun (fun (j : Fin n) ω => B j t ω - B j s ω) μ

namespace BrownianFiltration

variable {μ : Measure Ω} [IsProbabilityMeasure μ] (W : BrownianFiltration μ n)

/-- The `j`-th increment on `[s,t]`. -/
def inc (j : Fin n) (s t : ℝ≥0) (ω : Ω) : ℝ := W.B j t ω - W.B j s ω

/-- Squared Euclidean norm of the increment vector. -/
def incSq (s t : ℝ≥0) (ω : Ω) : ℝ := ∑ j, (W.inc j s t ω) ^ 2

lemma measurable_inc (j : Fin n) (s t : ℝ≥0) : Measurable (W.inc j s t) :=
  ((W.adapted j t).mono (W.ℱ.le t)).measurable.sub ((W.adapted j s).mono (W.ℱ.le s)).measurable

/-- The increment vector. -/
def vec (s t : ℝ≥0) (ω : Ω) : Fin n → ℝ := fun j => W.B j t ω - W.B j s ω

lemma measurable_vec (s t : ℝ≥0) : Measurable (W.vec s t) :=
  measurable_pi_iff.2 fun j => W.measurable_inc j s t

lemma hasLaw_inc (j : Fin n) {s t : ℝ≥0} (h : s ≤ t) :
    HasLaw (W.inc j s t) (gaussianReal 0 (t - s)) μ := by
  have := (W.isBM j).toIsPreBrownianReal.hasLaw_sub t s
  have e' : nndist t.val s.val = t - s := nndist_coe_sub h
  rw [e'] at this
  exact this

lemma integrable_inc (j : Fin n) {s t : ℝ≥0} (h : s ≤ t) : Integrable (W.inc j s t) μ :=
  (W.hasLaw_inc j h).integrable (by simpa using (memLp_one_iff_integrable.1 (memLp_id_gaussianReal (μ := 0) (v := t - s) 1)))

lemma integral_inc (j : Fin n) {s t : ℝ≥0} (h : s ≤ t) : ∫ ω, W.inc j s t ω ∂μ = 0 := by
  have := (W.hasLaw_inc j h).integral_comp (f := fun x : ℝ => x) (by fun_prop)
  simpa [Function.comp_def, integral_id_gaussianReal] using this

lemma integral_inc_sq (j : Fin n) {s t : ℝ≥0} (h : s ≤ t) :
    ∫ ω, (W.inc j s t ω) ^ 2 ∂μ = (t : ℝ) - s := by
  have := (W.hasLaw_inc j h).integral_comp (f := fun x : ℝ => x ^ 2) (by fun_prop)
  rw [integral_sq_gaussianReal] at this
  simpa [Function.comp_def, NNReal.coe_sub h] using this

lemma memLp_two_inc (j : Fin n) {s t : ℝ≥0} (h : s ≤ t) : MemLp (W.inc j s t) 2 μ :=
  (W.hasLaw_inc j h).memLp (memLp_id_gaussianReal 2)

lemma integrable_inc_mul (i j : Fin n) {s t : ℝ≥0} (h : s ≤ t) :
    Integrable (fun ω => W.inc i s t ω * W.inc j s t ω) μ :=
  (W.memLp_two_inc i h).integrable_mul (W.memLp_two_inc j h)

lemma integral_inc_mul (i j : Fin n) {s t : ℝ≥0} (h : s ≤ t) :
    ∫ ω, W.inc i s t ω * W.inc j s t ω ∂μ = if i = j then (t : ℝ) - s else 0 := by
  split_ifs with hij
  · subst hij
    simp only [← sq]
    exact W.integral_inc_sq i h
  · have hI := (W.iIndep_inc s t h).indepFun hij
    have := hI.integral_mul_eq_mul_integral (W.measurable_inc i s t).aestronglyMeasurable
      (W.measurable_inc j s t).aestronglyMeasurable
    have e1 : ∫ ω, W.B i t ω - W.B i s ω ∂μ = 0 := W.integral_inc i h
    have e2 : ∫ ω, W.B j t ω - W.B j s ω ∂μ = 0 := W.integral_inc j h
    simpa [Pi.mul_def, inc, e1, e2] using this

/-- The increment vector composed with a measurable `g` is independent of `ℱ s`. -/
lemma indep_comp {s t : ℝ≥0} (h : s ≤ t) {g : (Fin n → ℝ) → ℝ} (hg : Measurable g) :
    Indep (MeasurableSpace.comap (fun ω => g (W.vec s t ω)) inferInstance) (W.ℱ s) μ := by
  refine indep_of_indep_of_le_left (W.indep_vec s t h) ?_
  have : (fun ω => g (W.vec s t ω)) = g ∘ (fun ω (j : Fin n) => W.B j t ω - W.B j s ω) := rfl
  rw [this]
  intro A ⟨B, hB, hBA⟩
  exact ⟨g ⁻¹' B, hg hB, by rw [← hBA]; rfl⟩

/-- Weighted expectation: `E[Z · g(ΔB)] = E[Z] E[g(ΔB)]` for `Z` that is `ℱ s`-measurable. -/
lemma integral_mul_comp {s t : ℝ≥0} (h : s ≤ t) {g : (Fin n → ℝ) → ℝ} (hg : Measurable g)
    {Z : Ω → ℝ} (hZ : Measurable[W.ℱ s] Z) :
    ∫ ω, Z ω * g (W.vec s t ω) ∂μ = (∫ ω, Z ω ∂μ) * ∫ ω, g (W.vec s t ω) ∂μ := by
  have hI : IndepFun Z (fun ω => g (W.vec s t ω)) μ := by
    have := (W.indep_comp h hg).symm
    exact indep_of_indep_of_le_left this (hZ.comap_le)
  exact hI.integral_fun_mul_eq_mul_integral (hZ.mono (W.ℱ.le s) le_rfl).aestronglyMeasurable
    (hg.comp (W.measurable_vec s t)).aestronglyMeasurable

/-- (1) `E[Z ΔB_j] = 0`. -/
theorem integral_mul_inc {s t : ℝ≥0} (h : s ≤ t) (j : Fin n) {Z : Ω → ℝ}
    (hZ : Measurable[W.ℱ s] Z) :
    ∫ ω, Z ω * W.inc j s t ω ∂μ = 0 := by
  have := W.integral_mul_comp h (g := fun x => x j) (measurable_pi_apply j) hZ
  have e : ∫ ω, W.B j t ω - W.B j s ω ∂μ = 0 := W.integral_inc j h
  simpa [vec, inc, e] using this

/-- (2) `E[Z ΔB_i ΔB_j] = δ_ij Δ E[Z]`. -/
theorem integral_mul_inc_mul_inc {s t : ℝ≥0} (h : s ≤ t) (i j : Fin n) {Z : Ω → ℝ}
    (hZ : Measurable[W.ℱ s] Z) :
    ∫ ω, Z ω * (W.inc i s t ω * W.inc j s t ω) ∂μ
      = (if i = j then (t : ℝ) - s else 0) * ∫ ω, Z ω ∂μ := by
  have := W.integral_mul_comp h (g := fun x => x i * x j)
    ((measurable_pi_apply i).mul (measurable_pi_apply j)) hZ
  have e := W.integral_inc_mul i j h
  simp only [vec, inc] at this e ⊢
  rw [this, e, mul_comm]

lemma condExp_comp {s t : ℝ≥0} (h : s ≤ t) {g : (Fin n → ℝ) → ℝ} (hg : Measurable g) :
    μ[fun ω => g (W.vec s t ω) | W.ℱ s] =ᵐ[μ] fun _ => ∫ ω, g (W.vec s t ω) ∂μ :=
  condExp_indep_eq ((hg.comp (W.measurable_vec s t)).comap_le) (W.ℱ.le s)
    (comap_measurable (fun ω => g (W.vec s t ω)) |>.stronglyMeasurable) (W.indep_comp h hg)

/-- Conditional form of (1). -/
theorem condExp_inc {s t : ℝ≥0} (h : s ≤ t) (j : Fin n) :
    μ[W.inc j s t | W.ℱ s] =ᵐ[μ] fun _ => 0 := by
  have := W.condExp_comp h (g := fun x => x j) (measurable_pi_apply j)
  have e : ∫ ω, W.B j t ω - W.B j s ω ∂μ = 0 := W.integral_inc j h
  simp only [vec, e] at this
  exact this

/-- Conditional form of (2). -/
theorem condExp_inc_mul_inc {s t : ℝ≥0} (h : s ≤ t) (i j : Fin n) :
    μ[fun ω => W.inc i s t ω * W.inc j s t ω | W.ℱ s]
      =ᵐ[μ] fun _ => if i = j then (t : ℝ) - s else 0 := by
  have := W.condExp_comp h (g := fun x => x i * x j)
    ((measurable_pi_apply i).mul (measurable_pi_apply j))
  have e := W.integral_inc_mul i j h
  simp only [vec, inc] at this e ⊢
  rw [e] at this
  exact this

/-- Euclidean norm of the increment vector. -/
def incNorm (s t : ℝ≥0) (ω : Ω) : ℝ := Real.sqrt (W.incSq s t ω)

lemma integrable_abs_pow_inc (j : Fin n) {s t : ℝ≥0} (h : s ≤ t) (k : ℕ) :
    Integrable (fun ω => |W.inc j s t ω| ^ k) μ :=
  (W.hasLaw_inc j h).integrable_comp (f := fun x : ℝ => |x| ^ k)
    (integrable_abs_pow_gaussianReal _ k)

lemma integral_abs_pow_inc (j : Fin n) {s t : ℝ≥0} (h : s ≤ t) (k : ℕ) :
    ∫ ω, |W.inc j s t ω| ^ k ∂μ = (Real.sqrt ((t : ℝ) - s)) ^ k * gmom k := by
  have := (W.hasLaw_inc j h).integral_comp (f := fun x : ℝ => |x| ^ k) (by fun_prop)
  rw [integral_abs_pow_gaussianReal] at this
  simpa [Function.comp_def, NNReal.coe_sub h] using this

lemma incNorm_nonneg (s t : ℝ≥0) (ω : Ω) : 0 ≤ W.incNorm s t ω := Real.sqrt_nonneg _

lemma incSq_nonneg (s t : ℝ≥0) (ω : Ω) : 0 ≤ W.incSq s t ω :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma incNorm_sq (s t : ℝ≥0) (ω : Ω) : W.incNorm s t ω ^ 2 = W.incSq s t ω :=
  Real.sq_sqrt (W.incSq_nonneg s t ω)

lemma measurable_incSq (s t : ℝ≥0) : Measurable (W.incSq s t) :=
  Finset.measurable_sum _ fun j _ => (W.measurable_inc j s t).pow_const 2

/-- (3, fourth moment) `E |ΔB|⁴ ≤ n² m₄ Δ²`. -/
theorem integral_incNorm_pow_four_le {s t : ℝ≥0} (h : s ≤ t) :
    ∫ ω, W.incNorm s t ω ^ 4 ∂μ ≤ ((n : ℝ) ^ 2 * gmom 4) * ((t : ℝ) - s) ^ 2 := by
  have e4 : ∀ ω, W.incNorm s t ω ^ 4 = W.incSq s t ω ^ 2 := fun ω => by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, W.incNorm_sq]
  have hint : Integrable (fun ω => ∑ j, ((n : ℝ)) * |W.inc j s t ω| ^ 4) μ :=
    integrable_finsetSum _ fun j _ => (W.integrable_abs_pow_inc j h 4).const_mul _
  calc ∫ ω, W.incNorm s t ω ^ 4 ∂μ
      ≤ ∫ ω, ∑ j, ((n : ℝ)) * |W.inc j s t ω| ^ 4 ∂μ := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => by
          have := W.incNorm_nonneg s t ω; positivity) hint (Filter.Eventually.of_forall fun ω => ?_)
        show W.incNorm s t ω ^ 4 ≤ _
        rw [e4]
        have := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
          (fun _ => (1 : ℝ)) (fun j => (W.inc j s t ω) ^ 2)
        simp only [Finset.card_univ, Fintype.card_fin, one_mul, one_pow, Finset.sum_const,
          nsmul_eq_mul, mul_one] at this
        calc W.incSq s t ω ^ 2 ≤ (n : ℝ) * ∑ j, ((W.inc j s t ω) ^ 2) ^ 2 := this
          _ = _ := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [← pow_mul, Even.pow_abs ⟨2, rfl⟩]
    _ = ∑ j, ((n : ℝ)) * ((Real.sqrt ((t : ℝ) - s)) ^ 4 * gmom 4) := by
        rw [integral_finsetSum _ fun j _ => (W.integrable_abs_pow_inc j h 4).const_mul _]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [integral_const_mul, W.integral_abs_pow_inc j h]
    _ = ((n : ℝ) ^ 2 * gmom 4) * ((t : ℝ) - s) ^ 2 := by
        have : Real.sqrt ((t : ℝ) - s) ^ 4 = ((t : ℝ) - s) ^ 2 := by
          rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (sub_nonneg.2
            (NNReal.coe_le_coe.2 h))]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, this]
        ring

lemma sqrt_pow_three {d : ℝ} (hd : 0 ≤ d) : Real.sqrt d ^ 3 = d ^ ((3 : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hd]
  norm_num

lemma norm_cube_le (a : Fin n → ℝ) :
    Real.sqrt (∑ j, a j ^ 2) ^ 3 ≤ (n : ℝ) * ∑ j, |a j| ^ 3 := by
  set r := Real.sqrt (∑ j, a j ^ 2) with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hrS : r ^ 2 = ∑ j, a j ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hrle : r ≤ ∑ k, |a k| := by
    rw [hr, Real.sqrt_le_iff]
    refine ⟨Finset.sum_nonneg fun _ _ => abs_nonneg _, ?_⟩
    calc ∑ j, a j ^ 2 = ∑ j, |a j| ^ 2 := by simp only [sq_abs]
      _ ≤ _ := Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => abs_nonneg _
  calc r ^ 3 = r ^ 2 * r := by ring
    _ ≤ (∑ j, a j ^ 2) * ∑ k, |a k| := by
        rw [hrS]
        exact mul_le_mul_of_nonneg_left hrle (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    _ = ∑ j, ∑ k, |a j| ^ 2 * |a k| := by
        rw [Finset.sum_mul_sum]; simp only [sq_abs]
    _ ≤ ∑ j, ∑ k, (2 * |a j| ^ 3 + |a k| ^ 3) / 3 := by
        refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
        have h1 := abs_nonneg (a j); have h2 := abs_nonneg (a k)
        nlinarith [mul_nonneg h1 h2, sq_nonneg (|a j| - |a k|), mul_nonneg (add_nonneg h1 h2)
          (sq_nonneg (|a j| - |a k|))]
    _ = (n : ℝ) * ∑ j, |a j| ^ 3 := by
        simp only [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- (3, third moment) `E |ΔB|³ ≤ n² m₃ Δ^{3/2}`. -/
theorem integral_incNorm_pow_three_le {s t : ℝ≥0} (h : s ≤ t) :
    ∫ ω, W.incNorm s t ω ^ 3 ∂μ ≤ ((n : ℝ) ^ 2 * gmom 3) * ((t : ℝ) - s) ^ ((3 : ℝ) / 2) := by
  have hd : 0 ≤ (t : ℝ) - s := sub_nonneg.2 (NNReal.coe_le_coe.2 h)
  have hint : Integrable (fun ω => (n : ℝ) * ∑ j, |W.inc j s t ω| ^ 3) μ :=
    (integrable_finsetSum _ fun j _ => W.integrable_abs_pow_inc j h 3).const_mul _
  calc ∫ ω, W.incNorm s t ω ^ 3 ∂μ
      ≤ ∫ ω, (n : ℝ) * ∑ j, |W.inc j s t ω| ^ 3 ∂μ :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => by
          have := W.incNorm_nonneg s t ω; positivity) hint
          (Filter.Eventually.of_forall fun ω => norm_cube_le (fun j => W.inc j s t ω))
    _ = (n : ℝ) * ∑ j, (Real.sqrt ((t : ℝ) - s) ^ 3 * gmom 3) := by
        rw [integral_const_mul, integral_finsetSum _ fun j _ => W.integrable_abs_pow_inc j h 3]
        congr 1
        exact Finset.sum_congr rfl fun j _ => W.integral_abs_pow_inc j h 3
    _ = ((n : ℝ) ^ 2 * gmom 3) * ((t : ℝ) - s) ^ ((3 : ℝ) / 2) := by
        rw [sqrt_pow_three hd]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

end BrownianFiltration

end Setup

section Taylor

open Set Metric Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Second-order Taylor bound with remainder controlled by the oscillation of `D²F` on `K`:
if `‖D²F x - D²F y‖ ≤ ε` for `x ∈ K`, `‖x - y‖ ≤ ‖h‖`, then the remainder is at most `ε ‖h‖²`. -/
theorem taylor2_remainder_le {F : E → ℝ} (hF : ContDiff ℝ 2 F) {K : Set E} (hK : Convex ℝ K)
    {y h : E} (hy : y ∈ K) (hyh : y + h ∈ K) {ε : ℝ}
    (hmod : ∀ x ∈ K, ‖x - y‖ ≤ ‖h‖ →
      ‖fderiv ℝ (fderiv ℝ F) x - fderiv ℝ (fderiv ℝ F) y‖ ≤ ε) :
    |F (y + h) - F y - fderiv ℝ F y h - (1 / 2) * fderiv ℝ (fderiv ℝ F) y h h|
      ≤ ε * ‖h‖ ^ 2 := by
  set D2 := fderiv ℝ (fderiv ℝ F) y with hD2
  set S := K ∩ closedBall y ‖h‖ with hS
  have hSc : Convex ℝ S := hK.inter (convex_closedBall y ‖h‖)
  have hyS : y ∈ S := ⟨hy, mem_closedBall_self (norm_nonneg h)⟩
  have hyhS : y + h ∈ S := ⟨hyh, by simp [mem_closedBall, dist_eq_norm]⟩
  have hdiff1 : Differentiable ℝ F := hF.differentiable (by norm_num)
  have hdiff2 : Differentiable ℝ (fderiv ℝ F) :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hsymm : IsSymmSndFDerivAt ℝ F y :=
    ContDiffAt.isSymmSndFDerivAt (n := 2) hF.contDiffAt (by simp [minSmoothness_of_isRCLikeNormedField])
  -- Step A
  have hA : ∀ x ∈ S, ‖(fderiv ℝ F x - fderiv ℝ F y - D2 (x - y))‖ ≤ ε * ‖x - y‖ := by
    intro x hx
    have := hSc.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fun z => fderiv ℝ F z - D2 z)
      (f' := fun z => fderiv ℝ (fderiv ℝ F) z - D2) (C := ε)
      (fun z _ => ((hdiff2 z).hasFDerivAt.sub D2.hasFDerivAt).hasFDerivWithinAt)
      (fun z hz => by
        have := hmod z hz.1 (by simpa [mem_closedBall, dist_eq_norm] using hz.2)
        simpa [hD2] using this) hyS hx
    have e : fderiv ℝ F x - fderiv ℝ F y - D2 (x - y)
        = (fderiv ℝ F x - D2 x) - (fderiv ℝ F y - D2 y) := by
      rw [map_sub]; abel
    rw [e]
    exact this
  have hε : 0 ≤ ε := by
    have := hmod y hy (by simp)
    rw [show fderiv ℝ (fderiv ℝ F) y = D2 from rfl, sub_self] at this
    exact le_trans (norm_nonneg (0 : E →L[ℝ] E →L[ℝ] ℝ)) this
  -- Step B
  have hB := hSc.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fun z => F z - fderiv ℝ F y (z - y) - (1 / 2) * D2 (z - y) (z - y))
    (f' := fun z => fderiv ℝ F z - fderiv ℝ F y - D2 (z - y))
    (C := ε * ‖h‖)
    (fun z _ => by
      have h1 : HasFDerivAt (fun z : E => fderiv ℝ F y (z - y)) (fderiv ℝ F y) z := by
        have := ((fderiv ℝ F y).hasFDerivAt (x := z - y)).comp z ((hasFDerivAt_id z).sub_const y)
        simpa only [Function.comp_def, ContinuousLinearMap.comp_id, id_eq] using this
      have h2 : HasFDerivAt (fun z : E => D2 (z - y) (z - y))
          ((D2 (z - y)).comp (ContinuousLinearMap.id ℝ E) + D2.flip (z - y)) z := by
        have hc : HasFDerivAt (fun z : E => D2 (z - y)) D2 z := by
          have := (D2.hasFDerivAt (x := z - y)).comp z ((hasFDerivAt_id z).sub_const y)
          simpa only [Function.comp_def, ContinuousLinearMap.comp_id, id_eq] using this
        have hu : HasFDerivAt (fun z : E => z - y) (ContinuousLinearMap.id ℝ E) z :=
          (hasFDerivAt_id z).sub_const y
        exact hc.clm_apply hu
      have h3 := ((hdiff1 z).hasFDerivAt.sub h1).sub (h2.const_mul (1 / 2))
      refine (h3.congr_fderiv ?_).hasFDerivWithinAt
      ext v
      have hs : D2 (z - y) v = D2 v (z - y) := hsymm (z - y) v
      simp at hs ⊢
      linarith)
    (fun z hz => by
      calc _ ≤ ε * ‖z - y‖ := hA z hz
        _ ≤ ε * ‖h‖ := by
          gcongr
          simpa [mem_closedBall, dist_eq_norm] using hz.2) hyS hyhS
  have e : (y + h) - y = h := by abel
  simp only [e, sub_self, map_zero, mul_zero, sub_zero] at hB
  calc _ = |F (y + h) - fderiv ℝ F y h - 1 / 2 * D2 h h - F y| := by ring_nf
    _ = ‖F (y + h) - fderiv ℝ F y h - 1 / 2 * D2 h h - F y‖ := (Real.norm_eq_abs _).symm
    _ ≤ ε * ‖h‖ * ‖h‖ := hB
    _ = _ := by ring

/-- ε–δ form: `D²F` uniformly continuous on convex `K` gives remainder `≤ ε ‖h‖²` for `‖h‖ < δ`. -/
theorem taylor2_remainder_eps {F : E → ℝ} (hF : ContDiff ℝ 2 F) {K : Set E} (hK : Convex ℝ K)
    (hu : UniformContinuousOn (fderiv ℝ (fderiv ℝ F)) K) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ y ∈ K, ∀ h : E, y + h ∈ K → ‖h‖ < δ →
      |F (y + h) - F y - fderiv ℝ F y h - (1 / 2) * fderiv ℝ (fderiv ℝ F) y h h| ≤ ε * ‖h‖ ^ 2 := by
  obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuousOn_iff (α := E) (β := E →L[ℝ] E →L[ℝ] ℝ) |>.1 hu ε hε
  refine ⟨δ, hδ, fun y hy h hyh hh => taylor2_remainder_le hF hK hy hyh fun x hx hxy => ?_⟩
  have := hδ' x hx y hy (by rw [dist_eq_norm]; exact lt_of_le_of_lt hxy hh)
  exact (dist_eq_norm (fderiv ℝ (fderiv ℝ F) x) (fderiv ℝ (fderiv ℝ F) y) ▸ this).le

/-- Modulus form on a compact convex set: `|R| ≤ ω(‖h‖) ‖h‖²` with `ω ≥ 0`, `ω → 0` at `0⁺`. -/
theorem taylor2_modulus {F : E → ℝ} (hF : ContDiff ℝ 2 F) {K : Set E} (hKc : IsCompact K)
    (hK : Convex ℝ K) :
    ∃ ω : ℝ → ℝ, (∀ r, 0 ≤ ω r) ∧ Tendsto ω (𝓝[≥] 0) (𝓝 0) ∧
      ∀ y ∈ K, ∀ h : E, y + h ∈ K →
        |F (y + h) - F y - fderiv ℝ F y h - (1 / 2) * fderiv ℝ (fderiv ℝ F) y h h|
          ≤ ω ‖h‖ * ‖h‖ ^ 2 := by
  have hc : Continuous (fderiv ℝ (fderiv ℝ F)) :=
    (hF.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero
  have hu : UniformContinuousOn (fderiv ℝ (fderiv ℝ F)) K := hKc.uniformContinuousOn_of_continuous hc.continuousOn
  obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn (f := fderiv ℝ (fderiv ℝ F)) hc.continuousOn
  let S : ℝ → Set ℝ := fun r => {v | ∃ x ∈ K, ∃ x' ∈ K, ‖x - x'‖ ≤ r ∧
    v = ‖fderiv ℝ (fderiv ℝ F) x - fderiv ℝ (fderiv ℝ F) x'‖}
  have hbdd : ∀ r, BddAbove (S r) := fun r => ⟨M + M, by
    rintro v ⟨x, hx, x', hx', -, rfl⟩
    exact (norm_sub_le _ _).trans (add_le_add (hM x hx) (hM x' hx'))⟩
  refine ⟨fun r => sSup (S r), fun r => Real.sSup_nonneg ?_, ?_, ?_⟩
  · rintro v ⟨x, hx, x', hx', -, rfl⟩
    exact norm_nonneg (fderiv ℝ (fderiv ℝ F) x - fderiv ℝ (fderiv ℝ F) x')
  · rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuousOn_iff (α := E) (β := E →L[ℝ] E →L[ℝ] ℝ) |>.1 hu (ε / 2) (half_pos hε)
    refine ⟨δ, hδ, fun r _ hr => ?_⟩
    have hr' : r < δ := by
      rw [Real.dist_eq, sub_zero] at hr
      exact lt_of_le_of_lt (le_abs_self r) hr
    have hle : sSup (S r) ≤ ε / 2 := by
      refine Real.sSup_le ?_ (half_pos hε).le
      rintro v ⟨x, hx, x', hx', hxx, rfl⟩
      have := hδ' x hx x' hx' (by rw [dist_eq_norm]; exact lt_of_le_of_lt hxx hr')
      exact (dist_eq_norm (fderiv ℝ (fderiv ℝ F) x) (fderiv ℝ (fderiv ℝ F) x') ▸ this).le
    have h0 : 0 ≤ sSup (S r) := Real.sSup_nonneg (by
      rintro v ⟨x, hx, x', hx', -, rfl⟩
      exact norm_nonneg (fderiv ℝ (fderiv ℝ F) x - fderiv ℝ (fderiv ℝ F) x'))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]
    linarith
  · intro y hy h hyh
    refine taylor2_remainder_le hF hK hy hyh fun x hx hxy => ?_
    exact le_csSup (hbdd _) ⟨x, hx, y, hy, hxy, rfl⟩

/-- First-order Taylor in time: `|F(t+τ,z) - F(t,z) - τ c| ≤ ε |τ|` if `|∂ₜF(s,z) - c| ≤ ε` for
`s` between `t` and `t+τ`. -/
theorem taylor1_time_le {G : ℝ → ℝ} (hG : ∀ s, DifferentiableAt ℝ G s) {t τ c ε : ℝ}
    (hb : ∀ s ∈ uIcc t (t + τ), |deriv G s - c| ≤ ε) :
    |G (t + τ) - G t - τ * c| ≤ ε * |τ| := by
  have := (convex_uIcc t (t + τ)).norm_image_sub_le_of_norm_deriv_le
    (f := fun s => G s - s * c) (C := ε)
    (fun s _ => (hG s).sub ((differentiableAt_id).mul_const c))
    (fun s hs => by
      have : deriv (fun s => G s - s * c) s = deriv G s - c := by
        have hd : HasDerivAt (fun s => G s - s * c) (deriv G s - 1 * c) s :=
          (hG s).hasDerivAt.sub ((hasDerivAt_id s).mul_const c)
        rw [hd.deriv, one_mul]
      rw [this, Real.norm_eq_abs]; exact hb s hs)
    (left_mem_uIcc) (right_mem_uIcc)
  simp only [Real.norm_eq_abs, add_sub_cancel_left] at this
  calc |G (t + τ) - G t - τ * c| = |G (t + τ) - (t + τ) * c - (G t - t * c)| := by ring_nf
    _ ≤ ε * |τ| := this

/-- Time-dependent second-order Taylor bound, `ε`–`δ` form: remainder `≤ ε (|τ| + ‖h‖²)`. -/
theorem taylor_time_eps {F : ℝ → E → ℝ} {I : Set ℝ} {K : Set E} (hI : Convex ℝ I)
    (hK : Convex ℝ K) (hF2 : ∀ t, ContDiff ℝ 2 (F t))
    (hFt : ∀ y, Differentiable ℝ (fun t => F t y))
    (huT : UniformContinuousOn (fun p : ℝ × E => deriv (fun t => F t p.2) p.1) (I ×ˢ K))
    (huS : UniformContinuousOn (fun p : ℝ × E => fderiv ℝ (fderiv ℝ (F p.1)) p.2) (I ×ˢ K))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t ∈ I, ∀ τ : ℝ, t + τ ∈ I → ∀ y ∈ K, ∀ h : E, y + h ∈ K →
      |τ| < δ → ‖h‖ < δ →
      |F (t + τ) (y + h) - F t y - τ * deriv (fun s => F s y) t - fderiv ℝ (F t) y h
          - (1 / 2) * fderiv ℝ (fderiv ℝ (F t)) y h h| ≤ ε * (|τ| + ‖h‖ ^ 2) := by
  obtain ⟨δ₁, hδ₁, h₁⟩ := Metric.uniformContinuousOn_iff.1 huT (ε / 2) (half_pos hε)
  have hS : ∀ t ∈ I, UniformContinuousOn (fderiv ℝ (fderiv ℝ (F t))) K := fun t ht =>
    huS.comp (f := fun x : E => (t, x)) (g := fun p : ℝ × E => fderiv ℝ (fderiv ℝ (F p.1)) p.2)
      (uniformContinuous_const.prodMk uniformContinuous_id).uniformContinuousOn
      (fun x hx => ⟨ht, hx⟩)
  -- δ₂ for the spatial part: depends on `t`, so go through the joint modulus instead
  obtain ⟨δ₂, hδ₂, h₂⟩ := Metric.uniformContinuousOn_iff
    (α := ℝ × E) (β := E →L[ℝ] E →L[ℝ] ℝ) |>.1 huS (ε / 2) (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t ht τ htτ y hy h hyh hτ hh => ?_⟩
  have hτ1 : |τ| < δ₁ := lt_of_lt_of_le hτ (min_le_left _ _)
  have hτ2 : |τ| < δ₂ := lt_of_lt_of_le hτ (min_le_right _ _)
  have hh1 : ‖h‖ < δ₁ := lt_of_lt_of_le hh (min_le_left _ _)
  have hh2 : ‖h‖ < δ₂ := lt_of_lt_of_le hh (min_le_right _ _)
  -- time part
  have hA := taylor1_time_le (G := fun s => F s (y + h)) (t := t) (τ := τ)
    (c := deriv (fun s => F s y) t) (ε := ε / 2) (fun s => (hFt (y + h) s))
    (fun s hs => by
      have hsI : s ∈ I := (hI.ordConnected.uIcc_subset ht htτ) hs
      have hst : |s - t| ≤ |τ| := by
        rcases le_total t (t + τ) with hle | hle
        · rw [uIcc_of_le hle] at hs
          rw [abs_of_nonneg (by linarith [hs.1]), abs_of_nonneg (by linarith [hle])]
          linarith [hs.2]
        · rw [uIcc_of_ge hle] at hs
          rw [abs_of_nonpos (by linarith [hs.2]), abs_of_nonpos (by linarith [hle])]
          linarith [hs.1]
      have := h₁ (s, y + h) ⟨hsI, hyh⟩ (t, y) ⟨ht, hy⟩ (by
        rw [Prod.dist_eq]
        refine max_lt ?_ ?_
        · rw [Real.dist_eq]; exact lt_of_le_of_lt hst hτ1
        · rw [dist_eq_norm]; simpa using hh1)
      rw [Real.dist_eq] at this
      exact this.le)
  -- space part
  have hB := taylor2_remainder_le (hF2 t) hK hy hyh (ε := ε / 2) fun x hx hxy => by
    have := h₂ (t, x) ⟨ht, hx⟩ (t, y) ⟨ht, hy⟩ (by
      rw [Prod.dist_eq]
      refine max_lt ?_ ?_
      · simpa using hδ₂
      · rw [dist_eq_norm]; exact lt_of_le_of_lt hxy hh2)
    exact (dist_eq_norm (fderiv ℝ (fderiv ℝ (F t)) x) (fderiv ℝ (fderiv ℝ (F t)) y) ▸ this).le
  have e : F (t + τ) (y + h) - F t y - τ * deriv (fun s => F s y) t - fderiv ℝ (F t) y h
      - (1 / 2) * fderiv ℝ (fderiv ℝ (F t)) y h h
      = (F (t + τ) (y + h) - F t (y + h) - τ * deriv (fun s => F s y) t)
        + (F t (y + h) - F t y - fderiv ℝ (F t) y h
          - (1 / 2) * fderiv ℝ (fderiv ℝ (F t)) y h h) := by ring
  rw [e]
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ ε / 2 * |τ| + ε / 2 * ‖h‖ ^ 2 := add_le_add hA hB
    _ = ε / 2 * (|τ| + ‖h‖ ^ 2) := by ring
    _ ≤ ε * (|τ| + ‖h‖ ^ 2) := by
        gcongr
        linarith

end Taylor

end Kuramoto.T2
