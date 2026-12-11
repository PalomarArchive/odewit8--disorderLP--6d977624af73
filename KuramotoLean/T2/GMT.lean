module

public import KuramotoLean.T2.Increments
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Martingale.Basic

/-!
# T2-2b: the generator martingale theorem (GMT)
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Kuramoto.T2

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

section Riemann

/-- Riemann-type sums with a continuous two-variable integrand. -/
lemma riemann2 {f : ℝ → ℝ → ℝ} (hf : Continuous (Function.uncurry f)) {a b : ℝ} (hab : a ≤ b) :
    Tendsto (fun m : ℕ => ∑ i ∈ Finset.range m,
      ∫ r in (a + i * ((b - a) / m))..(a + (i + 1) * ((b - a) / m)), f (a + i * ((b - a) / m)) r)
      atTop (𝓝 (∫ r in a..b, f r r)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hba : 0 ≤ b - a := sub_nonneg.2 hab
  have hc : IsCompact (Set.Icc a b ×ˢ Set.Icc a b) := isCompact_Icc.prod isCompact_Icc
  have hu := hc.uniformContinuousOn_of_continuous hf.continuousOn
  obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuousOn_iff.1 hu (ε / (b - a + 1)) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / δ)
  refine ⟨N + 1, fun m hm => ?_⟩
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  set τ := (b - a) / m with hτ
  have hτ0 : 0 ≤ τ := by positivity
  have hτδ : τ < δ := by
    rw [hτ, div_lt_iff₀ hm0]
    have h1 : (b - a) < δ * N := by
      rwa [div_lt_iff₀ hδ, mul_comm] at hN
    have h2 : (N : ℝ) ≤ m := by exact_mod_cast (by omega : N ≤ m)
    nlinarith
  set p : ℕ → ℝ := fun i => a + i * τ with hp
  have hp0 : p 0 = a := by simp [hp]
  have hpm : p m = b := by
    simp only [hp, hτ]; field_simp; ring
  have hpmono : ∀ i, i ≤ m → p i ∈ Set.Icc a b := fun i hi => by
    refine ⟨by simp only [hp]; nlinarith [mul_nonneg (Nat.cast_nonneg i : (0:ℝ) ≤ i) hτ0], ?_⟩
    rw [← hpm]
    simp only [hp]
    nlinarith [mul_nonneg (sub_nonneg.2 (Nat.cast_le.2 hi : (i : ℝ) ≤ m)) hτ0]
  have hint : ∀ g : ℝ → ℝ, Continuous g → ∑ i ∈ Finset.range m, ∫ r in p i..p (i + 1), g r
      = ∫ r in a..b, g r := fun g hg => by
    have := intervalIntegral.sum_integral_adjacent_intervals (a := p) (n := m) (f := g)
      (μ := volume) (fun k _ => hg.intervalIntegrable _ _)
    rwa [hp0, hpm] at this
  have hp1 : ∀ i, p (i + 1) = p i + τ := fun i => by simp only [hp]; push_cast; ring
  rw [Real.dist_eq, ← hint (fun r => f r r) (by fun_prop)]
  have hsum : (∑ i ∈ Finset.range m, ∫ r in p i..p (i + 1), f (p i) r)
      - (∑ i ∈ Finset.range m, ∫ r in p i..p (i + 1), f r r)
      = ∑ i ∈ Finset.range m, ∫ r in p i..p (i + 1), (f (p i) r - f r r) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop)]
  show |_ - _| < ε
  have e1 : ∑ i ∈ Finset.range m, ∫ r in (a + i * ((b - a) / m))..(a + (i + 1) * ((b - a) / m)),
      f (a + i * ((b - a) / m)) r = ∑ i ∈ Finset.range m, ∫ r in p i..p (i + 1), f (p i) r := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hp, hτ]; push_cast; rfl
  rw [e1, hsum]
  refine lt_of_le_of_lt (Finset.abs_sum_le_sum_abs _ _) ?_
  have hb : ∀ i ∈ Finset.range m, |∫ r in p i..p (i + 1), (f (p i) r - f r r)|
      ≤ ε / (b - a + 1) * τ := by
    intro i hi
    have hi' : i < m := Finset.mem_range.1 hi
    have hpi := hpmono i hi'.le
    have hpi1 := hpmono (i + 1) hi'
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := p i) (b := p (i + 1))
      (f := fun r => f (p i) r - f r r) (C := ε / (b - a + 1)) (fun r hr => by
        have hr' : r ∈ Set.Icc (p i) (p (i + 1)) := by
          rw [Set.uIoc_of_le (by rw [hp1]; linarith)] at hr
          exact ⟨hr.1.le, hr.2⟩
        have hrab : r ∈ Set.Icc a b := ⟨hpi.1.trans hr'.1, hr'.2.trans hpi1.2⟩
        have hd : dist (p i, r) (r, r) < δ := by
          rw [Prod.dist_eq]
          simp only [dist_self, Real.dist_eq]
          refine max_lt ?_ hδ
          · rw [abs_of_nonpos (by linarith [hr'.1])]; rw [hp1] at hr'; linarith [hr'.2]
        have := hδ' (p i, r) ⟨hpi, hrab⟩ (r, r) ⟨hrab, hrab⟩ hd
        simp only [Function.uncurry_apply_pair, Real.dist_eq] at this
        rw [Real.norm_eq_abs]; exact this.le)
    have e : p (i + 1) - p i = τ := by rw [hp1]; ring
    rw [e, abs_of_nonneg hτ0] at this
    exact this
  calc ∑ i ∈ Finset.range m, |∫ r in p i..p (i + 1), (f (p i) r - f r r)|
      ≤ ∑ i ∈ Finset.range m, ε / (b - a + 1) * τ := Finset.sum_le_sum hb
    _ = ε / (b - a + 1) * (b - a) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hτ]
        field_simp
    _ < ε := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith

end Riemann

section ZeroMean

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {n : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
  (W : BrownianFiltration μ n)

lemma integrable_cond_mul_inc {u v : ℝ≥0} (huv : u ≤ v) {A : Set Ω}
    (hA : MeasurableSet[W.ℱ u] A) {c : Ω → ℝ} (hc : Measurable[W.ℱ u] c) {C : ℝ}
    (hcb : ∀ᵐ ω ∂μ, |c ω| ≤ C) (j : Fin n) :
    Integrable (fun ω => A.indicator c ω * W.inc j u v ω) μ := by
  refine (W.integrable_inc j huv).bdd_mul (c := C) ((hc.indicator hA).mono (W.ℱ.le u) le_rfl
    |>.aestronglyMeasurable) ?_
  filter_upwards [hcb] with ω hω
  by_cases h : ω ∈ A
  · simpa [Set.indicator_of_mem h] using hω
  · simp only [Set.indicator_of_notMem h, norm_zero]
    exact (abs_nonneg _).trans hω

lemma integrable_cond_mul_inc2 {u v : ℝ≥0} (huv : u ≤ v) {A : Set Ω}
    (hA : MeasurableSet[W.ℱ u] A) {c : Ω → ℝ} (hc : Measurable[W.ℱ u] c) {C : ℝ}
    (hcb : ∀ᵐ ω ∂μ, |c ω| ≤ C) (i j : Fin n) :
    Integrable (fun ω => A.indicator c ω * (W.inc i u v ω * W.inc j u v ω)) μ := by
  refine (W.integrable_inc_mul i j huv).bdd_mul (c := C) ((hc.indicator hA).mono (W.ℱ.le u) le_rfl
    |>.aestronglyMeasurable) ?_
  filter_upwards [hcb] with ω hω
  by_cases h : ω ∈ A
  · simpa [Set.indicator_of_mem h] using hω
  · simp only [Set.indicator_of_notMem h, norm_zero]
    exact (abs_nonneg _).trans hω

lemma integrable_indicator_bdd {u : ℝ≥0} {A : Set Ω}
    (hA : MeasurableSet[W.ℱ u] A) {c : Ω → ℝ} (hc : Measurable[W.ℱ u] c) {C : ℝ}
    (hcb : ∀ᵐ ω ∂μ, |c ω| ≤ C) : Integrable (A.indicator c) μ := by
  refine Integrable.of_bound (C := C) ((hc.indicator hA).mono (W.ℱ.le u) le_rfl
    |>.aestronglyMeasurable) ?_
  filter_upwards [hcb] with ω hω
  by_cases h : ω ∈ A
  · simpa [Set.indicator_of_mem h] using hω
  · simp only [Set.indicator_of_notMem h, norm_zero]
    exact (abs_nonneg _).trans hω

/-- The mean-zero (martingale) part of the second-order Taylor expansion. -/
lemma setIntegral_zero_mean {u v : ℝ≥0} (huv : u ≤ v) {A : Set Ω} (hA : MeasurableSet[W.ℱ u] A)
    (c : Fin n → Ω → ℝ) (cc : Fin n → Fin n → Ω → ℝ) {C : ℝ}
    (hc : ∀ j, Measurable[W.ℱ u] (c j)) (hcc : ∀ i j, Measurable[W.ℱ u] (cc i j))
    (hcb : ∀ j, ∀ᵐ ω ∂μ, |c j ω| ≤ C) (hccb : ∀ i j, ∀ᵐ ω ∂μ, |cc i j ω| ≤ C) :
    ∫ ω in A, (∑ j, c j ω * W.inc j u v ω
      + (1 / 2) * ∑ i, ∑ j, cc i j ω * (W.inc i u v ω * W.inc j u v ω)
      - (1 / 2) * ((v : ℝ) - u) * ∑ j, cc j j ω) ∂μ = 0 := by
  have hAm : MeasurableSet A := W.ℱ.le u _ hA
  rw [← integral_indicator hAm]
  have e : A.indicator (fun ω => ∑ j, c j ω * W.inc j u v ω
      + (1 / 2) * ∑ i, ∑ j, cc i j ω * (W.inc i u v ω * W.inc j u v ω)
      - (1 / 2) * ((v : ℝ) - u) * ∑ j, cc j j ω)
      = fun ω => ∑ j, A.indicator (c j) ω * W.inc j u v ω
      + (1 / 2) * ∑ i, ∑ j, A.indicator (cc i j) ω * (W.inc i u v ω * W.inc j u v ω)
      - (1 / 2) * ((v : ℝ) - u) * ∑ j, A.indicator (cc j j) ω := by
    ext ω
    by_cases h : ω ∈ A
    · simp only [Set.indicator_of_mem h]
    · simp [Set.indicator_of_notMem h]
  rw [e]
  have i1 : ∀ j, Integrable (fun ω => A.indicator (c j) ω * W.inc j u v ω) μ := fun j =>
    integrable_cond_mul_inc W huv hA (hc j) (hcb j) j
  have i2 : ∀ i j, Integrable
      (fun ω => A.indicator (cc i j) ω * (W.inc i u v ω * W.inc j u v ω)) μ := fun i j =>
    integrable_cond_mul_inc2 W huv hA (hcc i j) (hccb i j) i j
  have i3 : ∀ j, Integrable (A.indicator (cc j j)) μ := fun j =>
    integrable_indicator_bdd W hA (hcc j j) (hccb j j)
  rw [integral_sub, integral_add, integral_const_mul, integral_const_mul]
  · have z1 : ∀ j, ∫ ω, A.indicator (c j) ω * W.inc j u v ω ∂μ = 0 := fun j =>
      W.integral_mul_inc huv j (hc j |>.indicator hA)
    have z2 : ∀ i j, ∫ ω, A.indicator (cc i j) ω * (W.inc i u v ω * W.inc j u v ω) ∂μ
        = (if i = j then (v : ℝ) - u else 0) * ∫ ω, A.indicator (cc i j) ω ∂μ := fun i j =>
      W.integral_mul_inc_mul_inc huv i j ((hcc i j).indicator hA)
    rw [integral_finsetSum _ fun j _ => i1 j, integral_finsetSum _ fun i _ =>
      integrable_finsetSum _ fun j _ => i2 i j, integral_finsetSum _ fun j _ => i3 j]
    simp only [z1, Finset.sum_const_zero]
    have : ∀ i : Fin n, ∫ ω, ∑ j, A.indicator (cc i j) ω * (W.inc i u v ω * W.inc j u v ω) ∂μ
        = (if True then 0 else 0) + ((v : ℝ) - u) * ∫ ω, A.indicator (cc i i) ω ∂μ := by
      intro i
      rw [integral_finsetSum _ fun j _ => i2 i j]
      simp only [z2]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Ne.symm hji]
      · intro h; exact absurd (Finset.mem_univ i) h
    simp only [this, ite_true, zero_add]
    rw [← Finset.mul_sum]
    ring
  · exact integrable_finsetSum _ fun j _ => i1 j
  · exact (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => i2 i j).const_mul _
  · exact (integrable_finsetSum _ fun j _ => i1 j).add
      ((integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => i2 i j).const_mul _)
  · exact (integrable_finsetSum _ fun j _ => i3 j).const_mul _

end ZeroMean

section Setting

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {n : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The process `Y` solves `Y_t = Y_0 + ∫₀ᵗ β(r, Y_r) dr + σ (B_t - B_0)` with `B` an
`ℱ`-Brownian motion; `σ` is the (linear) noise matrix embedding `ℝⁿ` into the state space `E`
(components outside its range are drift-only). -/
structure DriftBM (W : BrownianFiltration μ n) (Y : ℝ≥0 → Ω → E) (β : ℝ → E → E)
    (σ : (Fin n → ℝ) →L[ℝ] E) : Prop where
  adapted : ∀ t, StronglyMeasurable[W.ℱ t] (Y t)
  cont : ∀ ω, Continuous fun t => Y t ω
  eq : ∀ᵐ ω ∂μ, ∀ t : ℝ≥0,
    Y t ω = Y 0 ω + (∫ r in (0 : ℝ)..t, β r (Y r.toNNReal ω)) + σ (W.vec 0 t ω)
  β_cont : Continuous (Function.uncurry β)
  β_bdd : ∃ C, ∀ r y, ‖β r y‖ ≤ C

namespace DriftBM

variable {W : BrownianFiltration μ n} {Y : ℝ≥0 → Ω → E} {β : ℝ → E → E}
  {σ : (Fin n → ℝ) →L[ℝ] E}

lemma continuous_drift (hY : DriftBM W Y β σ) (ω : Ω) :
    Continuous fun r : ℝ => β r (Y r.toNNReal ω) :=
  hY.β_cont.comp (continuous_id.prodMk ((hY.cont ω).comp continuous_real_toNNReal))

/-- The "drift increment" `Y_v - Y_u - σ (B_v - B_u)`. -/
def dd (W : BrownianFiltration μ n) (Y : ℝ≥0 → Ω → E) (σ : (Fin n → ℝ) →L[ℝ] E)
    (u v : ℝ≥0) (ω : Ω) : E := Y v ω - Y u ω - σ (W.vec u v ω)

lemma ae_dd_eq (hY : DriftBM W Y β σ) :
    ∀ᵐ ω ∂μ, ∀ u v : ℝ≥0, u ≤ v →
      dd W Y σ u v ω = ∫ r in (u : ℝ)..v, β r (Y r.toNNReal ω) := by
  filter_upwards [hY.eq] with ω hω u v huv
  have hu := hω u
  have hv := hω v
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun r : ℝ => β r (Y r.toNNReal ω)) volume a b :=
    fun a b => (hY.continuous_drift ω).intervalIntegrable a b
  have h0 : (∫ r in (0 : ℝ)..v, β r (Y r.toNNReal ω))
      = (∫ r in (0 : ℝ)..u, β r (Y r.toNNReal ω)) + ∫ r in (u : ℝ)..v, β r (Y r.toNNReal ω) :=
    (intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _)).symm
  have hvec : W.vec 0 v ω - W.vec 0 u ω = W.vec u v ω := by
    ext j; simp [BrownianFiltration.vec]
  have : σ (W.vec 0 v ω) - σ (W.vec 0 u ω) = σ (W.vec u v ω) := by
    rw [← map_sub, hvec]
  unfold dd
  rw [hv, hu, h0]
  rw [← this]
  abel

lemma ae_norm_dd_le (hY : DriftBM W Y β σ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ ω ∂μ, ∀ u v : ℝ≥0, u ≤ v → ‖dd W Y σ u v ω‖ ≤ C * ((v : ℝ) - u) := by
  obtain ⟨C, hC⟩ := hY.β_bdd
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 0)
  refine ⟨C, hC0, ?_⟩
  filter_upwards [hY.ae_dd_eq] with ω hω u v huv
  rw [hω u v huv]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (u : ℝ)) (b := v)
    (f := fun r : ℝ => β r (Y r.toNNReal ω)) (C := C) (fun r _ => hC _ _)
  rwa [abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 huv))] at this

lemma measurable_dd (hY : DriftBM W Y β σ) (u v : ℝ≥0) :
    StronglyMeasurable (dd W Y σ u v) :=
  (((hY.adapted v).mono (W.ℱ.le v)).sub ((hY.adapted u).mono (W.ℱ.le u))).sub
    (σ.continuous.comp_stronglyMeasurable (W.measurable_vec u v).stronglyMeasurable)

end DriftBM

end Setting

section Smooth

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Uniform bound `M` on `F` and its derivatives on `[0,T] × K`. -/
abbrev FBound (F : ℝ → E → ℝ) (K : Set E) (T M : ℝ) : Prop :=
  ∀ t ∈ Icc 0 T, ∀ y ∈ K, |F t y| ≤ M ∧ |deriv (fun s => F s y) t| ≤ M
      ∧ ‖fderiv ℝ (F t) y‖ ≤ M ∧ ‖fderiv ℝ (fderiv ℝ (F t)) y‖ ≤ M

/-- `F` is `C^{1,2}`: `C²` in space, differentiable in time, with all the derivatives (jointly)
continuous. -/
structure Smooth2 (F : ℝ → E → ℝ) : Prop where
  c2 : ∀ t, ContDiff ℝ 2 (F t)
  dt : ∀ y, Differentiable ℝ (fun t => F t y)
  cF : Continuous (Function.uncurry F)
  cT : Continuous fun p : ℝ × E => deriv (fun t => F t p.2) p.1
  c1 : Continuous fun p : ℝ × E => fderiv ℝ (F p.1) p.2
  c2' : Continuous fun p : ℝ × E => fderiv ℝ (fderiv ℝ (F p.1)) p.2

namespace Smooth2

variable {F : ℝ → E → ℝ} (hF : Smooth2 F)
include hF

lemma cF_y (t : ℝ) : Continuous (F t) := (hF.c2 t).continuous

lemma c1_y (t : ℝ) : Continuous fun y => fderiv ℝ (F t) y :=
  hF.c1.comp (Continuous.prodMk_right t)

lemma c2_y (t : ℝ) : Continuous fun y => fderiv ℝ (fderiv ℝ (F t)) y :=
  hF.c2'.comp (Continuous.prodMk_right t)

lemma cT_y (t : ℝ) : Continuous fun y => deriv (fun s => F s y) t :=
  hF.cT.comp (Continuous.prodMk_right t)

/-- Uniform bounds on `[0,T] × K`, compact `K`. -/
lemma exists_bound_compact {K : Set E} (hK : IsCompact K) (T : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ FBound F K T M := by
  have hc : IsCompact (Icc 0 T ×ˢ K) := isCompact_Icc.prod hK
  obtain ⟨M0, h0⟩ := hc.exists_bound_of_continuousOn (f := Function.uncurry F) hF.cF.continuousOn
  obtain ⟨M1, h1⟩ := hc.exists_bound_of_continuousOn
    (f := fun p : ℝ × E => deriv (fun t => F t p.2) p.1) hF.cT.continuousOn
  obtain ⟨M2, h2⟩ := hc.exists_bound_of_continuousOn
    (f := fun p : ℝ × E => fderiv ℝ (F p.1) p.2) hF.c1.continuousOn
  obtain ⟨M3, h3⟩ := hc.exists_bound_of_continuousOn
    (f := fun p : ℝ × E => fderiv ℝ (fderiv ℝ (F p.1)) p.2) hF.c2'.continuousOn
  refine ⟨|M0| + |M1| + |M2| + |M3|, by positivity, fun t ht y hy => ?_⟩
  have a0 := h0 (t, y) ⟨ht, hy⟩
  have a1 := h1 (t, y) ⟨ht, hy⟩
  have a2 := h2 (t, y) ⟨ht, hy⟩
  have a3 := h3 (t, y) ⟨ht, hy⟩
  simp only [Real.norm_eq_abs, Function.uncurry_apply_pair] at a0 a1
  have := abs_nonneg M0; have := abs_nonneg M1; have := abs_nonneg M2; have := abs_nonneg M3
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith [le_abs_self M0]
  · linarith [le_abs_self M1]
  · linarith [le_abs_self M2]
  · linarith [le_abs_self M3]

/-- Uniform control of `F` on `[0,T] × K` for every `T`: bounds on `F` and its derivatives and
uniform continuity of `∂ₜF` and `D²F`. Automatic for compact `K`; also true for sets `K`
non-compact in a direction in which `F` is periodic. -/
def Unif (F : ℝ → E → ℝ) (K : Set E) : Prop :=
  ∀ T : ℝ, (∃ M : ℝ, 0 ≤ M ∧ FBound F K T M) ∧
    UniformContinuousOn (fun p : ℝ × E => deriv (fun t => F t p.2) p.1) (Icc 0 T ×ˢ K) ∧
    UniformContinuousOn (fun p : ℝ × E => fderiv ℝ (fderiv ℝ (F p.1)) p.2) (Icc 0 T ×ˢ K)

lemma unif_of_isCompact {K : Set E} (hK : IsCompact K) : Unif F K := fun T =>
  ⟨hF.exists_bound_compact hK T,
    (isCompact_Icc.prod hK).uniformContinuousOn_of_continuous hF.cT.continuousOn,
    (isCompact_Icc.prod hK).uniformContinuousOn_of_continuous hF.c2'.continuousOn⟩

lemma exists_bound {K : Set E} (hU : Unif F K) (T : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ FBound F K T M := (hU T).1

/-- Taylor remainder, ε–δ with a global quadratic fallback. -/
lemma remainder_bound {K : Set E} (hU : Unif F K) (hKv : Convex ℝ K) {T M : ℝ}
    (hM : FBound F K T M) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t τ : ℝ, t ∈ Icc 0 T → 0 ≤ τ → t + τ ∈ Icc 0 T → τ < δ →
      ∀ y ∈ K, ∀ h : E, y + h ∈ K →
      |F (t + τ) (y + h) - F t y - τ * deriv (fun s => F s y) t - fderiv ℝ (F t) y h
          - (1 / 2) * fderiv ℝ (fderiv ℝ (F t)) y h h|
        ≤ ε * (τ + ‖h‖ ^ 2) + (2 * M / δ ^ 2) * ((τ + ‖h‖ ^ 2) * ‖h‖ ^ 2) := by
  have hI : Convex ℝ (Icc (0 : ℝ) T) := convex_Icc 0 T
  have huT := (hU T).2.1
  have huS := (hU T).2.2
  obtain ⟨δ, hδ, hδ'⟩ := taylor_time_eps hI hKv hF.c2 hF.dt huT huS hε
  refine ⟨δ, hδ, fun t τ ht hτ htτ hτδ y hy h hyh => ?_⟩
  by_cases hh : ‖h‖ < δ
  · have := hδ' t ht τ htτ y hy h hyh (by rwa [abs_of_nonneg hτ]) hh
    rw [abs_of_nonneg hτ] at this
    refine this.trans ?_
    have : 0 ≤ (2 * M / δ ^ 2) * ((τ + ‖h‖ ^ 2) * ‖h‖ ^ 2) := by
      have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM t ht y hy).1
      positivity
    linarith
  · rw [not_lt] at hh
    -- global bound
    have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM t ht y hy).1
    have hτI : ∀ s ∈ uIcc t (t + τ), s ∈ Icc (0 : ℝ) T := fun s hs =>
      (convex_Icc (0 : ℝ) T).ordConnected.uIcc_subset ht htτ hs
    have hA := taylor1_time_le (G := fun s => F s (y + h)) (t := t) (τ := τ)
      (c := deriv (fun s => F s y) t) (ε := 2 * M) (fun s => hF.dt (y + h) s) (fun s hs => by
        have h1 := (hM s (hτI s hs) (y + h) hyh).2.1
        have h2 := (hM t ht y hy).2.1
        calc |deriv (fun s => F s (y + h)) s - deriv (fun s => F s y) t|
            ≤ |deriv (fun s => F s (y + h)) s| + |deriv (fun s => F s y) t| := abs_sub _ _
          _ ≤ 2 * M := by linarith)
    have hB := taylor2_remainder_le (hF.c2 t) hKv hy hyh (ε := 2 * M) fun x hx _ => by
      have h1 := (hM t ht x hx).2.2.2
      have h2 := (hM t ht y hy).2.2.2
      refine le_trans (norm_sub_le (fderiv ℝ (fderiv ℝ (F t)) x) (fderiv ℝ (fderiv ℝ (F t)) y)) ?_
      linarith
    have e : F (t + τ) (y + h) - F t y - τ * deriv (fun s => F s y) t - fderiv ℝ (F t) y h
        - (1 / 2) * fderiv ℝ (fderiv ℝ (F t)) y h h
        = (F (t + τ) (y + h) - F t (y + h) - τ * deriv (fun s => F s y) t)
          + (F t (y + h) - F t y - fderiv ℝ (F t) y h
            - (1 / 2) * fderiv ℝ (fderiv ℝ (F t)) y h h) := by ring
    rw [e]
    have hglob : |(F (t + τ) (y + h) - F t (y + h) - τ * deriv (fun s => F s y) t)
          + (F t (y + h) - F t y - fderiv ℝ (F t) y h
            - (1 / 2) * fderiv ℝ (fderiv ℝ (F t)) y h h)| ≤ 2 * M * (τ + ‖h‖ ^ 2) := by
      calc _ ≤ _ := abs_add_le _ _
        _ ≤ 2 * M * |τ| + 2 * M * ‖h‖ ^ 2 := by
            have := hA
            have e2 : F (t + τ) (y + h) - F t (y + h) - τ * deriv (fun s => F s y) t
                = (fun s => F s (y + h)) (t + τ) - (fun s => F s (y + h)) t
                  - τ * deriv (fun s => F s y) t := rfl
            rw [e2]
            exact add_le_add this hB
        _ = 2 * M * (τ + ‖h‖ ^ 2) := by rw [abs_of_nonneg hτ]; ring
    refine hglob.trans ?_
    have hδ2 : 0 < δ ^ 2 := by positivity
    have : 1 ≤ ‖h‖ ^ 2 / δ ^ 2 := by
      rw [le_div_iff₀ hδ2, one_mul]
      exact pow_le_pow_left₀ hδ.le hh 2
    have hnn : 0 ≤ 2 * M * (τ + ‖h‖ ^ 2) := by positivity
    calc 2 * M * (τ + ‖h‖ ^ 2) ≤ 2 * M * (τ + ‖h‖ ^ 2) * (‖h‖ ^ 2 / δ ^ 2) :=
          le_mul_of_one_le_right hnn this
      _ = (2 * M / δ ^ 2) * ((τ + ‖h‖ ^ 2) * ‖h‖ ^ 2) := by field_simp
      _ ≤ _ := le_add_of_nonneg_left (by positivity)

end Smooth2

end Smooth

section Algebra

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma sigma_vec (σ : (Fin n → ℝ) →L[ℝ] E) (v : Fin n → ℝ) :
    σ v = ∑ j, v j • σ (Pi.single j 1) := by
  conv_lhs => rw [← Finset.univ_sum_single v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← map_smul]
  congr 1
  ext i
  simp [Pi.single_apply]

lemma P_sigma (σ : (Fin n → ℝ) →L[ℝ] E) (P : E →L[ℝ] ℝ) (v : Fin n → ℝ) :
    P (σ v) = ∑ j, P (σ (Pi.single j 1)) * v j := by
  rw [sigma_vec σ v, map_sum]
  simp [mul_comm]

lemma Q_sigma (σ : (Fin n → ℝ) →L[ℝ] E) (Q : E →L[ℝ] E →L[ℝ] ℝ) (v : Fin n → ℝ) :
    Q (σ v) (σ v) = ∑ i, ∑ j, Q (σ (Pi.single i 1)) (σ (Pi.single j 1)) * (v i * v j) := by
  conv_lhs => rw [sigma_vec σ v]
  simp only [map_sum, map_smul, sum_apply, smul_apply,
    smul_eq_mul]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Pointwise decomposition of the one-step Taylor expansion. -/
lemma step_algebra (σ : (Fin n → ℝ) →L[ℝ] E) (P : E →L[ℝ] ℝ) (Q : E →L[ℝ] E →L[ℝ] ℝ)
    (v : Fin n → ℝ) (d : E) (Fv Fu Dt τ : ℝ) :
    Fv - Fu - τ * (Dt + (1 / 2) * ∑ j, Q (σ (Pi.single j 1)) (σ (Pi.single j 1))) - P d
      = (Fv - Fu - τ * Dt - P (d + σ v) - (1 / 2) * Q (d + σ v) (d + σ v))
        + (1 / 2) * (Q d d + Q d (σ v) + Q (σ v) d)
        + (∑ j, P (σ (Pi.single j 1)) * v j
          + (1 / 2) * ∑ i, ∑ j, Q (σ (Pi.single i 1)) (σ (Pi.single j 1)) * (v i * v j)
          - (1 / 2) * τ * ∑ j, Q (σ (Pi.single j 1)) (σ (Pi.single j 1))) := by
  rw [← P_sigma σ P v, ← Q_sigma σ Q v]
  simp only [map_add, add_apply]
  ring

end Algebra

section NormMoments

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {n : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
  (W : BrownianFiltration μ n)

lemma measurable_incNorm (u v : ℝ≥0) : Measurable (W.incNorm u v) :=
  (W.measurable_incSq u v).sqrt

lemma integrable_incNorm_sq {u v : ℝ≥0} (huv : u ≤ v) :
    Integrable (fun ω => W.incNorm u v ω ^ 2) μ := by
  have : (fun ω => W.incNorm u v ω ^ 2) = fun ω => ∑ j, |W.inc j u v ω| ^ 2 := by
    ext ω; rw [W.incNorm_sq]; simp only [BrownianFiltration.incSq, sq_abs]
  rw [this]
  exact integrable_finsetSum _ fun j _ => W.integrable_abs_pow_inc j huv 2

lemma integral_incNorm_sq {u v : ℝ≥0} (huv : u ≤ v) :
    ∫ ω, W.incNorm u v ω ^ 2 ∂μ = n * ((v : ℝ) - u) := by
  have : (fun ω => W.incNorm u v ω ^ 2) = fun ω => ∑ j, (W.inc j u v ω) ^ 2 := by
    ext ω; rw [W.incNorm_sq]; rfl
  rw [this, integral_finsetSum _ fun j _ => by
    simpa only [sq_abs] using W.integrable_abs_pow_inc j huv 2]
  simp only [W.integral_inc_sq _ huv, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]

lemma integrable_incNorm_pow_four {u v : ℝ≥0} (huv : u ≤ v) :
    Integrable (fun ω => W.incNorm u v ω ^ 4) μ := by
  have hint : Integrable (fun ω => ∑ j, ((n : ℝ)) * |W.inc j u v ω| ^ 4) μ :=
    integrable_finsetSum _ fun j _ => (W.integrable_abs_pow_inc j huv 4).const_mul _
  refine hint.mono' (((measurable_incNorm W u v).pow_const 4).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ω => ?_)
  have e4 : W.incNorm u v ω ^ 4 = W.incSq u v ω ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, W.incNorm_sq]
  rw [Real.norm_eq_abs, abs_of_nonneg (by have := W.incNorm_nonneg u v ω; positivity), e4]
  have := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
    (fun _ => (1 : ℝ)) (fun j => (W.inc j u v ω) ^ 2)
  simp only [Finset.card_univ, Fintype.card_fin, one_mul, one_pow, Finset.sum_const,
    nsmul_eq_mul, mul_one] at this
  calc W.incSq u v ω ^ 2 ≤ (n : ℝ) * ∑ j, ((W.inc j u v ω) ^ 2) ^ 2 := this
    _ = _ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← pow_mul, Even.pow_abs ⟨2, rfl⟩]

lemma integrable_incNorm {u v : ℝ≥0} (huv : u ≤ v) :
    Integrable (fun ω => W.incNorm u v ω) μ := by
  refine ((integrable_incNorm_sq W huv).add (integrable_const (1 : ℝ))).mono'
    (measurable_incNorm W u v).aestronglyMeasurable (Filter.Eventually.of_forall fun ω => ?_)
  have := W.incNorm_nonneg u v ω
  rw [Real.norm_eq_abs, abs_of_nonneg this]
  show _ ≤ W.incNorm u v ω ^ 2 + 1
  nlinarith [sq_nonneg (W.incNorm u v ω - 1)]

/-- `E |ΔB| ≤ (1+n) √Δ / 2`. -/
lemma integral_incNorm_le {u v : ℝ≥0} (huv : u < v) :
    ∫ ω, W.incNorm u v ω ∂μ ≤ (1 + n) * Real.sqrt ((v : ℝ) - u) / 2 := by
  have huv' : u ≤ v := huv.le
  have hτ : 0 < (v : ℝ) - u := sub_pos.2 (NNReal.coe_lt_coe.2 huv)
  have hs : 0 < Real.sqrt ((v : ℝ) - u) := Real.sqrt_pos.2 hτ
  have hss : Real.sqrt ((v : ℝ) - u) ^ 2 = (v : ℝ) - u := Real.sq_sqrt hτ.le
  have h1 : ∫ ω, (2 * Real.sqrt ((v : ℝ) - u)) * W.incNorm u v ω ∂μ
      ≤ ∫ ω, (((v : ℝ) - u) + W.incNorm u v ω ^ 2) ∂μ := by
    refine integral_mono ((integrable_incNorm W huv').const_mul _)
      ((integrable_const _).add (integrable_incNorm_sq W huv')) fun ω => ?_
    nlinarith [sq_nonneg (W.incNorm u v ω - Real.sqrt ((v : ℝ) - u))]
  rw [integral_const_mul, integral_add (integrable_const _) (integrable_incNorm_sq W huv'),
    integral_const, integral_incNorm_sq W huv'] at h1
  simp only [probReal_univ, smul_eq_mul, one_mul] at h1
  have : Real.sqrt ((v : ℝ) - u) * (2 * ∫ ω, W.incNorm u v ω ∂μ)
      ≤ Real.sqrt ((v : ℝ) - u) * ((1 + n) * Real.sqrt ((v : ℝ) - u)) := by
    nlinarith
  have := le_of_mul_le_mul_left this hs
  linarith

/-- The Euclidean increment norm dominates the sup norm. -/
lemma norm_vec_le (u v : ℝ≥0) (ω : Ω) : ‖W.vec u v ω‖ ≤ W.incNorm u v ω := by
  refine (pi_norm_le_iff_of_nonneg (W.incNorm_nonneg u v ω)).2 fun j => ?_
  rw [Real.norm_eq_abs]
  refine Real.abs_le_sqrt ?_
  have : (W.inc j u v ω) ^ 2 ≤ W.incSq u v ω :=
    Finset.single_le_sum (f := fun j => (W.inc j u v ω) ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ j)
  exact this

end NormMoments

section StepDefs

open Set

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {n : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The part of the generator not involving the drift: `∂ₜF + ½ Σ_j D²F(σe_j, σe_j)`. -/
def gen1 (F : ℝ → E → ℝ) (σ : (Fin n → ℝ) →L[ℝ] E) (t : ℝ) (y : E) : ℝ :=
  deriv (fun s => F s y) t
    + (1 / 2) * ∑ j, fderiv ℝ (fderiv ℝ (F t)) y (σ (Pi.single j 1)) (σ (Pi.single j 1))

/-- The generator `∂ₜF + ⟨β, ∇F⟩ + ½ Σ_j D²F(σe_j, σe_j)`. -/
def genF (F : ℝ → E → ℝ) (β : ℝ → E → E) (σ : (Fin n → ℝ) →L[ℝ] E) (t : ℝ) (y : E) : ℝ :=
  gen1 F σ t y + fderiv ℝ (F t) y (β t y)

/-- Second-order Taylor remainder of `F` between `(u,y)` and `(v,y')`. -/
def Rf (F : ℝ → E → ℝ) (u v : ℝ) (y y' : E) : ℝ :=
  F v y' - F u y - (v - u) * deriv (fun s => F s y) u - fderiv ℝ (F u) y (y' - y)
    - (1 / 2) * fderiv ℝ (fderiv ℝ (F u)) y (y' - y) (y' - y)

/-- Third (non-Gaussian) part of the Taylor expansion, involving the drift increment. -/
def T3f (F : ℝ → E → ℝ) (u : ℝ) (y : E) (d B : E) : ℝ :=
  (1 / 2) * (fderiv ℝ (fderiv ℝ (F u)) y d d + fderiv ℝ (fderiv ℝ (F u)) y d B
    + fderiv ℝ (fderiv ℝ (F u)) y B d)

/-- The one-step quantity to be integrated over `A ∈ ℱ_u`. -/
def Xf (W : BrownianFiltration μ n) (Y : ℝ≥0 → Ω → E) (σ : (Fin n → ℝ) →L[ℝ] E)
    (F : ℝ → E → ℝ) (u v : ℝ≥0) (ω : Ω) : ℝ :=
  F v (Y v ω) - F u (Y u ω) - ((v : ℝ) - u) * gen1 F σ u (Y u ω)
    - fderiv ℝ (F u) (Y u ω) (DriftBM.dd W Y σ u v ω)

lemma norm_sigma_e_le (σ : (Fin n → ℝ) →L[ℝ] E) (j : Fin n) :
    ‖σ (Pi.single j (1 : ℝ))‖ ≤ ‖σ‖ := by
  refine (σ.le_opNorm _).trans ?_
  have : ‖(Pi.single j (1 : ℝ) : Fin n → ℝ)‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
    by_cases h : i = j
    · subst h; simp
    · simp [Pi.single_apply, h]
  calc ‖σ‖ * ‖(Pi.single j (1 : ℝ) : Fin n → ℝ)‖ ≤ ‖σ‖ * 1 := by gcongr
    _ = ‖σ‖ := mul_one _

lemma abs_gen1_le (σ : (Fin n → ℝ) →L[ℝ] E) {F : ℝ → E → ℝ} {t : ℝ} {y : E} {M : ℝ}
    (h1 : |deriv (fun s => F s y) t| ≤ M) (h2 : ‖fderiv ℝ (fderiv ℝ (F t)) y‖ ≤ M) :
    |gen1 F σ t y| ≤ M * (1 + n * ‖σ‖ ^ 2) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans h1
  have hj : ∀ j : Fin n, |fderiv ℝ (fderiv ℝ (F t)) y (σ (Pi.single j 1)) (σ (Pi.single j 1))|
      ≤ M * ‖σ‖ ^ 2 := fun j => by
    rw [← Real.norm_eq_abs]
    refine (ContinuousLinearMap.le_opNorm₂ _ _ _).trans ?_
    have := norm_sigma_e_le σ j
    have h3 : ‖σ (Pi.single j (1 : ℝ))‖ * ‖σ (Pi.single j (1 : ℝ))‖ ≤ ‖σ‖ * ‖σ‖ := by gcongr
    calc _ ≤ M * ‖σ (Pi.single j (1 : ℝ))‖ * ‖σ (Pi.single j (1 : ℝ))‖ := by gcongr
      _ = M * (‖σ (Pi.single j (1 : ℝ))‖ * ‖σ (Pi.single j (1 : ℝ))‖) := by ring
      _ ≤ M * (‖σ‖ * ‖σ‖) := by gcongr
      _ = _ := by ring
  unfold gen1
  have hs : |∑ j, fderiv ℝ (fderiv ℝ (F t)) y (σ (Pi.single j 1)) (σ (Pi.single j 1))|
      ≤ n * (M * ‖σ‖ ^ 2) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun j _ => hj j).trans ?_
    simp
  calc _ ≤ |deriv (fun s => F s y) t| + |(1 / 2) * ∑ j, fderiv ℝ (fderiv ℝ (F t)) y
        (σ (Pi.single j 1)) (σ (Pi.single j 1))| := abs_add_le _ _
    _ ≤ M + (1 / 2) * (n * (M * ‖σ‖ ^ 2)) := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        gcongr
    _ ≤ _ := by nlinarith [mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) (mul_nonneg hM0 (sq_nonneg ‖σ‖))]

end StepDefs

section PolyBound

lemma poly_bound {τ ε Kp M Cd s nR m4 I1 I4 : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hε : 0 ≤ ε)
    (hKp : 0 ≤ Kp) (hM : 0 ≤ M) (hCd : 0 ≤ Cd) (hs : 0 ≤ s) (hn : 0 ≤ nR) (hm4 : 0 ≤ m4)
    (hI1 : I1 ≤ (1 + nR) * Real.sqrt τ / 2) (hI4 : I4 ≤ nR ^ 2 * m4 * τ ^ 2)
    (hI1' : 0 ≤ I1) (hI4' : 0 ≤ I4) :
    (ε * (τ + 2 * Cd ^ 2 * τ ^ 2) + Kp * (τ * (2 * Cd ^ 2 * τ ^ 2) + 2 * (2 * Cd ^ 2 * τ ^ 2) ^ 2)
        + (1 / 2) * M * (Cd ^ 2 * τ ^ 2))
      + (M * Cd * τ * s) * I1
      + (ε * (2 * s ^ 2) + Kp * τ * (2 * s ^ 2)) * (nR * τ)
      + (2 * Kp * (2 * s ^ 2) ^ 2) * I4
    ≤ τ * (ε * (1 + (2 * Cd ^ 2 + 2 * s ^ 2 * nR))
        + Kp * ((2 * Cd ^ 2 + 2 * s ^ 2 * nR) + (8 * Cd ^ 4 + 8 * s ^ 4 * nR ^ 2 * m4)) * τ
        + ((1 / 2) * M * Cd ^ 2 + (1 / 2) * M * Cd * s * (1 + nR)) * Real.sqrt τ) := by
  set r := Real.sqrt τ with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 hτ
  have hrr : r ^ 2 = τ := Real.sq_sqrt hτ.le
  have hr1 : r ≤ 1 := by rw [hr]; exact Real.sqrt_le_one.2 hτ1  -- placeholder
  have hτ2 : τ ^ 2 ≤ τ := by nlinarith
  have hτ3 : τ ^ 2 ≤ τ * r := by
    have : τ ≤ r := by nlinarith
    nlinarith
  have hτ4 : τ ^ 4 ≤ τ ^ 2 := by nlinarith [sq_nonneg τ]
  have hτ3' : τ ^ 3 ≤ τ ^ 2 := by nlinarith [sq_nonneg τ]
  -- ε terms
  have e1 : ε * (τ + 2 * Cd ^ 2 * τ ^ 2) + (ε * (2 * s ^ 2)) * (nR * τ)
      ≤ τ * (ε * (1 + (2 * Cd ^ 2 + 2 * s ^ 2 * nR))) := by
    have h1 : Cd ^ 2 * τ ^ 2 ≤ Cd ^ 2 * τ := mul_le_mul_of_nonneg_left hτ2 (sq_nonneg _)
    nlinarith [mul_le_mul_of_nonneg_left h1 hε, mul_nonneg hε (mul_nonneg (sq_nonneg s) (mul_nonneg hn hτ.le))]
  have e2 : Kp * (τ * (2 * Cd ^ 2 * τ ^ 2) + 2 * (2 * Cd ^ 2 * τ ^ 2) ^ 2)
      + (Kp * τ * (2 * s ^ 2)) * (nR * τ) + (2 * Kp * (2 * s ^ 2) ^ 2) * I4
      ≤ τ * (Kp * ((2 * Cd ^ 2 + 2 * s ^ 2 * nR) + (8 * Cd ^ 4 + 8 * s ^ 4 * nR ^ 2 * m4)) * τ) := by
    have h4 : (2 * Kp * (2 * s ^ 2) ^ 2) * I4 ≤ (2 * Kp * (2 * s ^ 2) ^ 2) * (nR ^ 2 * m4 * τ ^ 2) :=
      mul_le_mul_of_nonneg_left hI4 (by positivity)
    have h5 : Kp * (τ * (2 * Cd ^ 2 * τ ^ 2) + 2 * (2 * Cd ^ 2 * τ ^ 2) ^ 2)
        ≤ Kp * ((2 * Cd ^ 2) * τ ^ 2 + (8 * Cd ^ 4) * τ ^ 2) := by
      refine mul_le_mul_of_nonneg_left ?_ hKp
      have a1 : Cd ^ 2 * τ ^ 3 ≤ Cd ^ 2 * τ ^ 2 := mul_le_mul_of_nonneg_left hτ3' (sq_nonneg _)
      have a2 : Cd ^ 4 * τ ^ 4 ≤ Cd ^ 4 * τ ^ 2 :=
        mul_le_mul_of_nonneg_left hτ4 (by positivity)
      nlinarith
    have e : τ * (Kp * ((2 * Cd ^ 2 + 2 * s ^ 2 * nR) + (8 * Cd ^ 4 + 8 * s ^ 4 * nR ^ 2 * m4)) * τ)
        = Kp * ((2 * Cd ^ 2) * τ ^ 2 + (8 * Cd ^ 4) * τ ^ 2)
          + (Kp * τ * (2 * s ^ 2)) * (nR * τ)
          + (2 * Kp * (2 * s ^ 2) ^ 2) * (nR ^ 2 * m4 * τ ^ 2) := by ring
    rw [e]
    linarith
  have e3 : (1 / 2) * M * (Cd ^ 2 * τ ^ 2) + (M * Cd * τ * s) * I1
      ≤ τ * (((1 / 2) * M * Cd ^ 2 + (1 / 2) * M * Cd * s * (1 + nR)) * r) := by
    have h1 : (M * Cd * τ * s) * I1 ≤ (M * Cd * τ * s) * ((1 + nR) * r / 2) :=
      mul_le_mul_of_nonneg_left hI1 (by positivity)
    have h2 : (1 / 2) * M * (Cd ^ 2 * τ ^ 2) ≤ (1 / 2) * M * (Cd ^ 2 * (τ * r)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hτ3 (sq_nonneg _)) (by positivity)
    nlinarith
  nlinarith [e1, e2, e3]

end PolyBound

section IneqG

/-- The polynomial majorant used for one step. -/
def Gpoly (τ ε Kp M Cd s N : ℝ) : ℝ :=
  (ε * (τ + 2 * Cd ^ 2 * τ ^ 2) + Kp * (τ * (2 * Cd ^ 2 * τ ^ 2) + 2 * (2 * Cd ^ 2 * τ ^ 2) ^ 2)
        + (1 / 2) * M * (Cd ^ 2 * τ ^ 2))
      + (M * Cd * τ * s) * N
      + (ε * (2 * s ^ 2) + Kp * τ * (2 * s ^ 2)) * N ^ 2
      + (2 * Kp * (2 * s ^ 2) ^ 2) * N ^ 4

lemma ineq_G {τ ε Kp M Cd s N hn dn bn Rv Tv : ℝ} (hτ : 0 ≤ τ) (hε : 0 ≤ ε) (hKp : 0 ≤ Kp)
    (hM : 0 ≤ M) (hCd : 0 ≤ Cd) (hs : 0 ≤ s) (hN : 0 ≤ N) (hdn0 : 0 ≤ dn) (hbn0 : 0 ≤ bn)
    (hhn0 : 0 ≤ hn) (hdn : dn ≤ Cd * τ) (hbn : bn ≤ s * N) (hhn : hn ≤ dn + bn)
    (hR : |Rv| ≤ ε * (τ + hn ^ 2) + Kp * ((τ + hn ^ 2) * hn ^ 2))
    (hT : |Tv| ≤ (1 / 2) * M * (dn ^ 2 + 2 * dn * bn)) :
    |Rv| + |Tv| ≤ Gpoly τ ε Kp M Cd s N := by
  have hp : hn ^ 2 ≤ 2 * (Cd * τ) ^ 2 + 2 * (s * N) ^ 2 := by
    have h1 : hn ≤ Cd * τ + s * N := by linarith
    nlinarith [sq_nonneg (Cd * τ - s * N), mul_nonneg hCd hτ, mul_nonneg hs hN]
  set q := 2 * (Cd * τ) ^ 2 + 2 * (s * N) ^ 2 with hq
  have hp0 : 0 ≤ hn ^ 2 := sq_nonneg _
  have h1 : ε * (τ + hn ^ 2) ≤ ε * (τ + q) := by gcongr
  have h2 : Kp * ((τ + hn ^ 2) * hn ^ 2) ≤ Kp * ((τ + q) * q) := by
    gcongr
  have h3 : (τ + q) * q ≤ τ * q + 2 * (2 * Cd ^ 2 * τ ^ 2) ^ 2 + 2 * (2 * s ^ 2) ^ 2 * N ^ 4 := by
    have : q = 2 * Cd ^ 2 * τ ^ 2 + 2 * s ^ 2 * N ^ 2 := by rw [hq]; ring
    rw [this]
    nlinarith [sq_nonneg (2 * Cd ^ 2 * τ ^ 2 - 2 * s ^ 2 * N ^ 2)]
  have h4 : Kp * ((τ + q) * q) ≤ Kp * (τ * q + 2 * (2 * Cd ^ 2 * τ ^ 2) ^ 2
      + 2 * (2 * s ^ 2) ^ 2 * N ^ 4) := mul_le_mul_of_nonneg_left h3 hKp
  have hTb : |Tv| ≤ (1 / 2) * M * (Cd ^ 2 * τ ^ 2 + 2 * Cd * τ * s * N) := by
    refine hT.trans ?_
    have : dn ^ 2 + 2 * dn * bn ≤ Cd ^ 2 * τ ^ 2 + 2 * Cd * τ * s * N := by
      have a1 : dn ^ 2 ≤ (Cd * τ) ^ 2 := pow_le_pow_left₀ hdn0 hdn 2
      have a2 : dn * bn ≤ (Cd * τ) * (s * N) := mul_le_mul hdn hbn hbn0 (by positivity)
      nlinarith
    gcongr
  have e : Gpoly τ ε Kp M Cd s N = ε * (τ + q) + Kp * (τ * q + 2 * (2 * Cd ^ 2 * τ ^ 2) ^ 2
      + 2 * (2 * s ^ 2) ^ 2 * N ^ 4) + (1 / 2) * M * (Cd ^ 2 * τ ^ 2 + 2 * Cd * τ * s * N) := by
    unfold Gpoly; rw [hq]; ring
  rw [e]
  linarith

end IneqG

section StepProb

open Set

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {n : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {W : BrownianFiltration μ n} {Y : ℝ≥0 → Ω → E} {β : ℝ → E → E} {σ : (Fin n → ℝ) →L[ℝ] E}

lemma DriftBM.sm (hY : DriftBM W Y β σ) (t : ℝ≥0) : StronglyMeasurable (Y t) :=
  (hY.adapted t).mono (W.ℱ.le t)

lemma DriftBM.sm_ℱ (hY : DriftBM W Y β σ) (t : ℝ≥0) {s : ℝ≥0} (h : t ≤ s) :
    StronglyMeasurable[W.ℱ s] (Y t) :=
  (hY.adapted t).mono (W.ℱ.mono h)

lemma Smooth2.continuous_gen1 {F : ℝ → E → ℝ} (hF : Smooth2 F) (σ : (Fin n → ℝ) →L[ℝ] E) (u : ℝ) :
    Continuous (gen1 F σ u) :=
  (hF.cT_y u).add (continuous_const.mul (continuous_finsetSum _ fun _ _ =>
    ((hF.c2_y u).clm_apply continuous_const).clm_apply continuous_const))

lemma sm_Xf (hY : DriftBM W Y β σ) {F : ℝ → E → ℝ} (hF : Smooth2 F) (u v : ℝ≥0) :
    StronglyMeasurable (Xf W Y σ F u v) := by
  have hu := hY.sm u
  have hv := hY.sm v
  have hd := hY.measurable_dd u v
  have h1 : StronglyMeasurable fun ω => F v (Y v ω) := (hF.cF_y v).comp_stronglyMeasurable hv
  have h2 : StronglyMeasurable fun ω => F u (Y u ω) := (hF.cF_y u).comp_stronglyMeasurable hu
  have h3 : StronglyMeasurable fun ω => gen1 F σ u (Y u ω) :=
    (hF.continuous_gen1 σ u).comp_stronglyMeasurable hu
  have h4 : StronglyMeasurable fun ω => fderiv ℝ (F u) (Y u ω) (DriftBM.dd W Y σ u v ω) :=
    ((((hF.c1_y u).comp continuous_fst).clm_apply continuous_snd).comp_stronglyMeasurable
      (hu.prodMk hd))
  exact ((h1.sub h2).sub (h3.const_mul _)).sub h4

lemma DriftBM.good (hY : DriftBM W Y β σ) {K : Set E} {T : ℝ≥0}
    (hrange : ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, t ≤ T → Y t ω ∈ K) :
    ∃ Cd : ℝ, 0 ≤ Cd ∧ ∀ᵐ ω ∂μ, ∀ u v : ℝ≥0, u ≤ v → v ≤ T →
      Y u ω ∈ K ∧ Y v ω ∈ K ∧ ‖DriftBM.dd W Y σ u v ω‖ ≤ Cd * ((v : ℝ) - u) := by
  obtain ⟨Cd, hCd, h⟩ := hY.ae_norm_dd_le
  refine ⟨Cd, hCd, ?_⟩
  filter_upwards [hrange, h] with ω h1 h2 u v huv hvT
  exact ⟨h1 u (huv.trans hvT), h1 v hvT, h2 u v huv⟩

lemma ae_norm_Xf_le (hY : DriftBM W Y β σ) {F : ℝ → E → ℝ} {K : Set E} {T : ℝ≥0} {M Cd : ℝ}
    (hM : FBound F K T M) {u v : ℝ≥0} (huv : u ≤ v) (hvT : v ≤ T) {ω : Ω}
    (hu : Y u ω ∈ K) (hv : Y v ω ∈ K) (hd : ‖DriftBM.dd W Y σ u v ω‖ ≤ Cd * ((v : ℝ) - u)) :
    ‖Xf W Y σ F u v ω‖ ≤ M + M + ((v : ℝ) - u) * (M * (1 + n * ‖σ‖ ^ 2)) + M * (Cd * ((v : ℝ) - u)) := by
  have hu' : (u : ℝ) ∈ Icc (0 : ℝ) T := ⟨u.coe_nonneg, NNReal.coe_le_coe.2 (huv.trans hvT)⟩
  have hv' : (v : ℝ) ∈ Icc (0 : ℝ) T := ⟨v.coe_nonneg, NNReal.coe_le_coe.2 hvT⟩
  obtain ⟨a1, a2, a3, a4⟩ := hM u hu' _ hu
  have b1 := (hM v hv' _ hv).1
  have hτ : 0 ≤ (v : ℝ) - u := sub_nonneg.2 (NNReal.coe_le_coe.2 huv)
  have hg := abs_gen1_le σ a2 a4
  have hP : |fderiv ℝ (F u) (Y u ω) (DriftBM.dd W Y σ u v ω)| ≤ M * (Cd * ((v : ℝ) - u)) := by
    rw [← Real.norm_eq_abs]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul a3 hd (norm_nonneg _) ((abs_nonneg _).trans a1))
  unfold Xf
  rw [Real.norm_eq_abs]
  calc _ ≤ |F v (Y v ω) - F u (Y u ω) - ((v : ℝ) - u) * gen1 F σ u (Y u ω)|
        + |fderiv ℝ (F u) (Y u ω) (DriftBM.dd W Y σ u v ω)| := abs_sub _ _
    _ ≤ (|F v (Y v ω) - F u (Y u ω)| + |((v : ℝ) - u) * gen1 F σ u (Y u ω)|)
        + |fderiv ℝ (F u) (Y u ω) (DriftBM.dd W Y σ u v ω)| := by
        gcongr; exact abs_sub _ _
    _ ≤ (M + M + ((v : ℝ) - u) * (M * (1 + n * ‖σ‖ ^ 2)))
        + M * (Cd * ((v : ℝ) - u)) := by
        gcongr
        · exact (abs_sub _ _).trans (add_le_add b1 a1)
        · rw [abs_mul, abs_of_nonneg hτ]; gcongr
    _ = _ := by ring

lemma integrable_Xf (hY : DriftBM W Y β σ) {F : ℝ → E → ℝ} (hF : Smooth2 F) {K : Set E} {T : ℝ≥0}
    (hrange : ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, t ≤ T → Y t ω ∈ K) {M : ℝ} (hM : FBound F K T M)
    {u v : ℝ≥0} (huv : u ≤ v) (hvT : v ≤ T) : Integrable (Xf W Y σ F u v) μ := by
  obtain ⟨Cd, hCd, hgood⟩ := hY.good hrange
  refine Integrable.of_bound (C := M + M + ((v : ℝ) - u) * (M * (1 + n * ‖σ‖ ^ 2))
    + M * (Cd * ((v : ℝ) - u))) (sm_Xf hY hF u v).aestronglyMeasurable ?_
  filter_upwards [hgood] with ω hω
  obtain ⟨h1, h2, h3⟩ := hω u v huv hvT
  exact ae_norm_Xf_le hY hM huv hvT h1 h2 h3

end StepProb

section StepMain

open Set

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {n : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {W : BrownianFiltration μ n} {Y : ℝ≥0 → Ω → E} {β : ℝ → E → E} {σ : (Fin n → ℝ) →L[ℝ] E}

/-- The mean-zero random variable of the expansion. -/
def Zf (W : BrownianFiltration μ n) (Y : ℝ≥0 → Ω → E) (σ : (Fin n → ℝ) →L[ℝ] E)
    (F : ℝ → E → ℝ) (u v : ℝ≥0) (ω : Ω) : ℝ :=
  ∑ j, fderiv ℝ (F u) (Y u ω) (σ (Pi.single j 1)) * W.inc j u v ω
    + (1 / 2) * ∑ i, ∑ j, fderiv ℝ (fderiv ℝ (F u)) (Y u ω) (σ (Pi.single i 1))
        (σ (Pi.single j 1)) * (W.inc i u v ω * W.inc j u v ω)
    - (1 / 2) * ((v : ℝ) - u) * ∑ j, fderiv ℝ (fderiv ℝ (F u)) (Y u ω) (σ (Pi.single j 1))
        (σ (Pi.single j 1))

lemma Xf_eq (F : ℝ → E → ℝ) (u v : ℝ≥0) (ω : Ω) :
    Xf W Y σ F u v ω = Rf F u v (Y u ω) (Y v ω)
      + T3f F u (Y u ω) (DriftBM.dd W Y σ u v ω) (σ (W.vec u v ω)) + Zf W Y σ F u v ω := by
  have hh : Y v ω - Y u ω = DriftBM.dd W Y σ u v ω + σ (W.vec u v ω) := by
    unfold DriftBM.dd; abel
  have := step_algebra σ (fderiv ℝ (F u) (Y u ω)) (fderiv ℝ (fderiv ℝ (F u)) (Y u ω))
    (W.vec u v ω) (DriftBM.dd W Y σ u v ω) (F v (Y v ω)) (F u (Y u ω))
    (deriv (fun s => F s (Y u ω)) u) ((v : ℝ) - u)
  unfold Xf Rf T3f Zf gen1
  rw [hh]
  exact this

lemma integral_poly4 {f : Ω → ℝ} (h1 : Integrable f μ) (h2 : Integrable (fun ω => f ω ^ 2) μ)
    (h4 : Integrable (fun ω => f ω ^ 4) μ) (c0 c1 c2 c4 : ℝ) :
    ∫ ω, (c0 + c1 * f ω + c2 * f ω ^ 2 + c4 * f ω ^ 4) ∂μ
      = c0 + c1 * ∫ ω, f ω ∂μ + c2 * ∫ ω, f ω ^ 2 ∂μ + c4 * ∫ ω, f ω ^ 4 ∂μ := by
  have i1 : Integrable (fun ω => c0 + c1 * f ω) μ := (integrable_const _).add (h1.const_mul _)
  have i2 : Integrable (fun ω => c0 + c1 * f ω + c2 * f ω ^ 2) μ := i1.add (h2.const_mul _)
  rw [integral_add i2 (h4.const_mul _), integral_add i1 (h2.const_mul _),
    integral_add (integrable_const _) (h1.const_mul _), integral_const, integral_const_mul,
    integral_const_mul, integral_const_mul]
  simp

lemma abs_T3f_le {F : ℝ → E → ℝ} {u : ℝ} {y d B : E} {M : ℝ}
    (hQ : ‖fderiv ℝ (fderiv ℝ (F u)) y‖ ≤ M) :
    |T3f F u y d B| ≤ (1 / 2) * M * (‖d‖ ^ 2 + 2 * ‖d‖ * ‖B‖) := by
  have hM0 : 0 ≤ M := (ContinuousLinearMap.opNorm_nonneg _).trans hQ
  have key : ∀ a b : E, |fderiv ℝ (fderiv ℝ (F u)) y a b| ≤ M * (‖a‖ * ‖b‖) := fun a b => by
    rw [← Real.norm_eq_abs]
    refine (ContinuousLinearMap.le_opNorm₂ _ _ _).trans ?_
    calc _ ≤ M * ‖a‖ * ‖b‖ := by gcongr
      _ = _ := by ring
  unfold T3f
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have h1 := key d d
  have h2 := key d B
  have h3 := key B d
  have := abs_add_le (fderiv ℝ (fderiv ℝ (F u)) y d d + fderiv ℝ (fderiv ℝ (F u)) y d B)
    (fderiv ℝ (fderiv ℝ (F u)) y B d)
  have := abs_add_le (fderiv ℝ (fderiv ℝ (F u)) y d d) (fderiv ℝ (fderiv ℝ (F u)) y d B)
  nlinarith

theorem step_bound (hY : DriftBM W Y β σ) {F : ℝ → E → ℝ} (hF : Smooth2 F) {K : Set E} {T : ℝ≥0}
    (hrange : ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, t ≤ T → Y t ω ∈ K) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : FBound F K T M) :
    ∃ c₁ c₂ c₃ : ℝ, 0 ≤ c₁ ∧ 0 ≤ c₂ ∧ 0 ≤ c₃ ∧
      ∀ ε Kp δ : ℝ, 0 ≤ ε → 0 ≤ Kp →
        (∀ u v : ℝ≥0, u ≤ v → v ≤ T → (v : ℝ) - u < δ → ∀ y ∈ K, ∀ y' ∈ K,
          |Rf F u v y y'| ≤ ε * (((v : ℝ) - u) + ‖y' - y‖ ^ 2)
            + Kp * ((((v : ℝ) - u) + ‖y' - y‖ ^ 2) * ‖y' - y‖ ^ 2)) →
        ∀ u v : ℝ≥0, u < v → v ≤ T → (v : ℝ) - u < δ → (v : ℝ) - u ≤ 1 →
          ∀ A : Set Ω, MeasurableSet[W.ℱ u] A →
            |∫ ω in A, Xf W Y σ F u v ω ∂μ|
              ≤ ((v : ℝ) - u) * (ε * (1 + c₁) + Kp * (c₁ + c₂) * ((v : ℝ) - u)
                + c₃ * Real.sqrt ((v : ℝ) - u)) := by
  obtain ⟨Cd, hCd, hgood⟩ := hY.good hrange
  set s := ‖σ‖ with hs
  have hs0 : 0 ≤ s := norm_nonneg _
  have hm4 : 0 ≤ gmom 4 := gmom_nonneg 4
  refine ⟨2 * Cd ^ 2 + 2 * s ^ 2 * n, 8 * Cd ^ 4 + 8 * s ^ 4 * (n : ℝ) ^ 2 * gmom 4,
    (1 / 2) * M * Cd ^ 2 + (1 / 2) * M * Cd * s * (1 + n), by positivity, by positivity,
    by positivity, ?_⟩
  intro ε Kp δ hε hKp hR u v huv hvT hδ hτ1 A hA
  have huv' : u ≤ v := huv.le
  set τ := (v : ℝ) - u with hτdef
  have hτ : 0 < τ := sub_pos.2 (NNReal.coe_lt_coe.2 huv)
  have hAm : MeasurableSet A := W.ℱ.le u _ hA
  -- the mean-zero part
  have hu' : (u : ℝ) ∈ Icc (0 : ℝ) T := ⟨u.coe_nonneg, NNReal.coe_le_coe.2 (huv'.trans hvT)⟩
  have hcm : ∀ j : Fin n, Measurable[W.ℱ u]
      (fun ω => fderiv ℝ (F u) (Y u ω) (σ (Pi.single j 1))) := fun j =>
    (((hF.c1_y u).clm_apply continuous_const).comp_stronglyMeasurable (hY.adapted u)).measurable
  have hccm : ∀ i j : Fin n, Measurable[W.ℱ u]
      (fun ω => fderiv ℝ (fderiv ℝ (F u)) (Y u ω) (σ (Pi.single i 1)) (σ (Pi.single j 1))) :=
    fun i j =>
    ((((hF.c2_y u).clm_apply continuous_const).clm_apply continuous_const).comp_stronglyMeasurable
      (hY.adapted u)).measurable
  have hu1 : ∀ᵐ ω ∂μ, Y u ω ∈ K := by
    filter_upwards [hrange] with ω h using h u (huv'.trans hvT)
  have hCb : ∀ j : Fin n, ∀ᵐ ω ∂μ,
      |fderiv ℝ (F u) (Y u ω) (σ (Pi.single j 1))| ≤ M * (s + s ^ 2) := fun j => by
    filter_upwards [hu1] with ω hω
    obtain ⟨-, -, a3, -⟩ := hM u hu' _ hω
    rw [← Real.norm_eq_abs]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    calc _ ≤ M * s := mul_le_mul a3 (norm_sigma_e_le σ j) (norm_nonneg _) hM0
      _ ≤ _ := by nlinarith [mul_nonneg hM0 (sq_nonneg s)]
  have hCCb : ∀ i j : Fin n, ∀ᵐ ω ∂μ,
      |fderiv ℝ (fderiv ℝ (F u)) (Y u ω) (σ (Pi.single i 1)) (σ (Pi.single j 1))|
        ≤ M * (s + s ^ 2) := fun i j => by
    filter_upwards [hu1] with ω hω
    obtain ⟨-, -, -, a4⟩ := hM u hu' _ hω
    rw [← Real.norm_eq_abs]
    refine (ContinuousLinearMap.le_opNorm₂ _ _ _).trans ?_
    have h1 := norm_sigma_e_le σ i
    have h2 := norm_sigma_e_le σ j
    calc _ ≤ M * s * s := by
          gcongr
      _ ≤ _ := by nlinarith [mul_nonneg hM0 hs0, mul_nonneg hM0 (sq_nonneg s)]
  have hZ0 : ∫ ω in A, Zf W Y σ F u v ω ∂μ = 0 :=
    setIntegral_zero_mean W huv' hA
      (fun j ω => fderiv ℝ (F u) (Y u ω) (σ (Pi.single j 1)))
      (fun i j ω => fderiv ℝ (fderiv ℝ (F u)) (Y u ω) (σ (Pi.single i 1)) (σ (Pi.single j 1)))
      hcm hccm hCb hCCb
  have hZi : Integrable (Zf W Y σ F u v) μ := by
    have i1 : ∀ j : Fin n, Integrable (fun ω =>
        fderiv ℝ (F u) (Y u ω) (σ (Pi.single j 1)) * W.inc j u v ω) μ := fun j => by
      simpa only [Set.indicator_univ] using
        integrable_cond_mul_inc W huv' (A := univ) MeasurableSet.univ (hcm j) (hCb j) j
    have i2 : ∀ i j : Fin n, Integrable (fun ω =>
        fderiv ℝ (fderiv ℝ (F u)) (Y u ω) (σ (Pi.single i 1)) (σ (Pi.single j 1))
          * (W.inc i u v ω * W.inc j u v ω)) μ := fun i j => by
      simpa only [Set.indicator_univ] using
        integrable_cond_mul_inc2 W huv' (A := univ) MeasurableSet.univ (hccm i j) (hCCb i j) i j
    have i3 : ∀ j : Fin n, Integrable (fun ω =>
        fderiv ℝ (fderiv ℝ (F u)) (Y u ω) (σ (Pi.single j 1)) (σ (Pi.single j 1))) μ := fun j => by
      simpa only [Set.indicator_univ] using
        integrable_indicator_bdd W (A := univ) MeasurableSet.univ (hccm j j) (hCCb j j)
    unfold Zf
    exact ((integrable_finsetSum _ fun j _ => i1 j).add
      ((integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => i2 i j).const_mul _)).sub
      ((integrable_finsetSum _ fun j _ => i3 j).const_mul _)
  have hXi := integrable_Xf hY hF hrange hM huv' hvT
  have hXZ : ∫ ω in A, Xf W Y σ F u v ω ∂μ = ∫ ω in A, (Xf W Y σ F u v ω - Zf W Y σ F u v ω) ∂μ := by
    rw [integral_sub hXi.integrableOn hZi.integrableOn, hZ0, sub_zero]
  rw [hXZ]
  have hI1 := integral_incNorm_le W huv
  have hI4 := W.integral_incNorm_pow_four_le huv'
  have hI2 := integral_incNorm_sq W huv'
  have hNi := integrable_incNorm W huv'
  have hN2 := integrable_incNorm_sq W huv'
  have hN4 := integrable_incNorm_pow_four W huv'
  set G : Ω → ℝ := fun ω => Gpoly τ ε Kp M Cd s (W.incNorm u v ω) with hG
  have hint : ∫ ω, G ω ∂μ = _ := integral_poly4 hNi hN2 hN4 _ _ _ _
  have hGi : Integrable G μ := by
    exact (((integrable_const _).add (hNi.const_mul _)).add (hN2.const_mul _)).add
      (hN4.const_mul _)
  have hpt : ∀ᵐ ω ∂μ, |Xf W Y σ F u v ω - Zf W Y σ F u v ω| ≤ G ω := by
    filter_upwards [hgood] with ω hω
    obtain ⟨hyu, hyv, hdd⟩ := hω u v huv' hvT
    have hX : Xf W Y σ F u v ω - Zf W Y σ F u v ω
        = Rf F u v (Y u ω) (Y v ω)
          + T3f F u (Y u ω) (DriftBM.dd W Y σ u v ω) (σ (W.vec u v ω)) := by
      rw [Xf_eq]; ring
    rw [hX]
    refine (abs_add_le _ _).trans ?_
    have hh : Y v ω - Y u ω = DriftBM.dd W Y σ u v ω + σ (W.vec u v ω) := by
      unfold DriftBM.dd; abel
    have hN0 := W.incNorm_nonneg u v ω
    have hbn : ‖σ (W.vec u v ω)‖ ≤ s * W.incNorm u v ω :=
      (σ.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_vec_le W u v ω) hs0)
    refine ineq_G hτ.le hε hKp hM0 hCd hs0 hN0 (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
      hdd hbn ?_ (hR u v huv' hvT hδ _ hyu _ hyv) (abs_T3f_le (hM u hu' _ hyu).2.2.2)
    rw [hh]; exact norm_add_le _ _
  have hXZi : Integrable (fun ω => Xf W Y σ F u v ω - Zf W Y σ F u v ω) μ := hXi.sub hZi
  have hI1' : 0 ≤ ∫ ω, W.incNorm u v ω ∂μ := integral_nonneg fun ω => W.incNorm_nonneg u v ω
  have hI4' : 0 ≤ ∫ ω, W.incNorm u v ω ^ 4 ∂μ :=
    integral_nonneg fun ω => by have := W.incNorm_nonneg u v ω; positivity
  calc |∫ ω in A, (Xf W Y σ F u v ω - Zf W Y σ F u v ω) ∂μ|
      ≤ ∫ ω in A, |Xf W Y σ F u v ω - Zf W Y σ F u v ω| ∂μ := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (μ := μ.restrict A) (fun ω => Xf W Y σ F u v ω - Zf W Y σ F u v ω)
    _ ≤ ∫ ω, |Xf W Y σ F u v ω - Zf W Y σ F u v ω| ∂μ :=
        setIntegral_le_integral hXZi.abs (Filter.Eventually.of_forall fun _ => abs_nonneg _)
    _ ≤ ∫ ω, G ω ∂μ := integral_mono_ae hXZi.abs hGi hpt
    _ = _ := hint
    _ ≤ _ := by
        rw [hI2]
        exact poly_bound hτ hτ1 hε hKp hM0 hCd hs0 (Nat.cast_nonneg n) hm4 hI1 hI4 hI1' hI4'

end StepMain

section Partition

/-- Uniform partition points `s + i (t - s) / m`. -/
def pt (s t : ℝ≥0) (m i : ℕ) : ℝ≥0 := s + i * ((t - s) / m)

lemma coe_pt {s t : ℝ≥0} (hst : s ≤ t) (m i : ℕ) :
    (pt s t m i : ℝ) = s + i * (((t : ℝ) - s) / m) := by
  simp [pt, NNReal.coe_sub hst]

lemma pt_zero (s t : ℝ≥0) (m : ℕ) : pt s t m 0 = s := by simp [pt]

lemma pt_le_succ (s t : ℝ≥0) (m i : ℕ) : pt s t m i ≤ pt s t m (i + 1) := by
  unfold pt
  gcongr
  exact le_self_add

lemma pt_succ_sub {s t : ℝ≥0} (hst : s ≤ t) (m i : ℕ) :
    (pt s t m (i + 1) : ℝ) - pt s t m i = ((t : ℝ) - s) / m := by
  rw [coe_pt hst, coe_pt hst]; push_cast; ring

lemma pt_le {s t : ℝ≥0} (hst : s ≤ t) {m : ℕ} (hm : 0 < m) {i : ℕ} (hi : i ≤ m) :
    pt s t m i ≤ t := by
  have hm' : (m : ℝ≥0) ≠ 0 := by exact_mod_cast hm.ne'
  calc pt s t m i ≤ pt s t m m := by
        unfold pt; gcongr
    _ = t := by
        unfold pt
        rw [mul_div_cancel₀ _ hm']
        exact add_tsub_cancel_of_le hst

lemma pt_m {s t : ℝ≥0} (hst : s ≤ t) {m : ℕ} (hm : 0 < m) : pt s t m m = t := by
  have hm' : (m : ℝ≥0) ≠ 0 := by exact_mod_cast hm.ne'
  unfold pt
  rw [mul_div_cancel₀ _ hm']
  exact add_tsub_cancel_of_le hst

lemma pt_mono_left {s t : ℝ≥0} (m i : ℕ) : s ≤ pt s t m i := le_self_add

end Partition

section Hsum

open Set

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {n : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {W : BrownianFiltration μ n} {Y : ℝ≥0 → Ω → E} {β : ℝ → E → E} {σ : (Fin n → ℝ) →L[ℝ] E}

/-- The deterministic part of the one-step increment. -/
def Hf (W : BrownianFiltration μ n) (Y : ℝ≥0 → Ω → E) (σ : (Fin n → ℝ) →L[ℝ] E)
    (F : ℝ → E → ℝ) (u v : ℝ≥0) (ω : Ω) : ℝ :=
  ((v : ℝ) - u) * gen1 F σ u (Y u ω) + fderiv ℝ (F u) (Y u ω) (DriftBM.dd W Y σ u v ω)

lemma Xf_eq_sub (F : ℝ → E → ℝ) (u v : ℝ≥0) (ω : Ω) :
    Xf W Y σ F u v ω = F v (Y v ω) - F u (Y u ω) - Hf W Y σ F u v ω := by
  unfold Xf Hf; ring

lemma Smooth2.continuous_gen1' {F : ℝ → E → ℝ} (hF : Smooth2 F) (σ : (Fin n → ℝ) →L[ℝ] E) :
    Continuous fun p : ℝ × E => gen1 F σ p.1 p.2 :=
  hF.cT.add (continuous_const.mul (continuous_finsetSum _ fun _ _ =>
    (hF.c2'.clm_apply continuous_const).clm_apply continuous_const))

lemma DriftBM.continuous_path (hY : DriftBM W Y β σ) (ω : Ω) :
    Continuous fun r : ℝ => Y r.toNNReal ω :=
  (hY.cont ω).comp continuous_real_toNNReal

lemma Hsum_tendsto (hY : DriftBM W Y β σ) {F : ℝ → E → ℝ} (hF : Smooth2 F) {s t : ℝ≥0}
    (hst : s ≤ t) {ω : Ω}
    (hω : ∀ u v : ℝ≥0, u ≤ v → DriftBM.dd W Y σ u v ω = ∫ r in (u : ℝ)..v, β r (Y r.toNNReal ω)) :
    Tendsto (fun m : ℕ => ∑ i ∈ Finset.range m, Hf W Y σ F (pt s t m i) (pt s t m (i + 1)) ω)
      atTop (𝓝 (∫ r in (s : ℝ)..t, genF F β σ r (Y r.toNNReal ω))) := by
  set f : ℝ → ℝ → ℝ := fun x r => gen1 F σ x (Y x.toNNReal ω)
    + fderiv ℝ (F x) (Y x.toNNReal ω) (β r (Y r.toNNReal ω)) with hf
  have hpath : Continuous fun x : ℝ => Y x.toNNReal ω := hY.continuous_path ω
  have hcont : Continuous (Function.uncurry f) := by
    have h1 : Continuous fun p : ℝ × ℝ => gen1 F σ p.1 (Y p.1.toNNReal ω) :=
      (hF.continuous_gen1' σ).comp (continuous_fst.prodMk (hpath.comp continuous_fst))
    have h2 : Continuous fun p : ℝ × ℝ => fderiv ℝ (F p.1) (Y p.1.toNNReal ω) :=
      hF.c1.comp (continuous_fst.prodMk (hpath.comp continuous_fst))
    have h3 : Continuous fun p : ℝ × ℝ => β p.2 (Y p.2.toNNReal ω) :=
      hY.β_cont.comp (continuous_snd.prodMk (hpath.comp continuous_snd))
    exact h1.add (h2.clm_apply h3)
  have := riemann2 hcont (a := (s : ℝ)) (b := t) (by exact_mod_cast hst)
  have e : (fun m : ℕ => ∑ i ∈ Finset.range m, Hf W Y σ F (pt s t m i) (pt s t m (i + 1)) ω)
      = fun m : ℕ => ∑ i ∈ Finset.range m,
        ∫ r in ((s : ℝ) + i * (((t : ℝ) - s) / m))..((s : ℝ) + (i + 1) * (((t : ℝ) - s) / m)),
          f ((s : ℝ) + i * (((t : ℝ) - s) / m)) r := by
    ext m
    refine Finset.sum_congr rfl fun i _ => ?_
    have ha0 : (s : ℝ) + i * (((t : ℝ) - s) / m) = (pt s t m i : ℝ) := (coe_pt hst m i).symm
    have ha1 : (s : ℝ) + (i + 1) * (((t : ℝ) - s) / m) = (pt s t m (i + 1) : ℝ) := by
      rw [coe_pt hst]; push_cast; ring
    rw [ha0, ha1]
    have hint : IntervalIntegrable (fun r : ℝ => β r (Y r.toNNReal ω)) volume
        (pt s t m i : ℝ) (pt s t m (i + 1) : ℝ) :=
      (hY.β_cont.comp (continuous_id.prodMk hpath)).intervalIntegrable _ _
    have hc1 : Continuous fun r : ℝ => fderiv ℝ (F (pt s t m i : ℝ)) (Y (pt s t m i) ω)
        (β r (Y r.toNNReal ω)) :=
      continuous_const.clm_apply (hY.β_cont.comp (continuous_id.prodMk hpath))
    simp only [hf, Real.toNNReal_coe]
    rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
      (hc1.intervalIntegrable _ _), intervalIntegral.integral_const,
      ContinuousLinearMap.intervalIntegral_comp_comm _ hint]
    unfold Hf
    rw [hω _ _ (pt_le_succ s t m i), smul_eq_mul]
  rw [e]
  exact this

end Hsum

section Lint

open Set

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {n : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {W : BrownianFiltration μ n} {Y : ℝ≥0 → Ω → E} {β : ℝ → E → E} {σ : (Fin n → ℝ) →L[ℝ] E}

lemma sm_Hf (hY : DriftBM W Y β σ) {F : ℝ → E → ℝ} (hF : Smooth2 F) (u v : ℝ≥0) :
    StronglyMeasurable (Hf W Y σ F u v) := by
  have hu := hY.sm u
  have hd := hY.measurable_dd u v
  have h3 : StronglyMeasurable fun ω => gen1 F σ u (Y u ω) :=
    (hF.continuous_gen1 σ u).comp_stronglyMeasurable hu
  have h4 : StronglyMeasurable fun ω => fderiv ℝ (F u) (Y u ω) (DriftBM.dd W Y σ u v ω) :=
    ((((hF.c1_y u).comp continuous_fst).clm_apply continuous_snd).comp_stronglyMeasurable
      (hu.prodMk hd))
  exact (h3.const_mul _).add h4

lemma ae_norm_Hf_le {F : ℝ → E → ℝ} {K : Set E} {T : ℝ≥0} {M Cd : ℝ}
    (hM : FBound F K T M) {u v : ℝ≥0} (huv : u ≤ v) (hvT : v ≤ T) {ω : Ω}
    (hu : Y u ω ∈ K) (hd : ‖DriftBM.dd W Y σ u v ω‖ ≤ Cd * ((v : ℝ) - u)) :
    ‖Hf W Y σ F u v ω‖ ≤ ((v : ℝ) - u) * (M * (1 + n * ‖σ‖ ^ 2)) + M * (Cd * ((v : ℝ) - u)) := by
  have hu' : (u : ℝ) ∈ Icc (0 : ℝ) T := ⟨u.coe_nonneg, NNReal.coe_le_coe.2 (huv.trans hvT)⟩
  obtain ⟨a1, a2, a3, a4⟩ := hM u hu' _ hu
  have hτ : 0 ≤ (v : ℝ) - u := sub_nonneg.2 (NNReal.coe_le_coe.2 huv)
  have hg := abs_gen1_le σ a2 a4
  have hP : |fderiv ℝ (F u) (Y u ω) (DriftBM.dd W Y σ u v ω)| ≤ M * (Cd * ((v : ℝ) - u)) := by
    rw [← Real.norm_eq_abs]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul a3 hd (norm_nonneg _) ((abs_nonneg _).trans a1))
  unfold Hf
  rw [Real.norm_eq_abs]
  refine (abs_add_le _ _).trans (add_le_add ?_ hP)
  rw [abs_mul, abs_of_nonneg hτ]
  gcongr

/-- Riemann-sum approximation of the time integral of the generator along the path. -/
lemma Lint_tendsto (hY : DriftBM W Y β σ) {F : ℝ → E → ℝ} (hF : Smooth2 F) {u v : ℝ≥0}
    (huv : u ≤ v) (ω : Ω) :
    Tendsto (fun m : ℕ => ∑ i ∈ Finset.range m,
      (((pt u v m (i + 1) : ℝ≥0) : ℝ) - (pt u v m i : ℝ≥0)) * genF F β σ (pt u v m i : ℝ≥0)
        (Y (pt u v m i) ω)) atTop (𝓝 (∫ r in (u : ℝ)..v, genF F β σ r (Y r.toNNReal ω))) := by
  have hpath : Continuous fun x : ℝ => Y x.toNNReal ω := hY.continuous_path ω
  set f : ℝ → ℝ → ℝ := fun x _ => genF F β σ x (Y x.toNNReal ω) with hf
  have hcont : Continuous (Function.uncurry f) := by
    have : Continuous fun p : ℝ × E => genF F β σ p.1 p.2 :=
      (hF.continuous_gen1' σ).add (hF.c1.clm_apply hY.β_cont)
    exact this.comp ((continuous_fst).prodMk (hpath.comp continuous_fst))
  have := riemann2 hcont (a := (u : ℝ)) (b := v) (by exact_mod_cast huv)
  have e : (fun m : ℕ => ∑ i ∈ Finset.range m,
      (((pt u v m (i + 1) : ℝ≥0) : ℝ) - (pt u v m i : ℝ≥0)) * genF F β σ (pt u v m i : ℝ≥0)
        (Y (pt u v m i) ω))
      = fun m : ℕ => ∑ i ∈ Finset.range m,
        ∫ r in ((u : ℝ) + i * (((v : ℝ) - u) / m))..((u : ℝ) + (i + 1) * (((v : ℝ) - u) / m)),
          f ((u : ℝ) + i * (((v : ℝ) - u) / m)) r := by
    ext m
    refine Finset.sum_congr rfl fun i _ => ?_
    have ha0 : (u : ℝ) + i * (((v : ℝ) - u) / m) = (pt u v m i : ℝ) := (coe_pt huv m i).symm
    have ha1 : (u : ℝ) + (i + 1) * (((v : ℝ) - u) / m) = (pt u v m (i + 1) : ℝ) := by
      rw [coe_pt huv]; push_cast; ring
    rw [ha0, ha1]
    simp only [hf, Real.toNNReal_coe, intervalIntegral.integral_const, smul_eq_mul]
  rw [e]
  exact this

end Lint

section Lint2

open Set

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {n : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {W : BrownianFiltration μ n} {Y : ℝ≥0 → Ω → E} {β : ℝ → E → E} {σ : (Fin n → ℝ) →L[ℝ] E}

lemma Smooth2.continuous_genF_y {F : ℝ → E → ℝ} (hF : Smooth2 F) {β : ℝ → E → E}
    (hβ : Continuous (Function.uncurry β)) (σ : (Fin n → ℝ) →L[ℝ] E) (x : ℝ) :
    Continuous (genF F β σ x) := by
  show Continuous fun y => gen1 F σ x y + fderiv ℝ (F x) y (β x y)
  have h1 : Continuous fun y => gen1 F σ x y := hF.continuous_gen1 σ x
  have h2 : Continuous fun y => fderiv ℝ (F x) y (β x y) :=
    (hF.c1_y x).clm_apply (hβ.comp (Continuous.prodMk_right x))
  exact h1.add h2

/-- The pathwise time integral of the generator is `ℱ_v`-measurable. -/
lemma sm_Lint (hY : DriftBM W Y β σ) {F : ℝ → E → ℝ} (hF : Smooth2 F) {u v : ℝ≥0}
    (huv : u ≤ v) :
    StronglyMeasurable[W.ℱ v] (fun ω => ∫ r in (u : ℝ)..v, genF F β σ r (Y r.toNNReal ω)) := by
  refine stronglyMeasurable_of_tendsto (m := W.ℱ v) (atTop : Filter ℕ)
    (f := fun (m : ℕ) (ω : Ω) => ∑ i ∈ Finset.range m,
      (((pt u v m (i + 1) : ℝ≥0) : ℝ) - (pt u v m i : ℝ≥0)) * genF F β σ (pt u v m i : ℝ≥0)
        (Y (pt u v m i) ω)) (fun m => ?_) ?_
  · refine Finset.stronglyMeasurable_fun_sum _ fun i hi => ?_
    have hi' : i < m := Finset.mem_range.1 hi
    have hle : pt u v m i ≤ v := pt_le huv (by omega) hi'.le
    exact (((hF.continuous_genF_y hY.β_cont σ _).comp_stronglyMeasurable
      (hY.sm_ℱ (pt u v m i) hle))).const_mul _
  · exact tendsto_pi_nhds.2 fun ω => Lint_tendsto hY hF huv ω

lemma ae_norm_Lint_le (hY : DriftBM W Y β σ) {F : ℝ → E → ℝ} {K : Set E} {T : ℝ≥0} {M Cβ : ℝ}
    (hM : FBound F K T M) (hCβ : ∀ r y, ‖β r y‖ ≤ Cβ) {u v : ℝ≥0} (huv : u ≤ v) (hvT : v ≤ T)
    {ω : Ω} (hω : ∀ t : ℝ≥0, t ≤ T → Y t ω ∈ K) :
    ‖∫ r in (u : ℝ)..v, genF F β σ r (Y r.toNNReal ω)‖
      ≤ (M * (1 + n * ‖σ‖ ^ 2) + M * Cβ) * ((v : ℝ) - u) := by
  have hv0 : (0 : ℝ) ≤ u := u.coe_nonneg
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (u : ℝ)) (b := v)
    (f := fun r : ℝ => genF F β σ r (Y r.toNNReal ω))
    (C := M * (1 + n * ‖σ‖ ^ 2) + M * Cβ) (fun r hr => by
      rw [Set.uIoc_of_le (NNReal.coe_le_coe.2 huv)] at hr
      have hr0 : 0 ≤ r := hv0.trans hr.1.le
      have hrT : r.toNNReal ≤ T := by
        rw [Real.toNNReal_le_iff_le_coe]; exact hr.2.trans (NNReal.coe_le_coe.2 hvT)
      have hrI : r ∈ Icc (0 : ℝ) T := ⟨hr0, hr.2.trans (NNReal.coe_le_coe.2 hvT)⟩
      obtain ⟨a1, a2, a3, a4⟩ := hM r hrI _ (hω _ hrT)
      have hg := abs_gen1_le σ a2 a4
      have hP : |fderiv ℝ (F r) (Y r.toNNReal ω) (β r (Y r.toNNReal ω))| ≤ M * Cβ := by
        rw [← Real.norm_eq_abs]
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul a3 (hCβ _ _) (norm_nonneg _) ((abs_nonneg _).trans a1))
      unfold genF
      rw [Real.norm_eq_abs]
      exact (abs_add_le _ _).trans (add_le_add hg hP))
  rwa [abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 huv))] at this

lemma integrable_Lint (hY : DriftBM W Y β σ) {F : ℝ → E → ℝ} (hF : Smooth2 F) {K : Set E}
    {T : ℝ≥0} (hrange : ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, t ≤ T → Y t ω ∈ K) {M : ℝ} (hM : FBound F K T M)
    {u v : ℝ≥0} (huv : u ≤ v) (hvT : v ≤ T) :
    Integrable (fun ω => ∫ r in (u : ℝ)..v, genF F β σ r (Y r.toNNReal ω)) μ := by
  obtain ⟨Cβ, hCβ⟩ := hY.β_bdd
  refine Integrable.of_bound ((sm_Lint hY hF huv).mono (W.ℱ.le v)).aestronglyMeasurable
    ((M * (1 + n * ‖σ‖ ^ 2) + M * Cβ) * ((v : ℝ) - u)) ?_
  filter_upwards [hrange] with ω hω
  exact ae_norm_Lint_le hY hM hCβ huv hvT hω

end Lint2

section Main

open Set

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {n : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {W : BrownianFiltration μ n} {Y : ℝ≥0 → Ω → E} {β : ℝ → E → E} {σ : (Fin n → ℝ) →L[ℝ] E}

lemma integrable_F_path (hY : DriftBM W Y β σ) {F : ℝ → E → ℝ} (hF : Smooth2 F) {K : Set E}
    {T : ℝ≥0} (hrange : ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, t ≤ T → Y t ω ∈ K) {M : ℝ} (hM : FBound F K T M)
    {t : ℝ≥0} (htT : t ≤ T) : Integrable (fun ω => F t (Y t ω)) μ := by
  refine Integrable.of_bound (((hF.cF_y t).comp_stronglyMeasurable (hY.sm t))).aestronglyMeasurable
    M ?_
  filter_upwards [hrange] with ω hω
  rw [Real.norm_eq_abs]
  exact (hM t ⟨t.coe_nonneg, NNReal.coe_le_coe.2 htT⟩ _ (hω t htT)).1

theorem gmt_increment (hY : DriftBM W Y β σ) {F : ℝ → E → ℝ} (hF : Smooth2 F) {K : Set E}
    (hKc : Smooth2.Unif F K) (hKv : Convex ℝ K) {T : ℝ≥0}
    (hrange : ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, t ≤ T → Y t ω ∈ K) {s t : ℝ≥0} (hst : s ≤ t) (htT : t ≤ T)
    {A : Set Ω} (hA : MeasurableSet[W.ℱ s] A) :
    ∫ ω in A, (F t (Y t ω) - F s (Y s ω)
      - ∫ r in (s : ℝ)..t, genF F β σ r (Y r.toNNReal ω)) ∂μ = 0 := by
  rcases hst.eq_or_lt with rfl | hlt
  · simp
  have hAm : MeasurableSet A := W.ℱ.le s _ hA
  obtain ⟨M, hM0, hM⟩ := hF.exists_bound hKc T
  obtain ⟨c₁, c₂, c₃, hc1, hc2, hc3, hstep⟩ := step_bound hY hF hrange hM0 hM
  obtain ⟨Cd, hCd, hgood⟩ := hY.good hrange
  have hsT : s ≤ T := hst.trans htT
  have hGt := integrable_F_path hY hF hrange hM htT
  have hGs := integrable_F_path hY hF hrange hM hsT
  have hLi := integrable_Lint hY hF hrange hM hst htT
  have hts : (0 : ℝ) < (t : ℝ) - s := sub_pos.2 (NNReal.coe_lt_coe.2 hlt)
  -- Riemann sums `Φ m`
  set Φ : ℕ → Ω → ℝ := fun m ω => ∑ i ∈ Finset.range m,
    Hf W Y σ F (pt s t m i) (pt s t m (i + 1)) ω with hΦ
  set CΦ : ℝ := ((t : ℝ) - s) * (M * (1 + n * ‖σ‖ ^ 2) + M * Cd) with hCΦ
  have hΦlim : ∀ᵐ ω ∂μ, Tendsto (fun m => Φ m ω) atTop
      (𝓝 (∫ r in (s : ℝ)..t, genF F β σ r (Y r.toNNReal ω))) := by
    filter_upwards [hY.ae_dd_eq] with ω hω
    exact Hsum_tendsto hY hF hst (fun u v huv => hω u v huv)
  have hΦb : ∀ m, ∀ᵐ ω ∂μ, ‖Φ m ω‖ ≤ CΦ := fun m => by
    filter_upwards [hgood] with ω hω
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp only [hΦ, Finset.range_zero, Finset.sum_empty, norm_zero]
      have : 0 ≤ M * (1 + n * ‖σ‖ ^ 2) + M * Cd := by positivity
      rw [hCΦ]; positivity
    · have hτ : (0 : ℝ) ≤ ((t : ℝ) - s) / m := by positivity
      refine (norm_sum_le _ _).trans ?_
      calc ∑ i ∈ Finset.range m, ‖Hf W Y σ F (pt s t m i) (pt s t m (i + 1)) ω‖
          ≤ ∑ i ∈ Finset.range m, (((t : ℝ) - s) / m * (M * (1 + n * ‖σ‖ ^ 2))
              + M * (Cd * (((t : ℝ) - s) / m))) := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hi' : i < m := Finset.mem_range.1 hi
            have hv := pt_le hst hm (Nat.succ_le_of_lt hi')
            have hd := hω (pt s t m i) (pt s t m (i + 1)) (pt_le_succ s t m i) (hv.trans htT)
            have := ae_norm_Hf_le (σ := σ) hM (pt_le_succ s t m i) (hv.trans htT) hd.1 hd.2.2
            rwa [pt_succ_sub hst] at this
        _ = CΦ := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hCΦ]
            have : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
            field_simp
  have hΦm : ∀ m, StronglyMeasurable (Φ m) := fun m =>
    Finset.stronglyMeasurable_fun_sum _ fun i _ => sm_Hf hY hF _ _
  have hΦi : ∀ m, Integrable (Φ m) μ := fun m =>
    Integrable.of_bound (hΦm m).aestronglyMeasurable CΦ (hΦb m)
  have hDCT : Tendsto (fun m => ∫ ω in A, Φ m ω ∂μ) atTop
      (𝓝 (∫ ω in A, (∫ r in (s : ℝ)..t, genF F β σ r (Y r.toNNReal ω)) ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ => CΦ)
      (fun m => (hΦm m).aestronglyMeasurable.restrict) (integrable_const _)
      (fun m => ae_restrict_of_ae (hΦb m)) (ae_restrict_of_ae hΦlim)
  have hsplit : ∫ ω in A, (F t (Y t ω) - F s (Y s ω)
      - ∫ r in (s : ℝ)..t, genF F β σ r (Y r.toNNReal ω)) ∂μ
      = ((∫ ω in A, F t (Y t ω) ∂μ) - ∫ ω in A, F s (Y s ω) ∂μ)
        - ∫ ω in A, (∫ r in (s : ℝ)..t, genF F β σ r (Y r.toNNReal ω)) ∂μ := by
    have h1 : Integrable (fun ω => F t (Y t ω) - F s (Y s ω)) μ := hGt.sub hGs
    rw [integral_sub h1.integrableOn hLi.integrableOn,
      integral_sub hGt.integrableOn hGs.integrableOn]
  rw [hsplit]
  set L := (∫ ω in A, F t (Y t ω) ∂μ) - ∫ ω in A, F s (Y s ω) ∂μ with hL
  set Lim := ∫ ω in A, (∫ r in (s : ℝ)..t, genF F β σ r (Y r.toNNReal ω)) ∂μ with hLim
  have key : ∀ ε : ℝ, 0 < ε → |L - Lim| ≤ ((t : ℝ) - s) * (ε * (1 + c₁)) := by
    intro ε hε
    obtain ⟨δ, hδ, hδ'⟩ := hF.remainder_bound hKc hKv hM hε
    set Kp : ℝ := 2 * M / δ ^ 2 with hKpdef
    have hKp : 0 ≤ Kp := by positivity
    have hR : ∀ u v : ℝ≥0, u ≤ v → v ≤ T → (v : ℝ) - u < δ → ∀ y ∈ K, ∀ y' ∈ K,
        |Rf F u v y y'| ≤ ε * (((v : ℝ) - u) + ‖y' - y‖ ^ 2)
          + Kp * ((((v : ℝ) - u) + ‖y' - y‖ ^ 2) * ‖y' - y‖ ^ 2) := by
      intro u v huv hvT hvδ y hy y' hy'
      have hu : (u : ℝ) ∈ Icc (0 : ℝ) T := ⟨u.coe_nonneg, NNReal.coe_le_coe.2 (huv.trans hvT)⟩
      have e1 : (u : ℝ) + ((v : ℝ) - u) = v := by ring
      have e2 : y + (y' - y) = y' := by abel
      have hv : (u : ℝ) + ((v : ℝ) - u) ∈ Icc (0 : ℝ) T := by
        rw [e1]; exact ⟨v.coe_nonneg, NNReal.coe_le_coe.2 hvT⟩
      have := hδ' u ((v : ℝ) - u) hu (sub_nonneg.2 (NNReal.coe_le_coe.2 huv)) hv hvδ y hy
        (y' - y) (by rw [e2]; exact hy')
      rw [e1, e2] at this
      exact this
    have hτ0 : Tendsto (fun m : ℕ => ((t : ℝ) - s) / m) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat _
    have hev : ∀ᶠ m : ℕ in atTop, 1 ≤ m ∧ ((t : ℝ) - s) / m < min δ 1 :=
      (eventually_ge_atTop 1).and (hτ0.eventually (Iio_mem_nhds (lt_min hδ one_pos)))
    have hbound : ∀ᶠ m : ℕ in atTop, |L - ∫ ω in A, Φ m ω ∂μ| ≤ ((t : ℝ) - s) *
        (ε * (1 + c₁) + Kp * (c₁ + c₂) * (((t : ℝ) - s) / m)
          + c₃ * Real.sqrt (((t : ℝ) - s) / m)) := by
      filter_upwards [hev] with m ⟨hm1, hmτ⟩
      have hm : 0 < m := hm1
      have hmR : (0 : ℝ) < m := by exact_mod_cast hm
      have hτpos : (0 : ℝ) < ((t : ℝ) - s) / m := by positivity
      have hτδ : ((t : ℝ) - s) / m < δ := lt_of_lt_of_le hmτ (min_le_left _ _)
      have hτ1 : ((t : ℝ) - s) / m ≤ 1 := (lt_of_lt_of_le hmτ (min_le_right _ _)).le
      have hX : ∀ i ∈ Finset.range m, Integrable (Xf W Y σ F (pt s t m i) (pt s t m (i + 1))) μ :=
        fun i hi => by
          have hi' : i < m := Finset.mem_range.1 hi
          exact integrable_Xf hY hF hrange hM (pt_le_succ s t m i)
            ((pt_le hst hm (Nat.succ_le_of_lt hi')).trans htT)
      have hpt : ∀ ω, F t (Y t ω) - F s (Y s ω) - Φ m ω
          = ∑ i ∈ Finset.range m, Xf W Y σ F (pt s t m i) (pt s t m (i + 1)) ω := fun ω => by
        simp only [Xf_eq_sub, hΦ]
        rw [Finset.sum_sub_distrib, Finset.sum_range_sub (fun i => F (pt s t m i : ℝ≥0) (Y (pt s t m i) ω)) m,
          pt_m hst hm, pt_zero]
      have hsum : L - ∫ ω in A, Φ m ω ∂μ
          = ∑ i ∈ Finset.range m, ∫ ω in A, Xf W Y σ F (pt s t m i) (pt s t m (i + 1)) ω ∂μ := by
        have h1 : Integrable (fun ω => F t (Y t ω) - F s (Y s ω)) μ := hGt.sub hGs
        calc L - ∫ ω in A, Φ m ω ∂μ
            = ∫ ω in A, (F t (Y t ω) - F s (Y s ω) - Φ m ω) ∂μ := by
              rw [integral_sub h1.integrableOn (hΦi m).integrableOn,
                integral_sub hGt.integrableOn hGs.integrableOn]
          _ = ∫ ω in A, ∑ i ∈ Finset.range m,
                Xf W Y σ F (pt s t m i) (pt s t m (i + 1)) ω ∂μ := by
              congr 1; ext ω; exact hpt ω
          _ = _ := integral_finsetSum _ fun i hi => (hX i hi).integrableOn
      rw [hsum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ i ∈ Finset.range m, |∫ ω in A, Xf W Y σ F (pt s t m i) (pt s t m (i + 1)) ω ∂μ|
          ≤ ∑ i ∈ Finset.range m, (((t : ℝ) - s) / m) * (ε * (1 + c₁)
              + Kp * (c₁ + c₂) * (((t : ℝ) - s) / m)
              + c₃ * Real.sqrt (((t : ℝ) - s) / m)) := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hi' : i < m := Finset.mem_range.1 hi
            have hd := pt_succ_sub hst m i
            have hv := pt_le hst hm (Nat.succ_le_of_lt hi')
            have hlt : pt s t m i < pt s t m (i + 1) := by
              rw [← NNReal.coe_lt_coe]; linarith
            have := hstep ε Kp δ hε.le hKp hR (pt s t m i) (pt s t m (i + 1)) hlt
              (hv.trans htT) (by rw [hd]; exact hτδ) (by rw [hd]; exact hτ1) A
              (W.ℱ.mono (pt_mono_left m i) _ hA)
            rwa [hd] at this
        _ = _ := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            field_simp
    have hl1 : Tendsto (fun m : ℕ => |L - ∫ ω in A, Φ m ω ∂μ|) atTop (𝓝 |L - Lim|) :=
      (tendsto_const_nhds.sub hDCT).abs
    have hl2 : Tendsto (fun m : ℕ => ((t : ℝ) - s) *
        (ε * (1 + c₁) + Kp * (c₁ + c₂) * (((t : ℝ) - s) / m)
          + c₃ * Real.sqrt (((t : ℝ) - s) / m))) atTop
        (𝓝 (((t : ℝ) - s) * (ε * (1 + c₁) + Kp * (c₁ + c₂) * 0 + c₃ * Real.sqrt 0))) :=
      tendsto_const_nhds.mul ((tendsto_const_nhds.add (tendsto_const_nhds.mul hτ0)).add
        (tendsto_const_nhds.mul ((Real.continuous_sqrt.tendsto 0).comp hτ0)))
    have := le_of_tendsto_of_tendsto hl1 hl2 hbound
    simpa using this
  by_contra hne
  have hd : 0 < |L - Lim| := abs_pos.2 hne
  have := key (|L - Lim| / (2 * (((t : ℝ) - s) * (1 + c₁)))) (by positivity)
  have e : ((t : ℝ) - s) * (|L - Lim| / (2 * (((t : ℝ) - s) * (1 + c₁))) * (1 + c₁))
      = |L - Lim| / 2 := by
    field_simp
  rw [e] at this
  linarith

end Main

section Final

open Set

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {n : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {W : BrownianFiltration μ n} {Y : ℝ≥0 → Ω → E} {β : ℝ → E → E} {σ : (Fin n → ℝ) →L[ℝ] E}

/-- The compensated process `M_t = F(t,Y_t) - F(0,Y_0) - ∫₀ᵗ (𝓛F)(r, Y_r) dr`. -/
def genMart (W : BrownianFiltration μ n) (Y : ℝ≥0 → Ω → E) (β : ℝ → E → E)
    (σ : (Fin n → ℝ) →L[ℝ] E) (F : ℝ → E → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  F t (Y t ω) - F 0 (Y 0 ω) - ∫ r in (0 : ℝ)..t, genF F β σ r (Y r.toNNReal ω)

lemma DriftBM.continuous_genF_path (hY : DriftBM W Y β σ) {F : ℝ → E → ℝ} (hF : Smooth2 F)
    (ω : Ω) : Continuous fun r : ℝ => genF F β σ r (Y r.toNNReal ω) := by
  have : Continuous fun p : ℝ × E => genF F β σ p.1 p.2 :=
    (hF.continuous_gen1' σ).add (hF.c1.clm_apply hY.β_cont)
  exact this.comp (continuous_id.prodMk (hY.continuous_path ω))

/-- **Generator martingale theorem** (Karatzas–Shreve Prop. 5.4.2 / Stroock–Varadhan Thm 4.2.1
for additive noise). -/
theorem generator_martingale_unif (hY : DriftBM W Y β σ) {F : ℝ → E → ℝ} (hF : Smooth2 F)
    (hrange : ∀ T : ℝ≥0, ∃ K : Set E, Smooth2.Unif F K ∧ Convex ℝ K ∧
      ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, t ≤ T → Y t ω ∈ K) :
    Martingale (genMart W Y β σ F) W.ℱ μ := by
  have z0 : ∀ t : ℝ≥0, (0 : ℝ≥0) ≤ t := fun t => zero_le
  have hadapt : ∀ t : ℝ≥0, StronglyMeasurable[W.ℱ t] (genMart W Y β σ F t) := fun t => by
    unfold genMart
    have h1 : StronglyMeasurable[W.ℱ t] fun ω => F t (Y t ω) :=
      (hF.cF_y t).comp_stronglyMeasurable (hY.adapted t)
    have h2 : StronglyMeasurable[W.ℱ t] fun ω => F 0 (Y 0 ω) :=
      (hF.cF_y 0).comp_stronglyMeasurable (hY.sm_ℱ 0 (z0 t))
    have h3 := sm_Lint hY hF (z0 t)
    simp only [NNReal.coe_zero] at h3
    exact (h1.sub h2).sub h3
  refine ⟨hadapt, fun s t hst => ?_⟩
  obtain ⟨K, hKc, hKv, hK⟩ := hrange t
  obtain ⟨M, hM0, hM⟩ := hF.exists_bound hKc t
  have hint : ∀ r : ℝ≥0, r ≤ t → Integrable (genMart W Y β σ F r) μ := fun r hr => by
    unfold genMart
    have h3 := integrable_Lint hY hF hK hM (z0 r) hr
    simp only [NNReal.coe_zero] at h3
    exact ((integrable_F_path hY hF hK hM hr).sub
      (integrable_F_path hY hF hK hM (z0 t))).sub h3
  refine (ae_eq_condExp_of_forall_setIntegral_eq (W.ℱ.le s) (hint t le_rfl)
    (fun A _ _ => (hint s hst).integrableOn) (fun A hA _ => ?_)
    (hadapt s).aestronglyMeasurable).symm
  have hAm : MeasurableSet A := W.ℱ.le s _ hA
  have key := gmt_increment hY hF hKc hKv hK hst le_rfl hA
  have hsub : ∫ ω in A, (genMart W Y β σ F t ω - genMart W Y β σ F s ω) ∂μ = 0 := by
    rw [← key]
    congr 1; ext ω
    have hi : ∀ a b : ℝ, IntervalIntegrable (fun r : ℝ => genF F β σ r (Y r.toNNReal ω))
        volume a b := fun a b => (hY.continuous_genF_path hF ω).intervalIntegrable a b
    have := intervalIntegral.integral_add_adjacent_intervals (hi 0 s) (hi s t)
    unfold genMart
    rw [← this]
    ring
  rw [integral_sub (hint t le_rfl).integrableOn (hint s hst).integrableOn] at hsub
  linarith

theorem generator_martingale (hY : DriftBM W Y β σ) {F : ℝ → E → ℝ} (hF : Smooth2 F)
    (hrange : ∀ T : ℝ≥0, ∃ K : Set E, IsCompact K ∧ Convex ℝ K ∧
      ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, t ≤ T → Y t ω ∈ K) :
    Martingale (genMart W Y β σ F) W.ℱ μ :=
  generator_martingale_unif hY hF fun T => by
    obtain ⟨K, h1, h2, h3⟩ := hrange T
    exact ⟨K, hF.unif_of_isCompact h1, h2, h3⟩

/-- Product-space form: state `(X, I) ∈ ℝⁿ × ℝᵏ`, noise only in the `X`-component. The generator
is `∂ₜF + ⟨β, ∇F⟩ + ½ Σ_{j<n} ∂²_{x_j x_j} F`. -/
theorem generator_martingale_prod {k : ℕ} {Y : ℝ≥0 → Ω → (Fin n → ℝ) × (Fin k → ℝ)}
    {β : ℝ → (Fin n → ℝ) × (Fin k → ℝ) → (Fin n → ℝ) × (Fin k → ℝ)}
    (hY : DriftBM W Y β (ContinuousLinearMap.inl ℝ (Fin n → ℝ) (Fin k → ℝ)))
    {F : ℝ → (Fin n → ℝ) × (Fin k → ℝ) → ℝ} (hF : Smooth2 F)
    (hrange : ∀ T : ℝ≥0, ∃ K : Set ((Fin n → ℝ) × (Fin k → ℝ)), IsCompact K ∧ Convex ℝ K ∧
      ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, t ≤ T → Y t ω ∈ K) :
    Martingale (genMart W Y β (ContinuousLinearMap.inl ℝ (Fin n → ℝ) (Fin k → ℝ)) F) W.ℱ μ :=
  generator_martingale hY hF hrange

end Final

end Kuramoto.T2
