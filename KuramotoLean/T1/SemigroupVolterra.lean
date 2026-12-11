module

public import KuramotoLean.T1.SemigroupKernel
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.Normed.Operator.Banach

/-!
# The Dyson-Duhamel series as a Volterra equation (T1-3, abstract part)

Engel-Nagel III.1 (Dyson-Phillips) and III.3 (Miyadera-Voigt), Henry 1.3 / 3.3.
`D : Data E` packages a contraction semigroup `S`, a kernel `K(t) = N S(t)` with
`‖K(t)‖ ≤ c t^{-1/2}`, `K(t+s) = S(s) K(t)`, and a bounded `B`. We solve
`T(t) x = S(t) x + ∫_0^t K(t-r) B T(r) x dr` by the Neumann series `∑ V^n S`, with the weighted
bound `‖V‖ ≤ 1/2` in the norm `sup e^{-λ t} ‖·‖`.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Kuramoto
namespace Volt

open MeasureTheory intervalIntegral Set Real Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

structure Data (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  S : ℝ → E →L[ℝ] E
  K : ℝ → E →L[ℝ] E
  B : E →L[ℝ] E
  c : ℝ
  c_nonneg : 0 ≤ c
  S_zero : S 0 = ContinuousLinearMap.id ℝ E
  S_add : ∀ t s, 0 ≤ t → 0 ≤ s → S (t + s) = (S t).comp (S s)
  S_norm : ∀ t, 0 ≤ t → ‖S t‖ ≤ 1
  S_cont : ∀ x, ContinuousOn (fun t => S t x) (Ici 0)
  K_norm : ∀ t, 0 < t → ‖K t‖ ≤ c * t ^ (-(1 / 2 : ℝ))
  K_S : ∀ t s, 0 < t → 0 ≤ s → K (t + s) = (S s).comp (K t)

namespace Data

variable (D : Data E)

lemma K_cont (x : E) : ContinuousOn (fun t => D.K t x) (Ioi 0) := by
  intro t0 ht0
  have ht0' : (0:ℝ) < t0 := ht0
  have h : ContinuousAt (fun t => D.S (t - t0 / 2) (D.K (t0 / 2) x)) t0 := by
    have h1 : ContinuousWithinAt (fun t => D.S t (D.K (t0 / 2) x)) (Ici 0) (t0 - t0 / 2) :=
      D.S_cont _ _ (by simp; linarith)
    have h2 : ContinuousAt (fun t : ℝ => t - t0 / 2) t0 := by fun_prop
    have h3 : ContinuousAt (fun t => D.S t (D.K (t0 / 2) x)) (t0 - t0 / 2) :=
      h1.continuousAt (Ici_mem_nhds (by linarith))
    exact h3.comp (f := fun t : ℝ => t - t0 / 2) (x := t0) h2
  refine ContinuousAt.continuousWithinAt (h.congr ?_)
  filter_upwards [Ioi_mem_nhds (show t0 / 2 < t0 by linarith)] with t ht
  have := D.K_S (t0 / 2) (t - t0 / 2) (by linarith) (by simp at ht; linarith)
  simp only [add_sub_cancel] at this
  rw [this]; rfl


/-- Joint continuity of `(τ, y) ↦ K τ y` on `τ > 0`. -/
lemma K_joint {X : Type*} [TopologicalSpace X] {g : X → ℝ} {f : X → E} {s : Set X}
    (hg : ContinuousOn g s) (hf : ContinuousOn f s) (hpos : ∀ r ∈ s, 0 < g r) :
    ContinuousOn (fun r => D.K (g r) (f r)) s := by
  intro r0 hr0
  have hg0 := hpos r0 hr0
  have hKc : ContinuousWithinAt (fun r => D.K (g r) (f r0)) s r0 :=
    (D.K_cont (f r0) (g r0) hg0).comp (hg r0 hr0) (fun r hr => hpos r hr)
  have hw : Tendsto (fun r => D.c * (g r) ^ (-(1 / 2 : ℝ)) * ‖f r - f r0‖) (𝓝[s] r0) (𝓝 0) := by
    have h1 : ContinuousWithinAt (fun r => D.c * (g r) ^ (-(1 / 2 : ℝ))) s r0 :=
      continuousWithinAt_const.mul ((hg r0 hr0).rpow_const (Or.inl hg0.ne'))
    have h2 : ContinuousWithinAt (fun r => ‖f r - f r0‖) s r0 :=
      ((hf r0 hr0).sub continuousWithinAt_const).norm
    have := h1.tendsto.mul h2.tendsto
    simpa using this
  have h0 : Tendsto (fun r => D.K (g r) (f r - f r0)) (𝓝[s] r0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hw
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact ((D.K (g r)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (D.K_norm _ (hpos r hr)) (norm_nonneg _))
  have := h0.add hKc
  simp only [zero_add] at this
  refine this.congr' ?_
  filter_upwards with r
  simp


/-- The Volterra operator `(V F)(t) = ∫_0^t K(t-r) B F(r) dr`. -/
def V (F : ℝ → E) (t : ℝ) : E := ∫ r in (0 : ℝ)..t, D.K (t - r) (D.B (F r))

lemma intervalIntegrable_kernel {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (fun r : ℝ => (t - r) ^ (-(1 / 2 : ℝ))) volume 0 t := by
  have h := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t)
    (show (-1 : ℝ) < -(1 / 2) by norm_num)).comp_sub_left t
  simpa using h.symm

lemma V_integrable {F : ℝ → E} (hF : ContinuousOn F (Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (fun r => D.K (t - r) (D.B (F r))) volume 0 t := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := t)).exists_bound_of_continuousOn
    (hF.mono Icc_subset_Ici_self)
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ht]
  have hk := (intervalIntegrable_kernel ht)
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ht] at hk
  refine Integrable.mono' (hk.const_mul (D.c * ‖D.B‖ * M)) ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
    exact D.K_joint (g := fun r => t - r) (f := fun r => D.B (F r)) (s := Ioo 0 t)
      (by fun_prop) (D.B.continuous.comp_continuousOn (hF.mono (fun r hr => hr.1.le))) 
      (fun r hr => by have := hr.2; linarith)
  · refine (ae_restrict_iff' measurableSet_Ioo).2 (Filter.Eventually.of_forall fun r hr => ?_)
    have h1 : ‖F r‖ ≤ M := hM r ⟨hr.1.le, hr.2.le⟩
    have h2 : 0 < t - r := by linarith [hr.2]
    calc ‖D.K (t - r) (D.B (F r))‖ ≤ ‖D.K (t - r)‖ * (‖D.B‖ * ‖F r‖) :=
          (D.K (t - r)).le_opNorm _ |>.trans (mul_le_mul_of_nonneg_left (D.B.le_opNorm _) (norm_nonneg _))
      _ ≤ (D.c * (t - r) ^ (-(1 / 2 : ℝ))) * (‖D.B‖ * M) :=
          mul_le_mul (D.K_norm _ h2) (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))
            (by positivity) (by have := D.c_nonneg; positivity)
      _ = D.c * ‖D.B‖ * M * (t - r) ^ (-(1 / 2 : ℝ)) := by ring


/-- The exponential weight `λ = 16 (c ‖B‖)² + 1`. -/
def lam : ℝ := 16 * (D.c * ‖D.B‖) ^ 2 + 1

lemma lam_pos : 0 < D.lam := by unfold lam; positivity

lemma one_le_lam : 1 ≤ D.lam := by unfold lam; nlinarith [sq_nonneg (D.c * ‖D.B‖)]

lemma two_a_lam_le : 2 * (D.c * ‖D.B‖) * D.lam ^ (-(1 / 2 : ℝ)) ≤ 1 / 2 := by
  have hl := D.lam_pos
  have ha : 0 ≤ D.c * ‖D.B‖ := mul_nonneg D.c_nonneg (norm_nonneg _)
  have hsq : 4 * (D.c * ‖D.B‖) ≤ Real.sqrt D.lam := by
    apply Real.le_sqrt_of_sq_le
    unfold lam; nlinarith [sq_nonneg (D.c * ‖D.B‖)]
  have hs : 0 < Real.sqrt D.lam := Real.sqrt_pos.2 hl
  have e : D.lam ^ (-(1 / 2 : ℝ)) = (Real.sqrt D.lam)⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hl.le]
  rw [e, ← div_eq_mul_inv, div_le_iff₀ hs]
  linarith


lemma V_bound {F : ℝ → E} (hF : ContinuousOn F (Ici 0)) {t : ℝ} (ht : 0 ≤ t) {N : ℝ}
    (hN : ∀ r ∈ Icc 0 t, ‖F r‖ ≤ N * exp (D.lam * r)) :
    ‖D.V F t‖ ≤ (1 / 2) * N * exp (D.lam * t) := by
  have hN0 : 0 ≤ N := by
    have := hN 0 ⟨le_rfl, ht⟩
    simp only [mul_zero, exp_zero, mul_one] at this
    exact (norm_nonneg _).trans this
  have hl := D.lam_pos
  have hc := D.c_nonneg
  have ha : 0 ≤ D.c * ‖D.B‖ := mul_nonneg D.c_nonneg (norm_nonneg _)
  have hg : IntervalIntegrable (fun r : ℝ => D.c * ‖D.B‖ * N * ((t - r) ^ (-(1 / 2 : ℝ)) * exp (D.lam * r)))
      volume 0 t :=
    ((intervalIntegrable_kernel ht).mul_continuousOn (by fun_prop)).const_mul _
  unfold V
  refine (intervalIntegral.norm_integral_le_of_norm_le ht ?_ hg).trans ?_
  · filter_upwards [(Set.countable_singleton t).ae_notMem (volume : Measure ℝ)] with r hrt hr
    have hr' : r < t := lt_of_le_of_ne hr.2 (fun h => hrt (by simp [h]))
    have h2 : 0 < t - r := by linarith
    calc ‖D.K (t - r) (D.B (F r))‖ ≤ ‖D.K (t - r)‖ * (‖D.B‖ * ‖F r‖) :=
          (D.K (t - r)).le_opNorm _ |>.trans (mul_le_mul_of_nonneg_left (D.B.le_opNorm _) (norm_nonneg _))
      _ ≤ (D.c * (t - r) ^ (-(1 / 2 : ℝ))) * (‖D.B‖ * (N * exp (D.lam * r))) :=
          mul_le_mul (D.K_norm _ h2) (mul_le_mul_of_nonneg_left (hN r ⟨hr.1.le, hr.2⟩) (norm_nonneg _))
            (by positivity) (by positivity)
      _ = D.c * ‖D.B‖ * N * ((t - r) ^ (-(1 / 2 : ℝ)) * exp (D.lam * r)) := by ring
  · rw [intervalIntegral.integral_const_mul]
    have h := integral_kernel_le D.lam t hl ht
    have h2 := D.two_a_lam_le
    calc D.c * ‖D.B‖ * N * ∫ r in (0:ℝ)..t, (t - r) ^ (-(1 / 2 : ℝ)) * exp (D.lam * r)
        ≤ D.c * ‖D.B‖ * N * (2 * D.lam ^ (-(1 / 2 : ℝ)) * exp (D.lam * t)) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = (2 * (D.c * ‖D.B‖) * D.lam ^ (-(1 / 2 : ℝ))) * (N * exp (D.lam * t)) := by ring
      _ ≤ (1 / 2) * (N * exp (D.lam * t)) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = (1 / 2) * N * exp (D.lam * t) := by ring


lemma V_add {F G : ℝ → E} (hF : ContinuousOn F (Ici 0)) (hG : ContinuousOn G (Ici 0)) {t : ℝ}
    (ht : 0 ≤ t) : D.V (fun r => F r + G r) t = D.V F t + D.V G t := by
  unfold V
  simp only [map_add]
  exact intervalIntegral.integral_add (D.V_integrable hF ht) (D.V_integrable hG ht)

lemma V_sub {F G : ℝ → E} (hF : ContinuousOn F (Ici 0)) (hG : ContinuousOn G (Ici 0)) {t : ℝ}
    (ht : 0 ≤ t) : D.V (fun r => F r - G r) t = D.V F t - D.V G t := by
  unfold V
  simp only [map_sub]
  exact intervalIntegral.integral_sub (D.V_integrable hF ht) (D.V_integrable hG ht)

lemma V_smul (a : ℝ) (F : ℝ → E) (t : ℝ) : D.V (fun r => a • F r) t = a • D.V F t := by
  unfold V
  simp only [map_smul]
  exact intervalIntegral.integral_smul a _

lemma V_cont {F : ℝ → E} (hF : ContinuousOn F (Ici 0)) : ContinuousOn (D.V F) (Ici 0) := by
  intro t0 ht0
  have ht0' : (0 : ℝ) ≤ t0 := ht0
  set T : ℝ := t0 + 1 with hT
  have hFt : Continuous (fun r : ℝ => F (max r 0)) :=
    hF.comp_continuous (continuous_id.max continuous_const) (fun r => le_max_right r 0)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    (hF.mono Icc_subset_Ici_self)
  set M' : ℝ := max M 0 with hM'
  let H : ℝ → ℝ → E := fun t u => (Iic t).indicator (fun u => D.K u (D.B (F (max (t - u) 0)))) u
  have hrepr : ∀ t ∈ Icc (0 : ℝ) T, D.V F t = ∫ u in Ioc 0 T, H t u := by
    intro t ht
    have h1 : D.V F t = ∫ u in (0 : ℝ)..t, D.K u (D.B (F (max (t - u) 0))) := by
      unfold V
      have := intervalIntegral.integral_comp_sub_left
        (fun u : ℝ => D.K u (D.B (F (max (t - u) 0)))) (a := 0) (b := t) t
      simp only [sub_self, sub_zero] at this
      rw [← this]
      refine intervalIntegral.integral_congr fun r hr => ?_
      have hr' : 0 ≤ r := by rw [uIcc_of_le ht.1] at hr; exact hr.1
      simp only [sub_sub_cancel, max_eq_left hr']
    rw [h1, intervalIntegral.integral_of_le ht.1]
    simp only [H]
    rw [setIntegral_indicator measurableSet_Iic, Ioc_inter_Iic]
    congr 1
    ext u
    simp [ht.2]
  have hcont : ContinuousAt (fun t => ∫ u in Ioc (0 : ℝ) T, H t u) t0 := by
    have hk : IntegrableOn (fun u : ℝ => u ^ (-(1 / 2 : ℝ))) (Ioc 0 T) := by
      have := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := T)
        (show (-1 : ℝ) < -(1 / 2) by norm_num))
      rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)] at this
    refine continuousAt_of_dominated (bound := fun u => D.c * ‖D.B‖ * M' * u ^ (-(1 / 2 : ℝ)))
      (Filter.Eventually.of_forall fun t => ?_) ?_ (hk.const_mul _) ?_
    · have hg : ContinuousOn (fun u : ℝ => D.K u (D.B (F (max (t - u) 0)))) (Ioi 0) :=
        D.K_joint (g := fun u => u) (f := fun u => D.B (F (max (t - u) 0))) (s := Ioi 0)
          continuousOn_id
          (D.B.continuous.comp_continuousOn (hFt.comp (by fun_prop : Continuous fun u : ℝ => t - u)).continuousOn)
          (fun u hu => hu)
      have h1 := hg.aestronglyMeasurable (μ := volume) measurableSet_Ioi
      have h2 : AEStronglyMeasurable (fun u : ℝ => D.K u (D.B (F (max (t - u) 0))))
          (volume.restrict (Ioc 0 T)) :=
        h1.mono_measure (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl)
      exact h2.indicator measurableSet_Iic
    · filter_upwards [Iio_mem_nhds (show t0 < T by rw [hT]; linarith)] with t ht
      refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun u hu => ?_)
      have hu0 : 0 < u := hu.1
      have hc := D.c_nonneg
      by_cases hut : u ≤ t
      · have e : H t u = D.K u (D.B (F (max (t - u) 0))) := by
          simp only [H, indicator_of_mem (show u ∈ Iic t from hut)]
        rw [e]
        have hmem : max (t - u) 0 ∈ Icc (0 : ℝ) T :=
          ⟨le_max_right _ _, max_le (by have : t < T := ht; linarith) (by rw [hT]; linarith)⟩
        have h1 : ‖F (max (t - u) 0)‖ ≤ M' := (hM _ hmem).trans (le_max_left _ _)
        calc ‖D.K u (D.B (F (max (t - u) 0)))‖
            ≤ ‖D.K u‖ * (‖D.B‖ * ‖F (max (t - u) 0)‖) :=
              (D.K u).le_opNorm _ |>.trans (mul_le_mul_of_nonneg_left (D.B.le_opNorm _) (norm_nonneg _))
          _ ≤ (D.c * u ^ (-(1 / 2 : ℝ))) * (‖D.B‖ * M') :=
              mul_le_mul (D.K_norm _ hu0) (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))
                (by positivity) (by positivity)
          _ = D.c * ‖D.B‖ * M' * u ^ (-(1 / 2 : ℝ)) := by ring
      · have e : H t u = 0 := by
          simp only [H, indicator_of_notMem (show u ∉ Iic t from hut)]
        rw [e, norm_zero]
        have hc := D.c_nonneg
        positivity
    · have hnull : ∀ᵐ u ∂(volume.restrict (Ioc (0 : ℝ) T)), u ≠ t0 :=
        ae_restrict_of_ae ((Set.countable_singleton t0).ae_notMem volume |>.mono fun u hu h => hu (by simp [h]))
      filter_upwards [hnull, ae_restrict_mem measurableSet_Ioc] with u hu hu2
      rcases lt_or_gt_of_ne hu with hlt | hgt
      · -- u < t0
        have hev : ∀ᶠ t in 𝓝 t0, H t u = D.K u (D.B (F (max (t - u) 0))) := by
          filter_upwards [Ioi_mem_nhds hlt] with t ht
          simp only [H, indicator_of_mem (show u ∈ Iic t from (le_of_lt ht))]
        refine ContinuousAt.congr ?_ (hev.mono fun t ht => ht.symm)
        have : Continuous fun t : ℝ => D.K u (D.B (F (max (t - u) 0))) :=
          (D.K u).continuous.comp (D.B.continuous.comp (hFt.comp (by fun_prop : Continuous fun t : ℝ => t - u)))
        exact this.continuousAt
      · have hev : ∀ᶠ t in 𝓝 t0, H t u = 0 := by
          filter_upwards [Iio_mem_nhds hgt] with t ht
          simp only [H, indicator_of_notMem (show u ∉ Iic t from not_le.2 ht)]
        exact continuousAt_const.congr (hev.mono fun t ht => ht.symm)
  refine (hcont.continuousWithinAt (s := Ici 0)).congr_of_eventuallyEq ?_ ?_
  · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds
      (show t0 < T by rw [hT]; linarith))] with t ht1 ht2
    exact hrepr t ⟨ht1, le_of_lt ht2⟩
  · exact hrepr t0 ⟨ht0', by rw [hT]; linarith⟩


lemma V_congr {F G : ℝ → E} {t : ℝ} (ht : 0 ≤ t) (h : ∀ r ∈ Icc 0 t, F r = G r) : D.V F t = D.V G t := by
  unfold V
  refine intervalIntegral.integral_congr fun r hr => ?_
  rw [uIcc_of_le ht] at hr
  simp only [h r hr]

/-- Uniqueness of continuous solutions of the Volterra equation. -/
theorem unique {U W G : ℝ → E} (hU : ContinuousOn U (Ici 0)) (hW : ContinuousOn W (Ici 0))
    (eU : ∀ t, 0 ≤ t → U t = G t + D.V U t) (eW : ∀ t, 0 ≤ t → W t = G t + D.V W t) :
    ∀ t, 0 ≤ t → U t = W t := by
  intro T hT
  set Z : ℝ → E := fun r => U r - W r with hZ
  have hZc : ContinuousOn Z (Ici 0) := hU.sub hW
  have hZe : ∀ t, 0 ≤ t → Z t = D.V Z t := by
    intro t ht
    simp only [hZ]
    rw [D.V_sub hU hW ht, eU t ht, eW t ht]; abel
  have hl := D.lam_pos
  have hg : ContinuousOn (fun r => exp (-D.lam * r) * ‖Z r‖) (Icc 0 T) :=
    (by fun_prop : Continuous fun r : ℝ => exp (-D.lam * r)).continuousOn.mul
      ((hZc.mono Icc_subset_Ici_self).norm)
  obtain ⟨r, hr, hmax⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_isMaxOn
    (⟨0, le_rfl, hT⟩ : (Icc (0 : ℝ) T).Nonempty) hg
  set N := exp (-D.lam * r) * ‖Z r‖ with hN
  have hle : ∀ r' ∈ Icc 0 r, ‖Z r'‖ ≤ N * exp (D.lam * r') := by
    intro r' hr'
    have h1 : exp (-D.lam * r') * ‖Z r'‖ ≤ N := hmax ⟨hr'.1, hr'.2.trans hr.2⟩
    have h2 : exp (D.lam * r') * exp (-D.lam * r') = 1 := by rw [← exp_add]; simp
    calc ‖Z r'‖ = exp (D.lam * r') * (exp (-D.lam * r') * ‖Z r'‖) := by
          rw [← mul_assoc, h2, one_mul]
      _ ≤ exp (D.lam * r') * N := mul_le_mul_of_nonneg_left h1 (exp_pos _).le
      _ = _ := mul_comm _ _
  have hV := D.V_bound hZc hr.1 hle
  have h3 : ‖Z r‖ ≤ (1 / 2) * N * exp (D.lam * r) := by rw [hZe r hr.1]; exact hV
  have h2 : exp (D.lam * r) * exp (-D.lam * r) = 1 := by rw [← exp_add]; simp
  have hN0 : N ≤ 0 := by
    have : N = exp (-D.lam * r) * ‖Z r‖ := rfl
    have h4 : N ≤ exp (-D.lam * r) * ((1 / 2) * N * exp (D.lam * r)) :=
      this ▸ mul_le_mul_of_nonneg_left h3 (exp_pos _).le
    have h5 : exp (-D.lam * r) * ((1 / 2) * N * exp (D.lam * r)) = (1 / 2) * N := by
      calc _ = (1 / 2) * N * (exp (D.lam * r) * exp (-D.lam * r)) := by ring
        _ = _ := by rw [h2, mul_one]
    linarith
  have hT' : exp (-D.lam * T) * ‖Z T‖ ≤ N := hmax ⟨hT, le_rfl⟩
  have hZT : ‖Z T‖ ≤ 0 := by
    have : exp (-D.lam * T) * ‖Z T‖ ≤ 0 := hT'.trans hN0
    by_contra hpos
    have := mul_pos (exp_pos (-D.lam * T)) (lt_of_not_ge hpos)
    linarith
  have : Z T = 0 := norm_le_zero_iff.1 hZT
  simpa [hZ, sub_eq_zero] using this


/-- The iterates `V^n S x`. -/
def Fn (x : E) : ℕ → ℝ → E
  | 0 => fun t => D.S t x
  | n + 1 => D.V (Fn x n)

lemma Fn_spec (x : E) : ∀ n : ℕ, ContinuousOn (D.Fn x n) (Ici 0) ∧
    ∀ t, 0 ≤ t → ‖D.Fn x n t‖ ≤ (1 / 2) ^ n * ‖x‖ * exp (D.lam * t) := by
  intro n
  induction n with
  | zero =>
    refine ⟨D.S_cont x, fun t ht => ?_⟩
    simp only [Fn, pow_zero, one_mul]
    calc ‖D.S t x‖ ≤ ‖D.S t‖ * ‖x‖ := (D.S t).le_opNorm x
      _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right (D.S_norm t ht) (norm_nonneg _)
      _ ≤ ‖x‖ * exp (D.lam * t) := by
          have : 1 ≤ exp (D.lam * t) := one_le_exp (mul_nonneg D.lam_pos.le ht)
          nlinarith [norm_nonneg x]
  | succ n ih =>
    refine ⟨D.V_cont ih.1, fun t ht => ?_⟩
    have := D.V_bound ih.1 ht (N := (1 / 2) ^ n * ‖x‖) (fun r hr => ih.2 r hr.1)
    simp only [Fn]
    calc _ ≤ _ := this
      _ = _ := by ring

lemma summable_Fn (x : E) {t : ℝ} (ht : 0 ≤ t) : Summable (fun n => D.Fn x n t) := by
  refine Summable.of_norm_bounded (g := fun n : ℕ => (1 / 2 : ℝ) ^ n * (‖x‖ * exp (D.lam * t)))
    (summable_geometric_two.mul_right _) fun n => ?_
  calc _ ≤ _ := (D.Fn_spec x n).2 t ht
    _ = _ := by ring

/-- The Dyson-Duhamel series `T(t) x = ∑ V^n S(t) x`. -/
def Tfun (x : E) (t : ℝ) : E := ∑' n, D.Fn x n t

lemma Tfun_norm (x : E) {t : ℝ} (ht : 0 ≤ t) : ‖D.Tfun x t‖ ≤ 2 * ‖x‖ * exp (D.lam * t) := by
  have h : HasSum (fun n : ℕ => (1 / 2 : ℝ) ^ n * (‖x‖ * exp (D.lam * t)))
      (2 * (‖x‖ * exp (D.lam * t))) := hasSum_geometric_two.mul_right _
  have := tsum_of_norm_bounded h (f := fun n => D.Fn x n t) (fun n => by
    calc _ ≤ _ := (D.Fn_spec x n).2 t ht
      _ = _ := by ring)
  calc ‖D.Tfun x t‖ ≤ _ := this
    _ = _ := by ring

lemma Tfun_cont (x : E) : ContinuousOn (D.Tfun x) (Ici 0) := by
  intro t0 ht0
  have ht0' : (0 : ℝ) ≤ t0 := ht0
  have h : ContinuousOn (D.Tfun x) (Icc 0 (t0 + 1)) := by
    refine continuousOn_tsum (u := fun n : ℕ => (1 / 2 : ℝ) ^ n * (‖x‖ * exp (D.lam * (t0 + 1))))
      (fun n => (D.Fn_spec x n).1.mono Icc_subset_Ici_self)
      (summable_geometric_two.mul_right _) fun n t ht => ?_
    calc ‖D.Fn x n t‖ ≤ (1 / 2) ^ n * ‖x‖ * exp (D.lam * t) := (D.Fn_spec x n).2 t ht.1
      _ ≤ (1 / 2) ^ n * ‖x‖ * exp (D.lam * (t0 + 1)) := by
          gcongr
          · exact D.lam_pos.le
          · exact ht.2
      _ = _ := by ring
  exact (h t0 ⟨ht0', by linarith⟩).mono_of_mem_nhdsWithin
    (mem_nhdsWithin.2 ⟨Iio (t0 + 1), isOpen_Iio, by simp, fun t ht => ⟨ht.2, ht.1.le⟩⟩)


lemma V_zero_fun (t : ℝ) : D.V (fun _ => (0 : E)) t = 0 := by simp [V]

lemma V_partial (x : E) {t : ℝ} (ht : 0 ≤ t) (m : ℕ) :
    D.V (fun r => ∑ i ∈ Finset.range m, D.Fn x i r) t = ∑ i ∈ Finset.range m, D.Fn x (i + 1) t := by
  induction m with
  | zero => simp [V]
  | succ m ih =>
    simp only [Finset.sum_range_succ]
    rw [D.V_add (continuousOn_finsetSum _ fun i _ => (D.Fn_spec x i).1) (D.Fn_spec x m).1 ht, ih]
    rfl

lemma tail_bound (x : E) {r : ℝ} (hr : 0 ≤ r) (m : ℕ) :
    ‖D.Tfun x r - ∑ i ∈ Finset.range m, D.Fn x i r‖ ≤ 2 * ((1 / 2) ^ m * ‖x‖) * exp (D.lam * r) := by
  have hs := D.summable_Fn x hr
  have e : D.Tfun x r - ∑ i ∈ Finset.range m, D.Fn x i r = ∑' n, D.Fn x (n + m) r := by
    rw [Tfun, ← hs.sum_add_tsum_nat_add m]; abel
  rw [e]
  have h : HasSum (fun n : ℕ => (1 / 2 : ℝ) ^ n * ((1 / 2) ^ m * ‖x‖ * exp (D.lam * r)))
      (2 * ((1 / 2) ^ m * ‖x‖ * exp (D.lam * r))) := hasSum_geometric_two.mul_right _
  have := tsum_of_norm_bounded h (f := fun n => D.Fn x (n + m) r) (fun n => by
    calc _ ≤ _ := (D.Fn_spec x (n + m)).2 r hr
      _ = _ := by rw [pow_add]; ring)
  calc _ ≤ _ := this
    _ = _ := by ring

theorem Tfun_duhamel (x : E) {t : ℝ} (ht : 0 ≤ t) :
    D.Tfun x t = D.S t x + D.V (D.Tfun x) t := by
  have hs := D.summable_Fn x ht
  have hsucc : HasSum (fun n => D.Fn x (n + 1) t) (D.Tfun x t - D.Fn x 0 t) := by
    have := (hasSum_nat_add_iff' 1).2 hs.hasSum
    simpa [Tfun] using this
  have h1 := hsucc.tendsto_sum_nat
  have h2 : Tendsto (fun m => ∑ i ∈ Finset.range m, D.Fn x (i + 1) t) atTop (𝓝 (D.V (D.Tfun x) t)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hb : Tendsto (fun m : ℕ => 2 * ((1 / 2 : ℝ) ^ m * ‖x‖) * exp (D.lam * t) / 2) atTop (𝓝 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
      have h := ((this.mul_const ‖x‖).const_mul 2).mul_const (exp (D.lam * t)) |>.div_const 2
      simpa using h
    refine squeeze_zero (fun m => norm_nonneg _) (fun m => ?_) hb
    have hc : ContinuousOn (fun r => D.Tfun x r - ∑ i ∈ Finset.range m, D.Fn x i r) (Ici 0) :=
      (D.Tfun_cont x).sub (continuousOn_finsetSum _ fun i _ => (D.Fn_spec x i).1)
    have hV := D.V_bound hc ht (N := 2 * ((1 / 2) ^ m * ‖x‖))
      (fun r hr => D.tail_bound x hr.1 m)
    rw [D.V_sub (D.Tfun_cont x) (continuousOn_finsetSum _ fun i _ => (D.Fn_spec x i).1) ht,
      D.V_partial x ht m] at hV
    rw [norm_sub_rev]
    calc _ ≤ _ := hV
      _ = _ := by ring
  have := tendsto_nhds_unique h2 h1
  rw [this]; simp [Fn]


lemma Tfun_add (x y : E) {t : ℝ} (ht : 0 ≤ t) :
    D.Tfun (x + y) t = D.Tfun x t + D.Tfun y t := by
  refine D.unique (U := D.Tfun (x + y)) (W := fun t => D.Tfun x t + D.Tfun y t)
    (G := fun t => D.S t (x + y)) (D.Tfun_cont _) ((D.Tfun_cont x).add (D.Tfun_cont y))
    (fun t ht => D.Tfun_duhamel _ ht) (fun t ht => ?_) t ht
  beta_reduce
  rw [D.Tfun_duhamel x ht, D.Tfun_duhamel y ht,
    D.V_add (D.Tfun_cont x) (D.Tfun_cont y) ht, map_add]
  abel

lemma Tfun_smul (a : ℝ) (x : E) {t : ℝ} (ht : 0 ≤ t) :
    D.Tfun (a • x) t = a • D.Tfun x t := by
  refine D.unique (U := D.Tfun (a • x)) (W := fun t => a • D.Tfun x t)
    (G := fun t => D.S t (a • x)) (D.Tfun_cont _) ((D.Tfun_cont x).const_smul a)
    (fun t ht => D.Tfun_duhamel _ ht) (fun t ht => ?_) t ht
  beta_reduce
  rw [D.V_smul a, D.Tfun_duhamel x ht, map_smul, smul_add]

/-- The Dyson-Duhamel semigroup, a bounded operator for each time (clamped at `0`). -/
def Tl (t : ℝ) : E →ₗ[ℝ] E where
  toFun x := D.Tfun x (max t 0)
  map_add' x y := D.Tfun_add x y (le_max_right _ _)
  map_smul' a x := D.Tfun_smul a x (le_max_right _ _)

def Tmap (t : ℝ) : E →L[ℝ] E :=
  (D.Tl t).mkContinuous (2 * exp (D.lam * max t 0)) fun x => by
    have := D.Tfun_norm x (le_max_right t 0)
    simp only [Tl, LinearMap.coe_mk, AddHom.coe_mk]
    calc _ ≤ _ := this
      _ = _ := by ring

lemma Tmap_apply (x : E) {t : ℝ} (ht : 0 ≤ t) : D.Tmap t x = D.Tfun x t := by
  simp [Tmap, Tl, max_eq_left ht]

lemma Tmap_norm {t : ℝ} (ht : 0 ≤ t) : ‖D.Tmap t‖ ≤ 2 * exp (D.lam * t) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  rw [D.Tmap_apply x ht]
  calc _ ≤ _ := D.Tfun_norm x ht
    _ = _ := by ring

lemma Tmap_cont (x : E) : ContinuousOn (fun t => D.Tmap t x) (Ici 0) :=
  (D.Tfun_cont x).congr fun t ht => D.Tmap_apply x ht

theorem Tmap_zero : D.Tmap 0 = ContinuousLinearMap.id ℝ E := by
  ext x
  rw [D.Tmap_apply x le_rfl, D.Tfun_duhamel x le_rfl]
  simp [V, D.S_zero]

/-- The Duhamel identity `T(t) x = S(t) x + ∫_0^t K(t-r) B T(r) x dr`. -/
theorem Tmap_duhamel (x : E) {t : ℝ} (ht : 0 ≤ t) :
    D.Tmap t x = D.S t x + ∫ r in (0 : ℝ)..t, D.K (t - r) (D.B (D.Tmap r x)) := by
  rw [D.Tmap_apply x ht, D.Tfun_duhamel x ht]
  congr 1
  exact D.V_congr ht fun r hr => (D.Tmap_apply x hr.1).symm

lemma V_Tmap (x : E) {t : ℝ} (ht : 0 ≤ t) :
    D.V (fun r => D.Tmap r x) t = ∫ r in (0 : ℝ)..t, D.K (t - r) (D.B (D.Tmap r x)) := rfl

theorem Tmap_unique {U : ℝ → E} {x : E} (hU : ContinuousOn U (Ici 0))
    (eU : ∀ t, 0 ≤ t → U t = D.S t x + D.V U t) {t : ℝ} (ht : 0 ≤ t) : U t = D.Tmap t x :=
  D.unique hU (D.Tmap_cont x) eU (fun t ht => by
    rw [D.Tmap_duhamel x ht]; rfl) t ht

theorem Tmap_add {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    D.Tmap (t + s) = (D.Tmap t).comp (D.Tmap s) := by
  ext x
  set y := D.Tmap s x with hy
  have hUc : ContinuousOn (fun r => D.Tmap (r + s) x) (Ici 0) :=
    (D.Tmap_cont x).comp (by fun_prop : Continuous fun r : ℝ => r + s).continuousOn
      (fun r hr => add_nonneg hr hs)
  have key : ∀ t', 0 ≤ t' → D.Tmap (t' + s) x = D.S t' y + D.V (fun r => D.Tmap (r + s) x) t' := by
    intro t' ht'
    have hts : 0 ≤ t' + s := add_nonneg ht' hs
    have hI : IntervalIntegrable (fun r => D.K (t' + s - r) (D.B (D.Tmap r x))) volume 0 (t' + s) :=
      D.V_integrable (D.Tmap_cont x) hts
    have hI1 : IntervalIntegrable (fun r => D.K (t' + s - r) (D.B (D.Tmap r x))) volume 0 s :=
      hI.mono_set (by
        rw [uIcc_of_le hs, uIcc_of_le hts]; exact Icc_subset_Icc le_rfl (by linarith))
    have hI2 : IntervalIntegrable (fun r => D.K (t' + s - r) (D.B (D.Tmap r x))) volume s (t' + s) :=
      hI.mono_set (by
        rw [uIcc_of_le (by linarith : s ≤ t' + s), uIcc_of_le hts]; exact Icc_subset_Icc hs le_rfl)
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals hI1 hI2).symm
    have hp1 : ∫ r in (0 : ℝ)..s, D.K (t' + s - r) (D.B (D.Tmap r x)) =
        D.S t' (∫ r in (0 : ℝ)..s, D.K (s - r) (D.B (D.Tmap r x))) := by
      rw [← ContinuousLinearMap.intervalIntegral_comp_comm (D.S t')
        (D.V_integrable (D.Tmap_cont x) hs)]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [(Set.countable_singleton s).ae_notMem (volume : Measure ℝ)] with r hrs hr
      rw [uIoc_of_le hs] at hr
      have hr' : r < s := lt_of_le_of_ne hr.2 (fun h => hrs (by simp [h]))
      have := D.K_S (s - r) t' (by linarith) ht'
      rw [show t' + s - r = s - r + t' by ring, this]; rfl
    have hp2 : ∫ r in s..(t' + s), D.K (t' + s - r) (D.B (D.Tmap r x)) =
        D.V (fun r => D.Tmap (r + s) x) t' := by
      have := intervalIntegral.integral_comp_add_right
        (fun r => D.K (t' + s - r) (D.B (D.Tmap r x))) (a := 0) (b := t') s
      rw [zero_add] at this
      rw [← this]
      unfold V
      refine intervalIntegral.integral_congr fun r _ => ?_
      simp only [show t' + s - (r + s) = t' - r by ring]
    have h1 := D.Tmap_duhamel x hts
    have h2 := D.Tmap_duhamel x hs
    rw [h1, hsplit, hp1, hp2, D.S_add t' s ht' hs]
    have h3 : D.S t' y = D.S t' (D.S s x) + D.S t' (∫ r in (0 : ℝ)..s, D.K (s - r) (D.B (D.Tmap r x))) := by
      rw [hy, h2, map_add]
    rw [h3]
    simp only [ContinuousLinearMap.comp_apply]
    abel
  have := D.Tmap_unique (x := y) (U := fun r => D.Tmap (r + s) x) hUc key ht
  exact this


/-- **Intertwining**: if `J` commutes with `S` and `K` and `J B = B' J`, then `J T_B(t) = T_{B'}(t) J`
(both sides solve the same Volterra equation with data `J x`). -/
theorem intertwine (B' : E →L[ℝ] E) (J : E →L[ℝ] E)
    (hS : ∀ t, 0 ≤ t → J.comp (D.S t) = (D.S t).comp J)
    (hK : ∀ t, 0 < t → J.comp (D.K t) = (D.K t).comp J)
    (hB : J.comp D.B = B'.comp J) {t : ℝ} (ht : 0 ≤ t) (x : E) :
    J (D.Tmap t x) = ({ D with B := B' } : Data E).Tmap t (J x) := by
  refine Data.Tmap_unique ({ D with B := B' } : Data E) (U := fun r => J (D.Tmap r x))
    (J.continuous.comp_continuousOn (D.Tmap_cont x)) (fun t' ht' => ?_) ht
  have h1 := congrArg J (D.Tmap_duhamel x ht')
  rw [map_add] at h1
  rw [h1]
  congr 1
  · exact (congrArg (fun A => A x) (hS t' ht')).trans rfl
  · rw [← ContinuousLinearMap.intervalIntegral_comp_comm J (D.V_integrable (D.Tmap_cont x) ht')]
    show _ = ∫ r in (0 : ℝ)..t', D.K (t' - r) (B' (J (D.Tmap r x)))
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(Set.countable_singleton t').ae_notMem (volume : Measure ℝ)] with r hrt hr
    rw [uIoc_of_le ht'] at hr
    have hr' : 0 < t' - r := by
      have : r < t' := lt_of_le_of_ne hr.2 (fun h => hrt (by simp [h]))
      linarith
    have e1 := congrArg (fun A => A (D.B (D.Tmap r x))) (hK (t' - r) hr')
    have e2 := congrArg (fun A => A (D.Tmap r x)) hB
    simp only [ContinuousLinearMap.comp_apply] at e1 e2
    rw [e1, e2]


/-- Joint continuity of `(τ, y) ↦ S τ y` on `τ ≥ 0`. -/
lemma S_joint {X : Type*} [TopologicalSpace X] {g : X → ℝ} {f : X → E} {s : Set X}
    (hg : ContinuousOn g s) (hf : ContinuousOn f s) (hpos : ∀ r ∈ s, 0 ≤ g r) :
    ContinuousOn (fun r => D.S (g r) (f r)) s := by
  intro r0 hr0
  have hSc : ContinuousWithinAt (fun r => D.S (g r) (f r0)) s r0 :=
    (D.S_cont (f r0) (g r0) (hpos r0 hr0)).comp (hg r0 hr0) (fun r hr => hpos r hr)
  have h0 : Tendsto (fun r => D.S (g r) (f r - f r0)) (𝓝[s] r0) (𝓝 0) := by
    have hn : Tendsto (fun r => ‖f r - f r0‖) (𝓝[s] r0) (𝓝 0) := by
      simpa using ((hf r0 hr0).sub (continuousWithinAt_const (b := f r0))).norm.tendsto
    refine squeeze_zero_norm' ?_ hn
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact ((D.S (g r)).le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (D.S_norm _ (hpos r hr)))
  have := h0.add hSc
  simp only [zero_add] at this
  refine this.congr' ?_
  filter_upwards with r
  simp

/-- Averages of `S(t-r) G(r)` tend to `G(0)`. -/
lemma avg_flow {G : ℝ → E} (hG : ContinuousOn G (Ici 0)) :
    Tendsto (fun t => t⁻¹ • ∫ r in (0 : ℝ)..t, D.S (t - r) (G r)) (𝓝[>] 0) (𝓝 (G 0)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have h1 : ∀ᶠ r in 𝓝[Ici 0] (0 : ℝ), ‖G r - G 0‖ < ε / 4 := by
    have := (hG 0 (mem_Ici.2 le_rfl)).tendsto
    have := (Metric.tendsto_nhds.1 this) (ε / 4) (by linarith)
    simpa [dist_eq_norm] using this
  have h2 : ∀ᶠ τ in 𝓝[Ici 0] (0 : ℝ), ‖D.S τ (G 0) - G 0‖ < ε / 4 := by
    have := (D.S_cont (G 0) 0 (mem_Ici.2 le_rfl)).tendsto
    rw [D.S_zero] at this
    have := (Metric.tendsto_nhds.1 this) (ε / 4) (by linarith)
    simpa [dist_eq_norm] using this
  obtain ⟨δ1, hδ1, hb1⟩ := Metric.mem_nhdsWithin_iff.1 h1
  obtain ⟨δ2, hδ2, hb2⟩ := Metric.mem_nhdsWithin_iff.1 h2
  refine ⟨min δ1 δ2, lt_min hδ1 hδ2, fun t ht hdist => ?_⟩
  have ht0 : 0 < t := ht
  have htl : t < min δ1 δ2 := by simpa [Real.dist_eq, abs_of_pos ht0] using hdist
  have hint : IntervalIntegrable (fun r => D.S (t - r) (G r)) volume 0 t := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le ht0.le]
    exact D.S_joint (g := fun r => t - r) (f := G) (s := Icc 0 t) (by fun_prop)
      (hG.mono Icc_subset_Ici_self) (fun r hr => by linarith [hr.2])
  have hpt : ∀ r ∈ Icc 0 t, ‖D.S (t - r) (G r) - G 0‖ ≤ ε / 2 := by
    intro r hr
    have hr1 : ‖G r - G 0‖ < ε / 4 := hb1 ⟨by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hr.1]
      linarith [hr.2, min_le_left δ1 δ2], hr.1⟩
    have hr2 : ‖D.S (t - r) (G 0) - G 0‖ < ε / 4 := hb2 ⟨by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (by linarith [hr.2])]
      linarith [hr.1, min_le_right δ1 δ2], by simp only [mem_Ici]; linarith [hr.2]⟩
    calc ‖D.S (t - r) (G r) - G 0‖
        = ‖D.S (t - r) (G r - G 0) + (D.S (t - r) (G 0) - G 0)‖ := by
          rw [map_sub]; congr 1; abel
      _ ≤ ‖D.S (t - r) (G r - G 0)‖ + ‖D.S (t - r) (G 0) - G 0‖ := norm_add_le _ _
      _ ≤ ‖G r - G 0‖ + ‖D.S (t - r) (G 0) - G 0‖ := by
          gcongr
          exact ((D.S (t - r)).le_opNorm _).trans
            (mul_le_of_le_one_left (norm_nonneg _) (D.S_norm _ (by linarith [hr.2])))
      _ ≤ ε / 2 := by linarith
  have hI : ‖∫ r in (0 : ℝ)..t, (D.S (t - r) (G r) - G 0)‖ ≤ ε / 2 * |t - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const (fun r hr => ?_)
    rw [uIoc_of_le ht0.le] at hr
    exact hpt r ⟨hr.1.le, hr.2⟩
  rw [intervalIntegral.integral_sub hint intervalIntegrable_const] at hI
  simp only [intervalIntegral.integral_const, sub_zero, abs_of_pos ht0] at hI
  rw [dist_eq_norm]
  have e : (t⁻¹ • ∫ r in (0 : ℝ)..t, D.S (t - r) (G r)) - G 0 =
      t⁻¹ • ((∫ r in (0 : ℝ)..t, D.S (t - r) (G r)) - t • G 0) := by
    rw [smul_sub, smul_smul, inv_mul_cancel₀ ht0.ne', one_smul]
  rw [e, norm_smul, norm_inv, Real.norm_of_nonneg ht0.le]
  have h5 : t⁻¹ * ‖(∫ r in (0 : ℝ)..t, D.S (t - r) (G r)) - t • G 0‖ ≤ ε / 2 := by
    rw [inv_mul_le_iff₀ ht0]; linarith
  linarith

end Data
