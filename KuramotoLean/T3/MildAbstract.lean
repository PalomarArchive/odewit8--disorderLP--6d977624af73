module

public import KuramotoLean.MildBound
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Abstract well-posedness of the mild equation (T3-1, part A)

Henry, *Geometric theory of semilinear parabolic equations*, Thm 3.3.3 (local existence for
`u_t = e^{tL}u_0 - ∫_0^t e^{(t-s)L} ∂ R(u_s) ds`), in an abstract Banach space `E` with a
strongly continuous semigroup `S`, a smoothing kernel `W(τ) = e^{τL} ∂` with `‖W τ‖ ≲ 1 + τ^{-1/2}`
and a locally Lipschitz nonlinearity `R`.  The deterministic analogue (`D = 0`, `Z = 0`) of
`MildBlock`.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Kuramoto
namespace T3

open Set MeasureTheory Filter Topology

/-- The abstract setting: semigroup `S`, kernel `W`, nonlinearity `R` with the (T1) estimates. -/
structure MildSetting (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  S : ℝ → E →L[ℝ] E
  W : ℝ → E →L[ℝ] E
  R : E → E
  M : ℝ
  CW : ℝ
  Lam : ℝ
  r0 : ℝ
  one_le_M : 1 ≤ M
  CW_nonneg : 0 ≤ CW
  Lam_nonneg : 0 ≤ Lam
  r0_pos : 0 < r0
  S_zero : S 0 = ContinuousLinearMap.id ℝ E
  S_add : ∀ s t, 0 ≤ s → 0 ≤ t → S (s + t) = (S s).comp (S t)
  S_cont : ∀ u, ContinuousOn (fun t => S t u) (Ici 0)
  S_bd : ∀ t, 0 ≤ t → ‖S t‖ ≤ M
  W_cont : ContinuousOn W (Ioi 0)
  W_bd : ∀ τ, 0 < τ → ‖W τ‖ ≤ CW * (1 + τ ^ (-(1 / 2 : ℝ)))
  W_law : ∀ τ s, 0 < τ → 0 ≤ s → W (τ + s) = (S s).comp (W τ)
  R_zero : R 0 = 0
  R_lip : ∀ u v, ‖u‖ ≤ r0 → ‖v‖ ≤ r0 → ‖R u - R v‖ ≤ Lam * (‖u‖ + ‖v‖) * ‖u - v‖

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (D : MildSetting E)

namespace MildSetting

/-- `u` is a mild solution from `u0` on `[0,T]`. -/
def MildOn (u0 : E) (u : ℝ → E) (T : ℝ) : Prop :=
  ContinuousOn u (Icc 0 T) ∧
    ∀ t ∈ Icc 0 T, u t = D.S t u0 - ∫ s in (0 : ℝ)..t, D.W (t - s) (D.R (u s))

/-- `u` stays in the ball of radius `r0` (where `R` is Lipschitz). -/
def InBall (u : ℝ → E) (T : ℝ) : Prop := ∀ s ∈ Icc 0 T, ‖u s‖ ≤ D.r0

variable {D}

lemma norm_W_apply_le {τ : ℝ} (hτ : 0 < τ) (x : E) :
    ‖D.W τ x‖ ≤ D.CW * (1 + τ ^ (-(1 / 2 : ℝ))) * ‖x‖ :=
  ((D.W τ).le_opNorm x).trans (mul_le_mul_of_nonneg_right (D.W_bd τ hτ) (norm_nonneg _))

lemma continuousOn_R : ContinuousOn D.R (Metric.closedBall 0 D.r0) := by
  intro x hx
  have hx' : ‖x‖ ≤ D.r0 := by simpa using hx
  refine Metric.continuousWithinAt_iff.2 fun ε hε => ?_
  have h2 : 0 < D.Lam * (2 * D.r0) + 1 := by have := D.Lam_nonneg; have := D.r0_pos; positivity
  refine ⟨ε / (D.Lam * (2 * D.r0) + 1), by positivity, fun y hy hd => ?_⟩
  have hy' : ‖y‖ ≤ D.r0 := by simpa using hy
  rw [dist_eq_norm] at hd ⊢
  refine (D.R_lip y x hy' hx').trans_lt ?_
  have h1 : D.Lam * (‖y‖ + ‖x‖) ≤ D.Lam * (2 * D.r0) :=
    mul_le_mul_of_nonneg_left (by linarith) D.Lam_nonneg
  calc D.Lam * (‖y‖ + ‖x‖) * ‖y - x‖ ≤ (D.Lam * (2 * D.r0) + 1) * ‖y - x‖ := by
        gcongr; linarith
    _ < (D.Lam * (2 * D.r0) + 1) * (ε / (D.Lam * (2 * D.r0) + 1)) := by gcongr
    _ = ε := by rw [mul_comm]; exact div_mul_cancel₀ ε h2.ne'

lemma norm_R_le {u : E} (hu : ‖u‖ ≤ D.r0) : ‖D.R u‖ ≤ D.Lam * ‖u‖ ^ 2 := by
  have := D.R_lip u 0 hu (by simpa using D.r0_pos.le)
  simpa [D.R_zero, sq, mul_assoc] using this

/-- `∫_0^t (1 + (t-s)^{-1/2}) ds = t + 2√t` bound for the kernel integral. -/
lemma norm_int_W_le {t ρ : ℝ} (ht : 0 ≤ t) (f : ℝ → E) (hf : ∀ s ∈ Ioc 0 t, ‖f s‖ ≤ ρ) :
    ‖∫ s in (0 : ℝ)..t, D.W (t - s) (f s)‖ ≤ D.CW * (t + 2 * Real.sqrt t) * ρ :=
  norm_integral_smoothing_le (fun _ u => D.W _ u) D.CW_nonneg ht
    (fun _ hτ u => norm_W_apply_le hτ.1 u) f hf

/-! ### Integrability and continuity of the kernel integral -/

lemma kernel_int {τ : ℝ} (hτ : 0 ≤ τ) {g : ℝ → E} (hg : ContinuousOn g (Icc 0 τ)) :
    (∀ t ∈ Icc 0 τ, IntervalIntegrable (fun s => D.W (t - s) (g s)) volume 0 t) ∧
    ContinuousOn (fun t => ∫ s in (0 : ℝ)..t, D.W (t - s) (g s)) (Icc 0 τ) := by
  set ĝ : ℝ → E := fun x => g (max 0 (min x τ)) with hĝ
  have hmem : ∀ x : ℝ, max 0 (min x τ) ∈ Icc 0 τ := fun x =>
    ⟨le_max_left _ _, max_le hτ (min_le_right _ _)⟩
  have hĝc : Continuous ĝ :=
    hg.comp_continuous (by fun_prop) hmem
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  have hĝb : ∀ x, ‖ĝ x‖ ≤ C := fun x => hC _ (hmem x)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hĝb 0)
  have hĝ_eq : ∀ s ∈ Icc 0 τ, ĝ s = g s := fun s hs => by
    simp only [hĝ, min_eq_left hs.2, max_eq_right hs.1]
  -- the integrand family
  let f : ℝ → ℝ → E := fun t r => D.W r (ĝ (t - r))
  let F : ℝ → ℝ → E := fun t r => (Ioc 0 t).indicator (f t) r
  let bound : ℝ → ℝ := fun r => D.CW * (1 + r ^ (-(1 / 2 : ℝ))) * C
  have hbint : IntegrableOn bound (Ioc 0 τ) volume := by
    have hrp : IntervalIntegrable (fun r : ℝ => r ^ (-(1 / 2 : ℝ))) volume 0 τ :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    have := ((intervalIntegrable_const (c := (1 : ℝ))).add hrp).const_mul D.CW |>.mul_const C
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hτ] at this
    exact this
  have hfc : ∀ t, ContinuousOn (f t) (Ioc 0 τ) := fun t => by
    have h1 : ContinuousOn D.W (Ioc 0 τ) := D.W_cont.mono (fun x hx => hx.1)
    have h2 : Continuous fun r => ĝ (t - r) := hĝc.comp (continuous_const.sub continuous_id)
    exact h1.clm_apply h2.continuousOn
  have hFmeas : ∀ t, AEStronglyMeasurable (F t) (volume.restrict (Ioc 0 τ)) := fun t =>
    ((hfc t).aestronglyMeasurable measurableSet_Ioc).indicator measurableSet_Ioc
  have hFbd : ∀ t, ∀ᵐ r ∂(volume.restrict (Ioc 0 τ)), ‖F t r‖ ≤ bound r := by
    intro t
    refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun r hr => ?_)
    by_cases hrt : r ∈ Ioc 0 t
    · simp only [F, indicator_of_mem hrt, f]
      refine (norm_W_apply_le hr.1 _).trans ?_
      exact mul_le_mul_of_nonneg_left (hĝb _) (by
        have := D.CW_nonneg; have := Real.rpow_nonneg hr.1.le (-(1 / 2 : ℝ)); positivity)
    · simp only [F, indicator_of_notMem hrt, norm_zero]
      have := D.CW_nonneg
      have := Real.rpow_nonneg hr.1.le (-(1 / 2 : ℝ))
      positivity
  have hFint : ∀ t, Integrable (F t) (volume.restrict (Ioc 0 τ)) := fun t =>
    Integrable.mono' hbint (hFmeas t) (hFbd t)
  have hfint : ∀ t ∈ Icc 0 τ, IntegrableOn (f t) (Ioc 0 t) volume := by
    intro t ht
    have hsub : Ioc 0 t ⊆ Ioc 0 τ := Ioc_subset_Ioc_right ht.2
    refine Integrable.mono' (hbint.mono_set hsub) ((hfc t).mono hsub |>.aestronglyMeasurable
      measurableSet_Ioc) ?_
    refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun r hr => ?_)
    refine (norm_W_apply_le hr.1 _).trans ?_
    exact mul_le_mul_of_nonneg_left (hĝb _) (by
      have := D.CW_nonneg; have := Real.rpow_nonneg hr.1.le (-(1 / 2 : ℝ)); positivity)
  have hint : ∀ t ∈ Icc 0 τ, IntervalIntegrable (fun s => D.W (t - s) (g s)) volume 0 t := by
    intro t ht
    have h0 : IntervalIntegrable (fun r => f t r) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).2 (hfint t ht)
    have h1 := h0.comp_sub_left t
    rw [sub_self, sub_zero] at h1
    refine (intervalIntegrable_congr (fun s hs => ?_)).1 h1.symm
    rw [Set.uIoc_of_le ht.1] at hs
    simp only [f, sub_sub_cancel]
    rw [hĝ_eq s ⟨hs.1.le, hs.2.trans ht.2⟩]
  have heq : ∀ t ∈ Icc 0 τ, ∫ s in (0 : ℝ)..t, D.W (t - s) (g s) =
      ∫ r in Ioc 0 τ, F t r ∂volume := by
    intro t ht
    have h1 : ∫ s in (0 : ℝ)..t, D.W (t - s) (g s) = ∫ s in (0 : ℝ)..t, f t (t - s) := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le ht.1] at hs
      simp only [f, sub_sub_cancel]
      rw [hĝ_eq s ⟨hs.1, hs.2.trans ht.2⟩]
    rw [h1, intervalIntegral.integral_comp_sub_left (fun r => f t r) t, sub_self, sub_zero,
      intervalIntegral.integral_of_le ht.1]
    simp only [F]
    rw [setIntegral_indicator measurableSet_Ioc,
      inter_eq_right.2 (Ioc_subset_Ioc_right ht.2)]
  refine ⟨hint, ?_⟩
  have hG : ∀ t₀ : ℝ, ContinuousAt (fun t => ∫ r in Ioc 0 τ, F t r ∂volume) t₀ := by
    intro t₀
    refine continuousAt_of_dominated (bound := bound) (Filter.Eventually.of_forall hFmeas)
      (Filter.Eventually.of_forall hFbd) hbint ?_
    refine (ae_restrict_of_ae ((countable_singleton t₀).ae_notMem volume)).mono fun r hr => ?_
    have hr' : r ≠ t₀ := hr
    by_cases hr0 : r ≤ 0
    · have : (fun t => F t r) = fun _ => 0 := by
        funext t
        simp only [F]
        exact indicator_of_notMem (fun h => by linarith [h.1]) _
      rw [this]; exact continuousAt_const
    · replace hr0 := not_le.1 hr0
      rcases lt_or_gt_of_ne hr' with hlt | hgt
      · have hev : ∀ᶠ t in 𝓝 t₀, F t r = D.W r (ĝ (t - r)) := by
          filter_upwards [Ici_mem_nhds hlt] with t ht
          simp only [F, f]
          exact indicator_of_mem (show r ∈ Ioc 0 t from ⟨hr0, ht⟩) _
        refine ContinuousAt.congr ?_ (hev.mono fun t h => h.symm)
        exact (continuous_const.clm_apply (hĝc.comp (continuous_id.sub continuous_const))).continuousAt
      · have hev : ∀ᶠ t in 𝓝 t₀, F t r = 0 := by
          filter_upwards [Iio_mem_nhds hgt] with t ht
          simp only [F]
          exact indicator_of_notMem (fun h => by linarith [h.2, ht.out]) _
        exact (continuousAt_const).congr (hev.mono fun t h => h.symm)
  intro t ht
  refine ((hG t).continuousWithinAt).congr (fun t' ht' => heq t' ht') (heq t ht)

lemma mildOn_mono {u0 : E} {u : ℝ → E} {T T' : ℝ} (h : D.MildOn u0 u T) (hT' : T' ≤ T) :
    D.MildOn u0 u T' :=
  ⟨h.1.mono (Icc_subset_Icc_right hT'), fun t ht => h.2 t ⟨ht.1, ht.2.trans hT'⟩⟩

lemma inBall_mono {u : ℝ → E} {T T' : ℝ} (h : D.InBall u T) (hT' : T' ≤ T) : D.InBall u T' :=
  fun s hs => h s ⟨hs.1, hs.2.trans hT'⟩

lemma continuousOn_R_comp {u : ℝ → E} {T : ℝ} (hu : ContinuousOn u (Icc 0 T))
    (hb : D.InBall u T) : ContinuousOn (fun s => D.R (u s)) (Icc 0 T) :=
  continuousOn_R.comp hu (fun s hs => by simpa using hb s hs)

lemma mildOn_congr {u0 : E} {u v : ℝ → E} {T : ℝ} (h : D.MildOn u0 u T)
    (hv : ∀ s ∈ Icc 0 T, v s = u s) : D.MildOn u0 v T := by
  refine ⟨h.1.congr (fun s hs => hv s hs), fun t ht => ?_⟩
  rw [hv t ht, h.2 t ht]
  congr 1
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [Set.uIcc_of_le ht.1] at hs
  simp only [hv s ⟨hs.1, hs.2.trans ht.2⟩]

lemma split_integral {t1 s : ℝ} (ht1 : 0 ≤ t1) (hs : 0 ≤ s) {g : ℝ → E}
    (hg : ContinuousOn g (Icc 0 (t1 + s))) :
    ∫ r in (0 : ℝ)..(t1 + s), D.W (t1 + s - r) (g r) =
      D.S s (∫ r in (0 : ℝ)..t1, D.W (t1 - r) (g r)) +
        ∫ r in (0 : ℝ)..s, D.W (s - r) (g (t1 + r)) := by
  have h0 : (0 : ℝ) ≤ t1 + s := by linarith
  have hint := (kernel_int (D := D) h0 hg).1 (t1 + s) ⟨h0, le_rfl⟩
  have hint1 : IntervalIntegrable (fun r => D.W (t1 - r) (g r)) volume 0 t1 :=
    (kernel_int (D := D) ht1 (hg.mono (Icc_subset_Icc_right (by linarith)))).1 t1 ⟨ht1, le_rfl⟩
  have hA : IntervalIntegrable (fun r => D.W (t1 + s - r) (g r)) volume 0 t1 :=
    hint.mono_set (by
      rw [Set.uIcc_of_le ht1, Set.uIcc_of_le h0]; exact Icc_subset_Icc_right (by linarith))
  have hB : IntervalIntegrable (fun r => D.W (t1 + s - r) (g r)) volume t1 (t1 + s) :=
    hint.mono_set (by
      rw [Set.uIcc_of_le (by linarith : t1 ≤ t1 + s), Set.uIcc_of_le h0]
      exact Icc_subset_Icc_left ht1)
  rw [← intervalIntegral.integral_add_adjacent_intervals hA hB]
  congr 1
  · rw [← ContinuousLinearMap.intervalIntegral_comp_comm (D.S s) hint1]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(countable_singleton t1).ae_notMem volume] with r hr hr'
    rw [Set.uIoc_of_le ht1] at hr'
    have hlt : r < t1 := lt_of_le_of_ne hr'.2 (by simpa using hr)
    have := congrArg (fun L => L (g r)) (D.W_law (t1 - r) s (sub_pos.2 hlt) hs)
    simpa [show t1 - r + s = t1 + s - r by ring] using this
  · have := intervalIntegral.integral_comp_add_left (a := 0) (b := s)
      (fun r => D.W (t1 + s - r) (g r)) t1
    rw [add_zero] at this
    rw [← this]
    refine intervalIntegral.integral_congr fun r _ => ?_
    simp only [add_sub_add_left_eq_sub]

/-- Restart: a mild solution restarted at `t1` is a mild solution from `u t1`. -/
lemma mildOn_shift {u0 : E} {u : ℝ → E} {t1 s1 : ℝ} (ht1 : 0 ≤ t1) (hs1 : 0 ≤ s1)
    (h : D.MildOn u0 u (t1 + s1)) (hb : D.InBall u (t1 + s1)) :
    D.MildOn (u t1) (fun s => u (t1 + s)) s1 := by
  refine ⟨h.1.comp (continuousOn_const.add continuousOn_id) (fun s hs => ⟨by linarith [hs.1],
    by linarith [hs.2]⟩), fun s hs => ?_⟩
  have hs' : t1 + s ∈ Icc 0 (t1 + s1) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hRc := continuousOn_R_comp h.1 hb
  have e1 := h.2 (t1 + s) hs'
  have e2 := h.2 t1 ⟨ht1, by linarith [hs1]⟩
  have hRc' : ContinuousOn (fun r => D.R (u r)) (Icc 0 (t1 + s)) :=
    hRc.mono (Icc_subset_Icc_right (by linarith [hs.2]))
  simp only
  rw [e1, split_integral ht1 hs.1 hRc', show t1 + s = s + t1 by ring, D.S_add s t1 hs.1 ht1]
  rw [e2]
  simp only [ContinuousLinearMap.comp_apply, map_sub]
  abel

/-- The glued path: `u` on `[0,t1]`, then `v` restarted at `t1`. -/
def glue (u v : ℝ → E) (t1 : ℝ) : ℝ → E := fun t => if t ≤ t1 then u t else v (t - t1)

lemma glue_left {u v : ℝ → E} {t1 t : ℝ} (h : t ≤ t1) : glue u v t1 t = u t := by
  simp [glue, h]

lemma glue_right {u v : ℝ → E} {t1 t : ℝ} (hv0 : v 0 = u t1) (h : t1 ≤ t) :
    glue u v t1 t = v (t - t1) := by
  rcases h.eq_or_lt with rfl | hlt
  · rw [glue_left le_rfl, sub_self, hv0]
  · simp [glue, not_le.2 hlt]

lemma mildOn_concat {u0 : E} {u v : ℝ → E} {t1 s1 : ℝ} (ht1 : 0 ≤ t1) (hs1 : 0 ≤ s1)
    (hu : D.MildOn u0 u t1) (hub : D.InBall u t1) (hv : D.MildOn (u t1) v s1)
    (hvb : D.InBall v s1) :
    D.MildOn u0 (glue u v t1) (t1 + s1) ∧ D.InBall (glue u v t1) (t1 + s1) := by
  have hv0 : v 0 = u t1 := by
    have := hv.2 0 ⟨le_rfl, hs1⟩
    simpa [D.S_zero] using this
  have hcont : ContinuousOn (glue u v t1) (Icc 0 (t1 + s1)) := by
    have hU : Icc (0 : ℝ) (t1 + s1) = Icc 0 t1 ∪ Icc t1 (t1 + s1) := by
      rw [Icc_union_Icc_eq_Icc ht1 (by linarith)]
    rw [hU]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
    · exact hu.1.congr (fun t ht => glue_left ht.2)
    · have : ContinuousOn (fun t => v (t - t1)) (Icc t1 (t1 + s1)) :=
        hv.1.comp (continuousOn_id.sub continuousOn_const) (fun t ht =>
          ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      exact this.congr (fun t ht => glue_right hv0 ht.1)
  have hball : D.InBall (glue u v t1) (t1 + s1) := by
    intro t ht
    by_cases h : t ≤ t1
    · rw [glue_left h]; exact hub t ⟨ht.1, h⟩
    · rw [glue_right hv0 (not_le.1 h).le]
      exact hvb _ ⟨by linarith [not_le.1 h], by linarith [ht.2]⟩
  refine ⟨⟨hcont, fun t ht => ?_⟩, hball⟩
  have hRc := continuousOn_R_comp hcont hball
  by_cases h : t ≤ t1
  · rw [glue_left h, hu.2 t ⟨ht.1, h⟩]
    congr 1
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [Set.uIcc_of_le ht.1] at hr
    simp only [glue_left (hr.2.trans h)]
  · have hlt := not_le.1 h
    set s := t - t1 with hs
    have hs0 : 0 ≤ s := by linarith
    have hts : t = t1 + s := by linarith
    have hss : s ≤ s1 := by linarith [ht.2]
    rw [glue_right hv0 hlt.le, hv.2 s ⟨hs0, hss⟩, hts]
    have hRc' : ContinuousOn (fun r => D.R (glue u v t1 r)) (Icc 0 (t1 + s)) :=
      hRc.mono (Icc_subset_Icc_right (by linarith))
    rw [split_integral ht1 hs0 hRc']
    rw [show t1 + s = s + t1 by ring, D.S_add s t1 hs0 ht1, hu.2 t1 ⟨ht1, le_rfl⟩]
    simp only [ContinuousLinearMap.comp_apply, map_sub]
    have i1 : ∫ r in (0 : ℝ)..t1, D.W (t1 - r) (D.R (glue u v t1 r)) =
        ∫ r in (0 : ℝ)..t1, D.W (t1 - r) (D.R (u r)) := by
      refine intervalIntegral.integral_congr fun r hr => ?_
      rw [Set.uIcc_of_le ht1] at hr
      simp only [glue_left hr.2]
    have i2 : ∫ r in (0 : ℝ)..s, D.W (s - r) (D.R (glue u v t1 (t1 + r))) =
        ∫ r in (0 : ℝ)..s, D.W (s - r) (D.R (v r)) := by
      refine intervalIntegral.integral_congr fun r hr => ?_
      rw [Set.uIcc_of_le hs0] at hr
      simp only [glue_right hv0 (by linarith [hr.1] : t1 ≤ t1 + r), add_sub_cancel_left]
    rw [i1, i2]
    abel

variable (D)

/-! ### The time scale and the contraction -/

/-- A time `a > 0` with `c (a + 2√a) ≤ 1/2`. -/
def tauOf (c : ℝ) : ℝ := (min 1 (1 / (6 * c + 1))) ^ 2

lemma tauOf_pos {c : ℝ} (hc : 0 ≤ c) : 0 < tauOf c := by
  unfold tauOf
  have : 0 < min 1 (1 / (6 * c + 1)) := lt_min one_pos (by positivity)
  positivity

lemma tauOf_spec {c : ℝ} (hc : 0 ≤ c) {b : ℝ} (_hb0 : 0 ≤ b) (hb : b ≤ tauOf c) :
    c * (b + 2 * Real.sqrt b) ≤ 1 / 2 := by
  set s := min 1 (1 / (6 * c + 1)) with hs
  have hs0 : 0 < s := lt_min one_pos (by positivity)
  have hs1 : s ≤ 1 := min_le_left _ _
  have hs2 : s ≤ 1 / (6 * c + 1) := min_le_right _ _
  have hs3 : s * (6 * c + 1) ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at hs2; exact hs2
  have hsq : Real.sqrt b ≤ s := by
    rw [Real.sqrt_le_left hs0.le]; exact hb
  have hb' : b ≤ s := by
    have : b ≤ s ^ 2 := hb
    nlinarith
  have : c * (b + 2 * Real.sqrt b) ≤ c * (3 * s) := by gcongr; linarith
  nlinarith

/-- The uniform existence time: valid for every initial datum in the `r0`-ball radius `r0/(2M)`. -/
def aStar : ℝ := tauOf (D.CW * (2 * D.Lam * D.r0))

lemma cStar_nonneg : 0 ≤ D.CW * (2 * D.Lam * D.r0) := by
  have := D.CW_nonneg; have := D.Lam_nonneg; have := D.r0_pos; positivity

lemma aStar_pos : 0 < aStar D := tauOf_pos (cStar_nonneg D)

lemma aStar_spec {b : ℝ} (hb0 : 0 ≤ b) (hb : b ≤ aStar D) :
    D.CW * (2 * D.Lam * D.r0) * (b + 2 * Real.sqrt b) ≤ 1 / 2 :=
  tauOf_spec (cStar_nonneg D) hb0 hb

section Exist

variable {τ : ℝ} (hτ : 0 ≤ τ)

/-- Extension of a continuous function on `[0,τ]` to `ℝ` (constant outside). -/
def ext (v : C(Icc (0 : ℝ) τ, E)) : ℝ → E := Set.IccExtend hτ v

lemma ext_cont (v : C(Icc (0 : ℝ) τ, E)) : Continuous (ext hτ v) := v.continuous.Icc_extend'

lemma norm_ext_le (v : C(Icc (0 : ℝ) τ, E)) (s : ℝ) : ‖ext hτ v s‖ ≤ ‖v‖ := by
  simp only [ext, Set.IccExtend_apply]; exact v.norm_coe_le_norm _

lemma ext_of_mem (v : C(Icc (0 : ℝ) τ, E)) {s : ℝ} (hs : s ∈ Icc 0 τ) :
    ext hτ v s = v ⟨s, hs⟩ := Set.IccExtend_of_mem hτ v hs

/-- The Duhamel map. -/
def Phi (u0 : E) (v : C(Icc (0 : ℝ) τ, E)) : ℝ → E := fun t =>
  D.S t u0 - ∫ s in (0 : ℝ)..t, D.W (t - s) (D.R (ext hτ v s))

lemma Phi_cont (u0 : E) {v : C(Icc (0 : ℝ) τ, E)} (hv : ‖v‖ ≤ D.r0) :
    ContinuousOn (Phi D hτ u0 v) (Icc 0 τ) := by
  have hRg : ContinuousOn (fun s => D.R (ext hτ v s)) (Icc 0 τ) :=
    continuousOn_R.comp (ext_cont hτ v).continuousOn (fun s _ => by
      simpa using (norm_ext_le hτ v s).trans hv)
  exact ((D.S_cont u0).mono (fun t (ht : t ∈ Icc 0 τ) => (show (0:ℝ) ≤ t from ht.1))).sub
    (kernel_int (D := D) hτ hRg).2

lemma Phi_norm_le (u0 : E) {ρ0 ρ1 : ℝ} (hu0 : ‖u0‖ ≤ ρ0) {v : C(Icc (0 : ℝ) τ, E)}
    (hv : ‖v‖ ≤ ρ1) (hρ1 : ρ1 ≤ D.r0) {t : ℝ} (ht : t ∈ Icc 0 τ) :
    ‖Phi D hτ u0 v t‖ ≤ D.M * ρ0 + D.CW * (τ + 2 * Real.sqrt τ) * (D.Lam * ρ1 ^ 2) := by
  have hρ1' : 0 ≤ ρ1 := (norm_nonneg v).trans hv
  have h1 : ‖D.S t u0‖ ≤ D.M * ρ0 :=
    (((D.S t).le_opNorm u0).trans (mul_le_mul (D.S_bd t ht.1) hu0 (norm_nonneg _)
      (by linarith [D.one_le_M])))
  have h2 := norm_int_W_le (D := D) ht.1 (fun s => D.R (ext hτ v s)) (ρ := D.Lam * ρ1 ^ 2)
    (fun s _ => by
      have hb : ‖ext hτ v s‖ ≤ ρ1 := (norm_ext_le hτ v s).trans hv
      refine (norm_R_le (D := D) (hb.trans hρ1)).trans ?_
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hb 2) D.Lam_nonneg)
  have h3 : D.CW * (t + 2 * Real.sqrt t) * (D.Lam * ρ1 ^ 2) ≤
      D.CW * (τ + 2 * Real.sqrt τ) * (D.Lam * ρ1 ^ 2) := by
    have := D.CW_nonneg; have := D.Lam_nonneg
    have := Real.sqrt_le_sqrt ht.2
    gcongr; exact ht.2
  unfold Phi
  calc _ ≤ ‖D.S t u0‖ + ‖∫ s in (0 : ℝ)..t, D.W (t - s) (D.R (ext hτ v s))‖ := norm_sub_le _ _
    _ ≤ _ := by linarith

lemma Phi_diff_le (u0 : E) {ρ1 : ℝ} {v w : C(Icc (0 : ℝ) τ, E)}
    (hv : ‖v‖ ≤ ρ1) (hw : ‖w‖ ≤ ρ1) (hρ1 : ρ1 ≤ D.r0) {t : ℝ} (ht : t ∈ Icc 0 τ) :
    ‖Phi D hτ u0 v t - Phi D hτ u0 w t‖ ≤
      D.CW * (τ + 2 * Real.sqrt τ) * (2 * D.Lam * ρ1) * ‖v - w‖ := by
  have hρ1' : 0 ≤ ρ1 := (norm_nonneg v).trans hv
  have hRg : ∀ x : C(Icc (0 : ℝ) τ, E), ‖x‖ ≤ ρ1 →
      ContinuousOn (fun s => D.R (ext hτ x s)) (Icc 0 τ) :=
    fun x hx => continuousOn_R.comp (ext_cont hτ x).continuousOn (fun s _ => by
      simpa using ((norm_ext_le hτ x s).trans hx).trans hρ1)
  have i1 := (kernel_int (D := D) hτ (hRg v hv)).1 t ht
  have i2 := (kernel_int (D := D) hτ (hRg w hw)).1 t ht
  have hsub : ∀ s, ext hτ (v - w) s = ext hτ v s - ext hτ w s := fun s => by
    simp [ext, Set.IccExtend_apply]
  have h2 := norm_int_W_le (D := D) ht.1 (fun s => D.R (ext hτ v s) - D.R (ext hτ w s))
    (ρ := D.Lam * (2 * ρ1) * ‖v - w‖) (fun s _ => by
      have hbv : ‖ext hτ v s‖ ≤ ρ1 := (norm_ext_le hτ v s).trans hv
      have hbw : ‖ext hτ w s‖ ≤ ρ1 := (norm_ext_le hτ w s).trans hw
      refine (D.R_lip _ _ (hbv.trans hρ1) (hbw.trans hρ1)).trans ?_
      have hd : ‖ext hτ v s - ext hτ w s‖ ≤ ‖v - w‖ := by
        rw [← hsub]; exact norm_ext_le hτ _ s
      calc D.Lam * (‖ext hτ v s‖ + ‖ext hτ w s‖) * ‖ext hτ v s - ext hτ w s‖
          ≤ D.Lam * (2 * ρ1) * ‖v - w‖ := by
            have := D.Lam_nonneg
            gcongr
            linarith)
  have e : Phi D hτ u0 v t - Phi D hτ u0 w t =
      -(∫ s in (0 : ℝ)..t, D.W (t - s) (D.R (ext hτ v s) - D.R (ext hτ w s))) := by
    unfold Phi
    have : (∫ s in (0 : ℝ)..t, D.W (t - s) (D.R (ext hτ v s) - D.R (ext hτ w s))) =
        (∫ s in (0 : ℝ)..t, D.W (t - s) (D.R (ext hτ v s))) -
          ∫ s in (0 : ℝ)..t, D.W (t - s) (D.R (ext hτ w s)) := by
      rw [← intervalIntegral.integral_sub i1 i2]
      exact intervalIntegral.integral_congr fun s _ => map_sub _ _ _
    rw [this]; abel
  rw [e, norm_neg]
  refine h2.trans ?_
  have := D.CW_nonneg; have := D.Lam_nonneg
  have h3 : D.CW * (t + 2 * Real.sqrt t) ≤ D.CW * (τ + 2 * Real.sqrt τ) := by
    have := Real.sqrt_le_sqrt ht.2
    gcongr; exact ht.2
  calc D.CW * (t + 2 * Real.sqrt t) * (D.Lam * (2 * ρ1) * ‖v - w‖)
      ≤ D.CW * (τ + 2 * Real.sqrt τ) * (D.Lam * (2 * ρ1) * ‖v - w‖) := by
        gcongr
    _ = _ := by ring

end Exist

/-- **Local existence** (Henry, Thm 3.3.3): for `‖u_0‖ ≤ ρ0` with `2Mρ0 ≤ r0`, a mild solution
exists on `[0, aStar]` (a time independent of `u_0`, `ρ0`), with `‖u_t‖ ≤ 2Mρ0`. Banach fixed point
in `C([0,aStar], E)`. -/
theorem local_exists {ρ0 : ℝ} (hρ0 : 0 ≤ ρ0) (hρ : 2 * D.M * ρ0 ≤ D.r0) {u0 : E}
    (hu0 : ‖u0‖ ≤ ρ0) :
    ∃ u : ℝ → E, D.MildOn u0 u (aStar D) ∧ ∀ s ∈ Icc 0 (aStar D), ‖u s‖ ≤ 2 * D.M * ρ0 := by
  set τ := aStar D with hτdef
  have hτ : 0 ≤ τ := (aStar_pos D).le
  set ρ1 := 2 * D.M * ρ0 with hρ1
  have hM := D.one_le_M
  have hρ1nn : 0 ≤ ρ1 := by positivity
  have hCW := D.CW_nonneg
  have hLam := D.Lam_nonneg
  have hsq : 0 ≤ Real.sqrt τ := Real.sqrt_nonneg _
  set k : ℝ := D.CW * (τ + 2 * Real.sqrt τ) * (2 * D.Lam * ρ1) with hk
  have hk0 : 0 ≤ k := by positivity
  have hk1 : k ≤ 1 / 2 := by
    refine le_trans ?_ (aStar_spec D hτ le_rfl)
    have : D.CW * (τ + 2 * Real.sqrt τ) * (2 * D.Lam * ρ1) ≤
        D.CW * (τ + 2 * Real.sqrt τ) * (2 * D.Lam * D.r0) := by gcongr
    calc k ≤ _ := this
      _ = _ := by ring
  have hbd : ∀ v : C(Icc (0 : ℝ) τ, E), ‖v‖ ≤ ρ1 → ∀ t ∈ Icc 0 τ, ‖Phi D hτ u0 v t‖ ≤ ρ1 := by
    intro v hv t ht
    have := Phi_norm_le D hτ u0 hu0 hv hρ ht
    have e : D.CW * (τ + 2 * Real.sqrt τ) * (D.Lam * ρ1 ^ 2) = k * ρ1 / 2 := by rw [hk]; ring
    rw [e] at this
    have : k * ρ1 / 2 ≤ ρ1 / 4 := by nlinarith
    have : D.M * ρ0 = ρ1 / 2 := by rw [hρ1]; ring
    linarith
  let X := Metric.closedBall (0 : C(Icc (0 : ℝ) τ, E)) ρ1
  have hX : ∀ v : X, ‖(v : C(Icc (0 : ℝ) τ, E))‖ ≤ ρ1 := fun v =>
    mem_closedBall_zero_iff.1 v.2
  let Ψ : X → X := fun v => ⟨⟨(Icc 0 τ).domRestrict (Phi D hτ u0 v.1),
    (Phi_cont D hτ u0 ((hX v).trans hρ)).domRestrict⟩, by
      rw [mem_closedBall_zero_iff, ContinuousMap.norm_le _ hρ1nn]
      intro x
      exact hbd v.1 (hX v) x.1 x.2⟩
  have hΨ : ContractingWith k.toNNReal Ψ := by
    refine ⟨?_, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    · rw [← NNReal.coe_lt_coe, Real.coe_toNNReal k hk0]; simp only [NNReal.coe_one]; linarith
    · rw [Real.coe_toNNReal k hk0, Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
      show ‖(⟨(Icc 0 τ).domRestrict (Phi D hτ u0 x.1), _⟩ - ⟨(Icc 0 τ).domRestrict (Phi D hτ u0 y.1), _⟩ : C(Icc (0 : ℝ) τ, E))‖ ≤ k * ‖x.1 - y.1‖
      rw [ContinuousMap.norm_le _ (by positivity)]
      intro t
      exact Phi_diff_le D hτ u0 (hX x) (hX y) hρ t.2
  have : Nonempty X := ⟨⟨0, by simp [X, hρ1nn]⟩⟩
  have : CompleteSpace X := Metric.isClosed_closedBall.completeSpace_coe
  set v := ContractingWith.fixedPoint Ψ hΨ with hv
  have hfix : Ψ v = v := ContractingWith.fixedPoint_isFixedPt (f := Ψ) hΨ
  refine ⟨ext hτ v.1, ⟨(ext_cont hτ v.1).continuousOn, fun t ht => ?_⟩, fun s hs => ?_⟩
  · have := congrArg (fun z : X => z.1 ⟨t, ht⟩) hfix
    rw [ext_of_mem hτ v.1 ht, ← this]
    rfl
  · exact (norm_ext_le hτ v.1 s).trans (hX v)

variable {D}
lemma MildOn.zero {u0 : E} {u : ℝ → E} {T : ℝ} (h : D.MildOn u0 u T) (hT : 0 ≤ T) :
    u 0 = u0 := by
  simpa [D.S_zero] using h.2 0 ⟨le_rfl, hT⟩

/-- **Local stability** (Henry 3.3.3, the contraction estimate): on `[0,b]`, `b ≤ aStar`, two mild
solutions in the `r0`-ball satisfy `sup ‖u - v‖ ≤ 2M ‖u_0 - v_0‖`. -/
theorem stab_local {u0 v0 : E} {u v : ℝ → E} {b : ℝ} (hb0 : 0 ≤ b) (hb : b ≤ aStar D)
    (hu : D.MildOn u0 u b) (hv : D.MildOn v0 v b) (hub : D.InBall u b) (hvb : D.InBall v b) :
    ∀ t ∈ Icc 0 b, ‖u t - v t‖ ≤ 2 * D.M * ‖u0 - v0‖ := by
  have hcont : ContinuousOn (fun t => ‖u t - v t‖) (Icc 0 b) := (hu.1.sub hv.1).norm
  obtain ⟨t0, ht0, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hb0) hcont
  have hm : ∀ t ∈ Icc 0 b, ‖u t - v t‖ ≤ ‖u t0 - v t0‖ := fun t ht => hmax ht
  set m := ‖u t0 - v t0‖ with hmdef
  have hm0 : 0 ≤ m := norm_nonneg _
  have hRu := continuousOn_R_comp hu.1 hub
  have hRv := continuousOn_R_comp hv.1 hvb
  have hb' : b ≤ b := le_rfl
  have i1 := (kernel_int (D := D) hb0 hRu).1 t0 ht0
  have i2 := (kernel_int (D := D) hb0 hRv).1 t0 ht0
  have e : u t0 - v t0 = D.S t0 (u0 - v0) -
      ∫ s in (0 : ℝ)..t0, D.W (t0 - s) (D.R (u s) - D.R (v s)) := by
    rw [hu.2 t0 ht0, hv.2 t0 ht0, map_sub]
    have : (∫ s in (0 : ℝ)..t0, D.W (t0 - s) (D.R (u s) - D.R (v s))) =
        (∫ s in (0 : ℝ)..t0, D.W (t0 - s) (D.R (u s))) -
          ∫ s in (0 : ℝ)..t0, D.W (t0 - s) (D.R (v s)) := by
      rw [← intervalIntegral.integral_sub i1 i2]
      exact intervalIntegral.integral_congr fun s _ => map_sub _ _ _
    rw [this]; abel
  have h2 := norm_int_W_le (D := D) ht0.1 (fun s => D.R (u s) - D.R (v s))
    (ρ := D.Lam * (2 * D.r0) * m) (fun s hs => by
      have hs' : s ∈ Icc 0 b := ⟨hs.1.le, hs.2.trans ht0.2⟩
      refine (D.R_lip _ _ (hub s hs') (hvb s hs')).trans ?_
      calc D.Lam * (‖u s‖ + ‖v s‖) * ‖u s - v s‖ ≤ D.Lam * (2 * D.r0) * m := by
            have h0 := D.Lam_nonneg
            have h1 := hub s hs'; have h2 := hvb s hs'; have h3 := hm s hs'
            have h4 := D.r0_pos
            exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) h0) h3 (norm_nonneg _)
              (by positivity))
  have h1 : ‖D.S t0 (u0 - v0)‖ ≤ D.M * ‖u0 - v0‖ :=
    ((D.S t0).le_opNorm _).trans (mul_le_mul_of_nonneg_right (D.S_bd t0 ht0.1) (norm_nonneg _))
  have h3 : D.CW * (t0 + 2 * Real.sqrt t0) * (D.Lam * (2 * D.r0) * m) ≤ m / 2 := by
    have := aStar_spec D ht0.1 (ht0.2.trans hb)
    calc D.CW * (t0 + 2 * Real.sqrt t0) * (D.Lam * (2 * D.r0) * m)
        = (D.CW * (2 * D.Lam * D.r0) * (t0 + 2 * Real.sqrt t0)) * m := by ring
      _ ≤ (1 / 2) * m := by gcongr
      _ = m / 2 := by ring
  have hmm : m ≤ D.M * ‖u0 - v0‖ + m / 2 := by
    calc m = ‖u t0 - v t0‖ := rfl
      _ = _ := by rw [e]
      _ ≤ ‖D.S t0 (u0 - v0)‖ + ‖∫ s in (0 : ℝ)..t0, D.W (t0 - s) (D.R (u s) - D.R (v s))‖ :=
          norm_sub_le _ _
      _ ≤ _ := by linarith
  intro t ht
  have := hm t ht
  linarith

/-- **Lipschitz dependence on the initial datum, blockwise**: two mild solutions in the `r0`-ball
on `[0,T]` satisfy `‖u_t - v_t‖ ≤ (2M)^n ‖u_0 - v_0‖` for `t ≤ n · aStar`. -/
theorem lip_dep_nat {u0 v0 : E} {u v : ℝ → E} {T : ℝ} (hu : D.MildOn u0 u T)
    (hv : D.MildOn v0 v T) (hub : D.InBall u T) (hvb : D.InBall v T) :
    ∀ n : ℕ, ∀ t ∈ Icc 0 T, t ≤ n * aStar D → ‖u t - v t‖ ≤ (2 * D.M) ^ n * ‖u0 - v0‖ := by
  intro n
  induction n with
  | zero =>
    intro t ht h0
    have : t = 0 := le_antisymm (by simpa using h0) ht.1
    subst this
    rw [hu.zero ht.2, hv.zero ht.2]; simp
  | succ n ih =>
    intro t ht hn
    have ha := aStar_pos D
    have hM2 : 1 ≤ 2 * D.M := by linarith [D.one_le_M]
    by_cases h : t ≤ n * aStar D
    · refine (ih t ht h).trans ?_
      gcongr
      exact Nat.le_succ n
    · have hlt := not_le.1 h
      set t1 := (n : ℝ) * aStar D with ht1def
      have ht1 : 0 ≤ t1 := by positivity
      have hs0 : 0 ≤ t - t1 := by linarith
      have hss : t - t1 ≤ aStar D := by
        have : ((n + 1 : ℕ) : ℝ) * aStar D = t1 + aStar D := by push_cast; ring
        linarith
      have htT : t1 + (t - t1) ≤ T := by linarith [ht.2]
      have hu' := mildOn_shift ht1 hs0 (mildOn_mono hu htT) (inBall_mono hub htT)
      have hv' := mildOn_shift ht1 hs0 (mildOn_mono hv htT) (inBall_mono hvb htT)
      have hub' : D.InBall (fun r => u (t1 + r)) (t - t1) := fun r hr =>
        hub _ ⟨by linarith [hr.1], by linarith [hr.2, ht.2]⟩
      have hvb' : D.InBall (fun r => v (t1 + r)) (t - t1) := fun r hr =>
        hvb _ ⟨by linarith [hr.1], by linarith [hr.2, ht.2]⟩
      have := stab_local hs0 hss hu' hv' hub' hvb' (t - t1) ⟨hs0, le_rfl⟩
      simp only [add_sub_cancel] at this
      have h1 := ih t1 ⟨ht1, by linarith [ht.2]⟩ le_rfl
      calc ‖u t - v t‖ ≤ 2 * D.M * ‖u t1 - v t1‖ := this
        _ ≤ 2 * D.M * ((2 * D.M) ^ n * ‖u0 - v0‖) := by gcongr
        _ = _ := by ring

/-- **(c) Continuous (Lipschitz) dependence on the initial datum**: `‖u_t - v_t‖ ≤ (2M)^{⌈t/a⌉} ‖u_0 - v_0‖`. In particular, on `[0, aStar]`, `‖u_t - v_t‖ ≤ 2M ‖u_0-v_0‖`. -/
theorem lip_dep {u0 v0 : E} {u v : ℝ → E} {T : ℝ} (hu : D.MildOn u0 u T)
    (hv : D.MildOn v0 v T) (hub : D.InBall u T) (hvb : D.InBall v T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖u t - v t‖ ≤ (2 * D.M) ^ ⌈t / aStar D⌉₊ * ‖u0 - v0‖ :=
  lip_dep_nat hu hv hub hvb _ t ht (by
    have ha := aStar_pos D
    have := Nat.le_ceil (t / aStar D)
    rwa [div_le_iff₀ ha] at this)

/-- **Uniqueness** of the mild solution in the `r0`-ball. -/
theorem unique {u0 : E} {u v : ℝ → E} {T : ℝ} (hu : D.MildOn u0 u T)
    (hv : D.MildOn u0 v T) (hub : D.InBall u T) (hvb : D.InBall v T) :
    ∀ t ∈ Icc 0 T, u t = v t := fun t ht => by
  have := lip_dep hu hv hub hvb ht
  simp only [sub_self, norm_zero, mul_zero] at this
  exact sub_eq_zero.1 (norm_le_zero_iff.1 this)

/-! ### Continuation and maximal solutions -/

/-- The admissible durations for the datum `u0`: those `T ≥ 0` carrying a mild solution on
`[0,T]` inside the `r0`-ball. -/
def Adm (D : MildSetting E) (u0 : E) : Set ℝ :=
  {T | 0 ≤ T ∧ ∃ u : ℝ → E, D.MildOn u0 u T ∧ D.InBall u T}

/-- The radius up to which a state may be restarted: `ρ_a = r0 / (2M)`. -/
def rhoA (D : MildSetting E) : ℝ := D.r0 / (2 * D.M)

lemma rhoA_pos : 0 < rhoA D := by
  have := D.r0_pos; have := D.one_le_M
  unfold rhoA; positivity

lemma two_M_rhoA : 2 * D.M * rhoA D = D.r0 := by
  have : D.M ≠ 0 := by linarith [D.one_le_M]
  unfold rhoA; field_simp

/-- **Restart/continuation step** (b): from a mild solution on `[0,t1]` in the ball with
`‖u_{t1}‖ ≤ r0/(2M)`, extend it to `[0, t1 + aStar]`, still in the ball. -/
theorem extend_step {u0 : E} {u : ℝ → E} {t1 : ℝ} (ht1 : 0 ≤ t1) (hu : D.MildOn u0 u t1)
    (hub : D.InBall u t1) (hs : ‖u t1‖ ≤ rhoA D) :
    ∃ w : ℝ → E, D.MildOn u0 w (t1 + aStar D) ∧ D.InBall w (t1 + aStar D) ∧
      ∀ s ∈ Icc 0 t1, w s = u s := by
  obtain ⟨v, hv, hvb⟩ := local_exists (D := D) (ρ0 := rhoA D) (rhoA_pos).le
    (two_M_rhoA (D := D)).le hs
  rw [two_M_rhoA] at hvb
  obtain ⟨h1, h2⟩ := mildOn_concat ht1 (aStar_pos D).le hu hub hv hvb
  exact ⟨glue u v t1, h1, h2, fun s hsI => glue_left hsI.2⟩

/-- Maximal mild solution. For `‖u_0‖ ≤ r0/(2M)` there is a function `u` and a maximal time
`Tm ∈ [aStar, ∞]` such that `u` is a mild solution in the `r0`-ball on every `[0,T]`, `T < Tm`,
and every solution in the `r0`-ball lives on a subinterval of `[0,Tm)` (up to its endpoint);
if `Tm < ∞`, then `‖u_t‖` exceeds the restart radius `r0/(2M)` at times arbitrarily close to
`Tm` (otherwise the solution could be continued by `extend_step`). -/
theorem exists_maximal {u0 : E} (hu0 : ‖u0‖ ≤ rhoA D) :
    ∃ (Tm : ENNReal) (u : ℝ → E),
      ENNReal.ofReal (aStar D) ≤ Tm ∧
      (∀ T : ℝ, 0 ≤ T → ENNReal.ofReal T < Tm → D.MildOn u0 u T ∧ D.InBall u T) ∧
      (∀ (T : ℝ) (y : ℝ → E), D.MildOn u0 y T → D.InBall y T → ENNReal.ofReal T ≤ Tm) ∧
      (Tm ≠ ⊤ → ∀ T0 : ℝ, ENNReal.ofReal T0 < Tm →
        ∃ t, T0 < t ∧ ENNReal.ofReal t < Tm ∧ rhoA D < ‖u t‖) := by
  classical
  set A := Adm D u0 with hA
  have hAmono : ∀ {T T' : ℝ}, T ∈ A → 0 ≤ T' → T' ≤ T → T' ∈ A := by
    rintro T T' ⟨hT0, y, hy, hyb⟩ h0 hle
    exact ⟨h0, y, mildOn_mono hy hle, inBall_mono hyb hle⟩
  have hmemA : aStar D ∈ A := by
    obtain ⟨v, hv, hvb⟩ := local_exists (D := D) (ρ0 := rhoA D) (rhoA_pos).le
      (two_M_rhoA (D := D)).le hu0
    rw [two_M_rhoA] at hvb
    exact ⟨(aStar_pos D).le, v, hv, hvb⟩
  let Tm : ENNReal := sSup (ENNReal.ofReal '' A)
  have hle_Tm : ∀ T ∈ A, ENNReal.ofReal T ≤ Tm := fun T hT => le_sSup ⟨T, hT, rfl⟩
  let uf : ℝ → E := fun t => if h : t ∈ A then Classical.choose h.2 t else 0
  have hufspec : ∀ T y, D.MildOn u0 y T → D.InBall y T → ∀ t ∈ Icc 0 T, uf t = y t := by
    intro T y hy hyb t ht
    have htA : t ∈ A := ⟨ht.1, y, mildOn_mono hy ht.2, inBall_mono hyb ht.2⟩
    simp only [uf, htA, ↓reduceDIte]
    obtain ⟨hz, hzb⟩ := Classical.choose_spec htA.2
    exact unique hz (mildOn_mono hy ht.2) hzb (inBall_mono hyb ht.2) t ⟨ht.1, le_rfl⟩
  have hsol : ∀ T : ℝ, 0 ≤ T → ENNReal.ofReal T < Tm → D.MildOn u0 uf T ∧ D.InBall uf T := by
    intro T hT0 hT
    obtain ⟨x, ⟨T', hT', rfl⟩, hx⟩ := lt_sSup_iff.1 hT
    have hTT' : T < T' := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hT0).1 hx
    obtain ⟨hT'0, y, hy, hyb⟩ := hT'
    refine ⟨mildOn_congr (mildOn_mono hy hTT'.le) (fun s hs =>
      hufspec T' y hy hyb s ⟨hs.1, hs.2.trans hTT'.le⟩), fun s hs => ?_⟩
    rw [hufspec T' y hy hyb s ⟨hs.1, hs.2.trans hTT'.le⟩]
    exact hyb s ⟨hs.1, hs.2.trans hTT'.le⟩
  refine ⟨Tm, uf, hle_Tm _ hmemA, hsol, fun T y hy hyb => ?_, ?_⟩
  · by_cases hT : 0 ≤ T
    · exact hle_Tm T ⟨hT, y, hy, hyb⟩
    · rw [ENNReal.ofReal_of_nonpos (not_le.1 hT).le]; exact zero_le
  · intro hTm T0 hT0
    by_contra hcon
    push Not at hcon
    have ha := aStar_pos D
    have hTr : aStar D ≤ Tm.toReal :=
      (ENNReal.ofReal_le_iff_le_toReal hTm).1 (hle_Tm _ hmemA)
    have hTrpos : 0 < Tm.toReal := lt_of_lt_of_le ha hTr
    have hT0r : T0 < Tm.toReal := by
      by_cases h0 : 0 ≤ T0
      · exact (ENNReal.ofReal_lt_iff_lt_toReal h0 hTm).1 hT0
      · linarith [not_le.1 h0]
    set L := max (max T0 0) (Tm.toReal - aStar D / 2) with hL
    have hLlt : L < Tm.toReal := max_lt (max_lt hT0r hTrpos) (by linarith)
    set t1 := (L + Tm.toReal) / 2 with ht1def
    have ht1L : L < t1 := by linarith
    have ht1T : t1 < Tm.toReal := by linarith
    have hT0t : T0 < t1 := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) ht1L
    have h0t : 0 < t1 := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) ht1L
    have hhalf : Tm.toReal - aStar D / 2 < t1 := lt_of_le_of_lt (le_max_right _ _) ht1L
    have hlt : ENNReal.ofReal t1 < Tm := (ENNReal.ofReal_lt_iff_lt_toReal h0t.le hTm).2 ht1T
    obtain ⟨hm, hb⟩ := hsol t1 h0t.le hlt
    obtain ⟨w, hw, hwb, -⟩ := extend_step h0t.le hm hb (hcon t1 hT0t hlt)
    have := hle_Tm (t1 + aStar D) ⟨by linarith, w, hw, hwb⟩
    have := (ENNReal.ofReal_le_iff_le_toReal hTm).1 this
    linarith
/-- **Global existence from an a priori bound** (continuation criterion): if every mild solution in
the `r0`-ball stays `≤ r0/(2M)` (e.g. by the stability estimate of T3-2), then the solution is
global. -/
theorem exists_global {u0 : E} (hu0 : ‖u0‖ ≤ rhoA D)
    (hbound : ∀ (T : ℝ) (y : ℝ → E), D.MildOn u0 y T → D.InBall y T →
      ∀ s ∈ Icc 0 T, ‖y s‖ ≤ rhoA D) :
    ∃ u : ℝ → E, ∀ T : ℝ, 0 ≤ T → D.MildOn u0 u T ∧ D.InBall u T := by
  obtain ⟨Tm, u, hle, hsol, -, hcont⟩ := exists_maximal hu0
  have hTm : Tm = ⊤ := by
    by_contra hne
    have hpos : ENNReal.ofReal 0 < Tm := by
      rw [ENNReal.ofReal_zero]; exact lt_of_lt_of_le (ENNReal.ofReal_pos.2 (aStar_pos D)) hle
    obtain ⟨t, ht0, htm, hbig⟩ := hcont hne 0 hpos
    obtain ⟨hm, hb⟩ := hsol t ht0.le htm
    exact absurd (hbound t u hm hb t ⟨ht0.le, le_rfl⟩) (not_le.2 hbig)
  exact ⟨u, fun T hT => hsol T hT (by rw [hTm]; exact ENNReal.ofReal_lt_top)⟩

end MildSetting
end T3
end Kuramoto
