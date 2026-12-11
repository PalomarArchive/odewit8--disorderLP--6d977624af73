module

public import KuramotoLean.T3.MeanField
public import KuramotoLean.T3.Stability

/-!
# The coefficient ODE of the PDE path (T3-4, part 1)

Luçon–Poquet §7 step 1.  From the mild form `u_t = e^{tL}u_0 - ∫ W(t-s) R(u_s) ds` of a frame-`0`
block we derive the weak form tested against smooth mean-zero `h`:
`⟨u_t,H⟩ - ⟨u_0,H⟩ = ∫_0^t (⟨u_s, L*h⟩ + ⟨R(u_s), ∂h⟩) ds`, using only the T1 fields
`generator_adj`, `Tadj_add`, `Tadj_incl`, `dual`.
-/

@[expose] public section

noncomputable section

namespace Kuramoto
namespace T3

open Set MeasureTheory Filter Topology Real
open scoped ComplexConjugate

section PartA

variable {P : Params} {δ r : ℝ} {hr : SelfCons P δ r} (LA : LinearAt P δ r hr)

lemma Tadj1_zero : LA.I.Tadj 1 0 0 = ContinuousLinearMap.id ℝ (Hd P) := by
  have h := T_eq_adjoint LA 0 le_rfl
  rw [LA.I.T_zero] at h
  have h2 := (ContinuousLinearMap.eq_adjoint_iff _ _).1 h
  refine ContinuousLinearMap.ext fun y => ?_
  refine ext_inner_left ℝ fun x => ?_
  have := h2 x y
  simpa using this.symm

lemma Tadj2_zero : LA.I.Tadj 2 0 0 = ContinuousLinearMap.id ℝ (Hd P) := by
  refine ContinuousLinearMap.ext fun y => ?_
  apply Moments.inclH_injective (P := P) (s := 2) (t := 1) (by norm_num)
  have := congrArg (fun A => A y) (LA.I.Tadj_incl 2 1 (by norm_num) 0 0)
  simp only [ContinuousLinearMap.comp_apply] at this
  change (ContinuousLinearMap.restrictScalars ℝ (inclH P 2 1 (by norm_num))) _ = _
  rw [this, Tadj1_zero]
  rfl

lemma rotv_zero_q : rotv P 0 (qvec P δ (2 * P.K * r)) = qvec P δ (2 * P.K * r) := by
  funext k t; simp [rotv]

/-- `generator_adj` at the phase `ψ = 0`. -/
lemma gen_adj0 {s : ℝ} (hs : 1 ≤ s) {h : Idx P.d → ℝ → ℝ} (hh : SmoothPer P h)
    (hm : ∀ k, ∫ θ in (0 : ℝ)..(2 * Real.pi), h k θ = 0) :
    HasDerivWithinAt (fun t => LA.I.Tadj s 0 t (funH P s h hh))
      (funH P s (Ladj P δ (qvec P δ (2 * P.K * r)) h)
        (SmoothPer.ladj (smoothPer_qvec δ _) hh δ)) (Ici 0) 0 := by
  have := LA.I.generator_adj s hs 0 h hh hm
  simp only [rotv_zero_q] at this
  exact this

lemma adjB_funH {τ : ℝ} (hτ : 0 < τ) {h : Idx P.d → ℝ → ℝ} (hh : SmoothPer P h) :
    adjB LA τ (funH P 1 h hh) = LA.I.Tadj 2 0 τ (funH P 2 h hh) := by
  apply Moments.inclH_injective (P := P) (s := 1 + 2 * (1 / 2 : ℝ)) (t := 1) (by norm_num)
  rw [(adjB_spec LA hτ _).1]
  have this : inclH P 2 1 (by norm_num) (LA.I.Tadj 2 0 τ (funH P 2 h hh)) =
      LA.I.Tadj 1 0 τ (inclH P 2 1 (by norm_num) (funH P 2 h hh)) :=
    congrArg (fun A => A (funH P 2 h hh)) (LA.I.Tadj_incl 2 1 (by norm_num) 0 τ)
  rw [funH_incl hh 2 1 (by norm_num)] at this
  rw [inclH_congr_level (by norm_num) 1 (by norm_num) (by norm_num : (1:ℝ) ≤ 2)]
  exact this.symm

/-- `∂_θ e^{τL*} h → ∂_θ h` in `Hd` as `τ → 0⁺`. -/
lemma Dfun_tendsto {h : Idx P.d → ℝ → ℝ} (hh : SmoothPer P h)
    (hm : ∀ k, ∫ θ in (0 : ℝ)..(2 * Real.pi), h k θ = 0) :
    Tendsto (fun τ => Dfun LA τ (funH P 1 h hh)) (𝓝[>] 0)
      (𝓝 (funH P 1 (fun k => _root_.deriv (h k)) (fun k => (hh k).deriv))) := by
  have hg := (gen_adj0 LA (s := 2) (by norm_num) hh hm).continuousWithinAt
  have h0 : LA.I.Tadj 2 0 0 (funH P 2 h hh) = funH P 2 h hh := by rw [Tadj2_zero]; rfl
  simp only [ContinuousWithinAt] at hg
  rw [h0] at hg
  have hg' : Tendsto (fun τ => LA.I.Tadj 2 0 τ (funH P 2 h hh)) (𝓝[>] 0) (𝓝 (funH P 2 h hh)) :=
    hg.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
  have hc := ((mapH P Kuramoto.deriv).continuous.tendsto _).comp hg'
  have e := funH_deriv hh 2
  rw [show (2 : ℝ) - 1 = 1 by norm_num] at e
  rw [e]
  refine hc.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with τ hτ
  rw [Dfun_apply LA hτ, adjB_funH LA hτ hh]
  rfl

/-- The averaged convolution tends to the product of the limits. -/
lemma lim_conv {g D : ℝ → Hd P} {D0 : Hd P}
    (hg : ContinuousWithinAt g (Ici 0) 0) (hD : Tendsto D (𝓝[>] 0) (𝓝 D0))
    {s0 : ℝ} (hs0 : 0 < s0)
    (hint : ∀ s ∈ Ioc 0 s0, IntervalIntegrable (fun r => inner ℝ (g r) (D (s - r))) volume 0 s) :
    Tendsto (fun s => s⁻¹ * ∫ r in (0 : ℝ)..s, inner ℝ (g r) (D (s - r))) (𝓝[>] 0)
      (𝓝 (inner ℝ (g 0) D0)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  set M0 : ℝ := ‖D0‖ + ‖g 0‖ + 1 with hM0
  have hM0p : 0 < M0 := by positivity
  set ε1 : ℝ := min 1 (ε / (2 * M0)) with hε1
  have hε1p : 0 < ε1 := lt_min one_pos (by positivity)
  have hε1a : ε1 ≤ 1 := min_le_left _ _
  have hε1b : ε1 * M0 ≤ ε / 2 := by
    calc ε1 * M0 ≤ ε / (2 * M0) * M0 := by gcongr; exact min_le_right _ _
      _ = ε / 2 := by field_simp
  obtain ⟨η2, hη2, h2⟩ := (Metric.continuousWithinAt_iff.1 hg) ε1 hε1p
  obtain ⟨η1, hη1, h1⟩ := (Metric.tendsto_nhdsWithin_nhds.1 hD) ε1 hε1p
  refine ⟨min (min η1 η2) s0, lt_min (lt_min hη1 hη2) hs0, fun s hs hsd => ?_⟩
  have hs0' : 0 < s := hs
  rw [Real.dist_eq, sub_zero, abs_of_pos hs0'] at hsd
  have hsη1 : s < η1 := lt_of_lt_of_le hsd ((min_le_left _ _).trans (min_le_left _ _))
  have hsη2 : s < η2 := lt_of_lt_of_le hsd ((min_le_left _ _).trans (min_le_right _ _))
  have hss0 : s ≤ s0 := (lt_of_lt_of_le hsd (min_le_right _ _)).le
  have hI := hint s ⟨hs0', hss0⟩
  set c0 := inner ℝ (g 0) D0 with hc0
  have e1 : s⁻¹ * (∫ r in (0 : ℝ)..s, inner ℝ (g r) (D (s - r))) - c0 =
      s⁻¹ * ∫ r in (0 : ℝ)..s, (inner ℝ (g r) (D (s - r)) - c0) := by
    rw [intervalIntegral.integral_sub hI (by simp), intervalIntegral.integral_const]
    simp only [sub_zero, smul_eq_mul]
    field_simp
  have hb : ‖∫ r in (0 : ℝ)..s, (inner ℝ (g r) (D (s - r)) - c0)‖ ≤ ε1 * M0 * s := by
    have := intervalIntegral.norm_integral_le_of_norm_le (a := 0) (b := s) hs0'.le
      (f := fun r => inner ℝ (g r) (D (s - r)) - c0) (g := fun _ => ε1 * M0)
      (μ := volume) ?_ (by simp)
    · have h3 : ∫ _t in (0 : ℝ)..s, ε1 * M0 = ε1 * M0 * s := by simp; ring
      rw [h3] at this; exact this
    · filter_upwards [(countable_singleton s).ae_notMem volume] with r hrs hr
      have hr0 : 0 < r := hr.1
      have hrs' : r < s := lt_of_le_of_ne hr.2 (by simpa using hrs)
      have hg1 : dist (g r) (g 0) < ε1 := h2 (le_of_lt hr0) (by
        rw [Real.dist_eq, sub_zero, abs_of_pos hr0]; linarith)
      have hD1 : dist (D (s - r)) D0 < ε1 := h1 (by simp; linarith) (by
        rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith)
      rw [dist_eq_norm] at hg1 hD1
      have e : inner ℝ (g r) (D (s - r)) - c0 =
          inner ℝ (g r - g 0) (D (s - r)) + inner ℝ (g 0) (D (s - r) - D0) := by
        rw [inner_sub_left, inner_sub_right, hc0]; ring
      rw [Real.norm_eq_abs, e]
      refine (abs_add_le _ _).trans ?_
      have a1 := abs_real_inner_le_norm (g r - g 0) (D (s - r))
      have a2 := abs_real_inner_le_norm (g 0) (D (s - r) - D0)
      have hDn : ‖D (s - r)‖ ≤ ‖D0‖ + 1 := by
        have := norm_le_norm_add_norm_sub' (D (s - r)) D0
        linarith
      have n1 := norm_nonneg (g r - g 0)
      have n2 := norm_nonneg (D (s - r) - D0)
      have n3 := norm_nonneg (g 0)
      calc _ ≤ ‖g r - g 0‖ * ‖D (s - r)‖ + ‖g 0‖ * ‖D (s - r) - D0‖ := add_le_add a1 a2
        _ ≤ ε1 * (‖D0‖ + 1) + ‖g 0‖ * ε1 := by gcongr
        _ ≤ ε1 * M0 := by rw [hM0]; nlinarith
  rw [Real.dist_eq, e1, abs_mul, abs_of_pos (inv_pos.2 hs0')]
  calc s⁻¹ * |∫ r in (0 : ℝ)..s, (inner ℝ (g r) (D (s - r)) - c0)| ≤ s⁻¹ * (ε1 * M0 * s) := by
        gcongr; simpa using hb
    _ = ε1 * M0 := by field_simp
    _ < ε := by linarith

lemma intInt_clm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (L : E →L[ℝ] F) {f : ℝ → E} {a b : ℝ}
    (h : IntervalIntegrable f volume a b) : IntervalIntegrable (fun x => L (f x)) volume a b :=
  ⟨L.integrable_comp h.1, L.integrable_comp h.2⟩

section Main

variable {r0 : ℝ} (hr0 : 0 < r0)

lemma inner_T {s : ℝ} (hs : 0 ≤ s) (x y : Hd P) :
    inner ℝ (LA.I.T (-1) 0 s x) y = inner ℝ x (LA.I.Tadj 1 0 s y) := by
  rw [T_eq_adjoint LA s hs, ContinuousLinearMap.adjoint_inner_left]

lemma inner_Wclm (τ : ℝ) (x y : Hd P) :
    inner ℝ (Wclm LA τ x) y = -inner ℝ x (Dfun LA τ y) := by
  unfold Wclm
  rw [neg_apply, inner_neg_left, ContinuousLinearMap.adjoint_inner_left]

/-- **Weak form of a frame-`0` mild block**, tested against a smooth mean-zero `h`. -/
theorem mild_weak {u0 : Hd P} {u : ℝ → Hd P} {T : ℝ} (hT : 0 ≤ T)
    (hm : (setting LA r0 hr0).MildOn u0 u T) (hb : (setting LA r0 hr0).InBall u T)
    {h : Idx P.d → ℝ → ℝ} (hh : SmoothPer P h)
    (hmean : ∀ k, ∫ θ in (0 : ℝ)..(2 * Real.pi), h k θ = 0) :
    ∀ t ∈ Icc 0 T,
      inner ℝ (u t) (funH P 1 h hh) - inner ℝ (u 0) (funH P 1 h hh) =
      ∫ s in (0 : ℝ)..t,
        (inner ℝ (u s) (funH P 1 (Ladj P δ (qvec P δ (2 * P.K * r)) h)
            (SmoothPer.ladj (smoothPer_qvec δ _) hh δ)) +
          inner ℝ (Rdet δ (2 * P.K * r) 0 (u s))
            (funH P 1 (fun k => _root_.deriv (h k)) (fun k => (hh k).deriv))) := by
  set D := setting LA r0 hr0 with hD
  set H := funH P 1 h hh with hH
  set G := funH P 1 (Ladj P δ (qvec P δ (2 * P.K * r)) h)
    (SmoothPer.ladj (smoothPer_qvec δ _) hh δ) with hG
  set D0 := funH P 1 (fun k => _root_.deriv (h k)) (fun k => (hh k).deriv) with hD0
  have hRc : ContinuousOn (fun s => Rdet δ (2 * P.K * r) 0 (u s)) (Icc 0 T) :=
    MildSetting.continuousOn_R_comp hm.1 hb
  set Φ : ℝ → ℝ := fun s => inner ℝ (u s) G + inner ℝ (Rdet δ (2 * P.K * r) 0 (u s)) D0 with hΦ
  have hΦc : ContinuousOn Φ (Icc 0 T) :=
    (hm.1.inner continuousOn_const).add (hRc.inner continuousOn_const)
  have hEc : ContinuousOn (fun s => inner ℝ (u s) H) (Icc 0 T) := hm.1.inner continuousOn_const
  have hder : ∀ t1 ∈ Ico 0 T, HasDerivWithinAt (fun s => inner ℝ (u s) H) (Φ t1) (Ioi t1) t1 := by
    intro t1 ht1
    have hTt : 0 < T - t1 := by linarith [ht1.2]
    have hsh : D.MildOn (u t1) (fun s => u (t1 + s)) (T - t1) :=
      MildSetting.mildOn_shift ht1.1 hTt.le (by rwa [show t1 + (T - t1) = T by ring])
        (by rwa [show t1 + (T - t1) = T by ring])
    set g : ℝ → Hd P := fun a => Rdet δ (2 * P.K * r) 0 (u (t1 + a)) with hg
    have hgc : ContinuousOn g (Icc 0 (T - t1)) := by
      refine hRc.comp (continuousOn_const.add continuousOn_id) (fun a ha => ⟨by linarith [ha.1, ht1.1], by linarith [ha.2]⟩)
    have hkern := (MildSetting.kernel_int (D := D) hTt.le hgc).1
    have hint : ∀ s ∈ Ioc 0 (T - t1),
        IntervalIntegrable (fun r => inner ℝ (g r) (Dfun LA (s - r) H)) volume 0 s := by
      intro s hs
      have h1 := intInt_clm (innerSL ℝ H) (hkern s ⟨hs.1.le, hs.2⟩)
      have h2 := h1.neg
      refine h2.congr (fun a _ => ?_)
      show -(inner ℝ H (Wclm LA (s - a) (g a))) = _
      rw [real_inner_comm, inner_Wclm, neg_neg]
    have hid : ∀ s ∈ Icc 0 (T - t1),
        inner ℝ (u (t1 + s)) H - inner ℝ (u t1) H =
          inner ℝ (u t1) (LA.I.Tadj 1 0 s H - H) +
            ∫ a in (0 : ℝ)..s, inner ℝ (g a) (Dfun LA (s - a) H) := by
      intro s hs
      have h1 : u (t1 + s) = LA.I.T (-1) 0 s (u t1) - ∫ a in (0 : ℝ)..s, Wclm LA (s - a) (g a) :=
        hsh.2 s hs
      have hI := hkern s hs
      have h2 : inner ℝ (∫ a in (0 : ℝ)..s, Wclm LA (s - a) (g a)) H =
          ∫ a in (0 : ℝ)..s, inner ℝ (Wclm LA (s - a) (g a)) H := by
        have : ∫ a in (0 : ℝ)..s, inner ℝ H (Wclm LA (s - a) (g a)) =
            inner ℝ H (∫ a in (0 : ℝ)..s, Wclm LA (s - a) (g a)) :=
          (innerSL ℝ H).intervalIntegral_comp_comm hI
        rw [real_inner_comm, ← this]
        exact intervalIntegral.integral_congr fun a _ => real_inner_comm _ _
      rw [h1, inner_sub_left, inner_T LA hs.1, h2]
      simp_rw [inner_Wclm]
      rw [intervalIntegral.integral_neg, inner_sub_right]
      ring
    have hA : Tendsto (fun s : ℝ => inner ℝ (u t1) (s⁻¹ • (LA.I.Tadj 1 0 s H - H))) (𝓝[>] 0)
        (𝓝 (inner ℝ (u t1) G)) := by
      have h0 := (gen_adj0 LA (s := 1) le_rfl hh hmean)
      have eI : Ici (0 : ℝ) \ {0} = Ioi 0 := by
        ext x; simp [lt_iff_le_and_ne, eq_comm]
      rw [hasDerivWithinAt_iff_tendsto_slope, eI] at h0
      have h1 : slope (fun t => LA.I.Tadj 1 0 t (funH P 1 h hh)) 0 =
          fun s : ℝ => s⁻¹ • (LA.I.Tadj 1 0 s H - H) := by
        funext s; rw [slope_def_module, Tadj1_zero, sub_zero]; rfl
      rw [h1] at h0
      exact tendsto_const_nhds.inner h0
    have hB : Tendsto (fun s : ℝ => s⁻¹ * ∫ a in (0 : ℝ)..s, inner ℝ (g a) (Dfun LA (s - a) H))
        (𝓝[>] 0) (𝓝 (inner ℝ (Rdet δ (2 * P.K * r) 0 (u t1)) D0)) := by
      have hg0 : ContinuousWithinAt g (Ici 0) 0 := by
        refine ContinuousWithinAt.mono_of_mem_nhdsWithin ((hgc 0 ⟨le_rfl, hTt.le⟩)) (Icc_mem_nhdsGE hTt)
      have := lim_conv hg0 (Dfun_tendsto LA hh hmean) hTt hint
      simpa [hg] using this
    have hAB := hA.add hB
    have hmap : Tendsto (fun y : ℝ => y - t1) (𝓝[>] t1) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun y : ℝ => y - t1) (𝓝 t1) (𝓝 (t1 - t1)) :=
          (continuous_id.sub continuous_const).tendsto t1
        rw [sub_self] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with y hy
        simpa using hy
    rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)]
    have hlim := hAB.comp hmap
    have hΦt : inner ℝ (u t1) G + inner ℝ (Rdet δ (2 * P.K * r) 0 (u t1)) D0 = Φ t1 := rfl
    rw [hΦt] at hlim
    refine hlim.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT ht1.2, self_mem_nhdsWithin] with y hy hy'
    have hy0 : 0 < y - t1 := by linarith [hy'.out]
    have hs : y - t1 ∈ Icc 0 (T - t1) := ⟨hy0.le, by linarith [hy.2]⟩
    have := hid (y - t1) hs
    rw [add_sub_cancel] at this
    simp only [Function.comp, slope_def_module]
    rw [this, inner_smul_right, smul_eq_mul, mul_add]
  intro t ht
  have hder' := hder
  rw [← intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1
    (hEc.mono (Icc_subset_Icc_right ht.2))
    (fun x hx => hder x ⟨hx.1.le, lt_of_lt_of_le hx.2 ht.2⟩)
    ((hΦc.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)]

end Main


end PartA

section PartB

variable {P : Params}


/-- `e^{-imθ}` times `cos(jθ)`. -/
lemma cos_mul_eN (j m : ℤ) (θ : ℝ) :
    ((Real.cos (j * θ) : ℝ) : ℂ) * eN m θ =
      (1 / 2 : ℂ) * eN (m - j) θ + (1 / 2 : ℂ) * eN (m + j) θ := by
  have e1 : eN (m - j) θ = eN m θ * Complex.exp (j * θ * Complex.I) := by
    unfold eN; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have e2 : eN (m + j) θ = eN m θ * Complex.exp (-(j * θ * Complex.I)) := by
    unfold eN; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hc : ((Real.cos (j * θ) : ℝ) : ℂ) =
      (Complex.exp (j * θ * Complex.I) + Complex.exp (-(j * θ * Complex.I))) / 2 := by
    rw [Complex.ofReal_cos, Complex.cos]; push_cast; ring_nf
  rw [e1, e2, hc]; push_cast; ring

lemma sin_mul_eN (j m : ℤ) (θ : ℝ) :
    ((Real.sin (j * θ) : ℝ) : ℂ) * eN m θ =
      (-Complex.I / 2) * eN (m - j) θ +
        (Complex.I / 2) * eN (m + j) θ := by
  have e1 : eN (m - j) θ = eN m θ * Complex.exp (j * θ * Complex.I) := by
    unfold eN; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have e2 : eN (m + j) θ = eN m θ * Complex.exp (-(j * θ * Complex.I)) := by
    unfold eN; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hc : ((Real.sin (j * θ) : ℝ) : ℂ) =
      (-Complex.I / 2) * Complex.exp (j * θ * Complex.I) +
        (Complex.I / 2) * Complex.exp (-(j * θ * Complex.I)) := by
    rw [Complex.ofReal_sin, Complex.sin]; push_cast; rw [neg_mul]; ring
  rw [e1, e2, hc]; push_cast; ring

lemma fc_trig_aux (c1 c2 : ℂ) (f : ℝ → ℝ) (m : ℤ) (j : ℤ)
    (key : ∀ θ : ℝ, ((f θ : ℝ) : ℂ) * eN m θ = c1 * eN (m - j) θ + c2 * eN (m + j) θ) :
    fc f m = c1 * (if m - j = 0 then 1 else 0) + c2 * (if m + j = 0 then 1 else 0) := by
  have h1 := Nonlin.fc_const_one (m - j)
  have h2 := Nonlin.fc_const_one (m + j)
  unfold fc at h1 h2 ⊢
  simp only [Complex.ofReal_one, one_mul] at h1 h2
  simp_rw [key]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, ← h1, ← h2]
  · ring
  · exact (continuous_const.mul (eN_continuous _)).intervalIntegrable _ _
  · exact (continuous_const.mul (eN_continuous _)).intervalIntegrable _ _

lemma fc_cos (j m : ℤ) :
    fc (fun θ => Real.cos (j * θ)) m =
      (1 / 2 : ℂ) * (if m - j = 0 then 1 else 0) + (1 / 2 : ℂ) * (if m + j = 0 then 1 else 0) :=
  fc_trig_aux _ _ _ m j (cos_mul_eN j m)

lemma fc_sin (j m : ℤ) :
    fc (fun θ => Real.sin (j * θ)) m =
      (-Complex.I / 2) * (if m - j = 0 then 1 else 0) + (Complex.I / 2) * (if m + j = 0 then 1 else 0) :=
  fc_trig_aux _ _ _ m j (sin_mul_eN j m)

/-- The vector `e_k f` (only class `k` carries `f`). -/
def Tk (P : Params) (k : Idx P.d) (f : ℝ → ℝ) : Idx P.d → ℝ → ℝ := fun i θ => if i = k then f θ else 0

lemma Tk_self (k : Idx P.d) (f : ℝ → ℝ) : Tk P k f k = f := by funext θ; simp [Tk]

lemma Tk_ne {i k : Idx P.d} (h : i ≠ k) (f : ℝ → ℝ) : Tk P k f i = fun _ => 0 := by
  funext θ; simp [Tk, h]

lemma smoothPer_Tk {f : ℝ → ℝ} (hf : SPer f) (k : Idx P.d) : SmoothPer P (Tk P k f) := fun i => by
  by_cases h : i = k
  · subst h; rw [Tk_self]; exact hf
  · rw [Tk_ne h]; exact SPer.zero

lemma inner_funH_Tk (ν : Hd P) (k : Idx P.d) {φ : ℝ → ℝ} (hφ : SPer φ) (n0 : ℕ)
    (hz : ∀ n : ℕ, n ≠ n0 → fc φ ((n : ℤ) + 1) = 0) :
    inner ℝ ν (funH P 1 (Tk P k φ) (smoothPer_Tk hφ k)) =
      (((Real.sqrt (P.lam k) : ℝ) : ℂ) * (freq n0 : ℂ) * fc φ ((n0 : ℤ) + 1) *
        conj (WithLp.ofLp ν k n0)).re := by
  rw [PiLp.inner_apply, Finset.sum_eq_single k]
  · rw [Nonlin.inner_real_L2]
    have h1 : (funH P 1 (Tk P k φ) (smoothPer_Tk hφ k) : Hd P) k =
        ((Real.sqrt (P.lam k) : ℝ) : ℂ) • funL2 1 (smoothPer_Tk hφ k k) := rfl
    rw [h1, inner_smul_right, lp.inner_eq_tsum, tsum_eq_single n0]
    · simp only [Nonlin.funL2_apply, Tk_self]
      simp [RCLike.inner_apply]
      ring
    · intro n hn
      simp only [Nonlin.funL2_apply, Tk_self, hz n hn]
      simp
  · intro j _ hj
    have h1 : (funH P 1 (Tk P k φ) (smoothPer_Tk hφ k) : Hd P) j = 0 := by
      ext n
      simp only [funH_apply, Tk_ne hj]
      have := fc_zero ((n : ℤ) + 1)
      simp [this]
    rw [h1]; simp
  · simp

lemma SPer_cos (j : ℤ) : SPer (fun θ => Real.cos (j * θ)) :=
  ⟨fun n => by fun_prop, fun x => by
    have : (j : ℝ) * (x + 2 * π) = j * x + (j : ℤ) * (2 * π) := by ring
    rw [this, Real.cos_add_int_mul_two_pi]⟩

lemma SPer_sin (j : ℤ) : SPer (fun θ => Real.sin (j * θ)) :=
  ⟨fun n => by fun_prop, fun x => by
    have : (j : ℝ) * (x + 2 * π) = j * x + (j : ℤ) * (2 * π) := by ring
    rw [this, Real.sin_add_int_mul_two_pi]⟩

/-- The unnormalised Fourier coefficient with the convention `0` at mode `0`. -/
def zc (P : Params) (ν : Hd P) (k : Idx P.d) (j : ℕ) : ℂ := if j = 0 then 0 else MF.pA P ν k j

lemma pA_succ_eq (ν : Hd P) (k : Idx P.d) (n : ℕ) :
    ν.ofLp k n = ((Real.sqrt (P.lam k) : ℝ) : ℂ) * (freq n : ℂ)⁻¹ * (MF.pA P ν k (n + 1) / (2 * π)) := by
  rw [MF.pA_succ]
  simp only [Hd.coeff, coeff]
  have hl : (Real.sqrt (P.lam k)) ≠ 0 := (Real.sqrt_pos.mpr (P.lam_pos k)).ne'
  have hf : (freq n : ℝ) ≠ 0 := (freq_pos n).ne'
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
  simp only [neg_neg, Real.rpow_one, Complex.ofReal_inv]
  have hl' : ((Real.sqrt (P.lam k) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl
  have hf' : ((freq n : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hf
  push_cast
  field_simp

/-- `θ ↦ cos (jθ)`, `θ ↦ sin (jθ)` for natural `j`. -/
def cosf (j : ℕ) : ℝ → ℝ := fun θ => Real.cos ((j : ℝ) * θ)
def sinf (j : ℕ) : ℝ → ℝ := fun θ => Real.sin ((j : ℝ) * θ)

lemma SPer_cosf (j : ℕ) : SPer (cosf j) := by
  have h := SPer_cos (j : ℤ); simp only [Int.cast_natCast] at h; exact h
lemma SPer_sinf (j : ℕ) : SPer (sinf j) := by
  have h := SPer_sin (j : ℤ); simp only [Int.cast_natCast] at h; exact h

lemma fc_cosf (j : ℕ) (m : ℤ) :
    fc (cosf j) m = (1 / 2 : ℂ) * (if m - j = 0 then 1 else 0) +
      (1 / 2 : ℂ) * (if m + j = 0 then 1 else 0) := by
  have h := fc_cos (j : ℤ) m; simp only [Int.cast_natCast] at h; exact h
lemma fc_sinf (j : ℕ) (m : ℤ) :
    fc (sinf j) m = (-Complex.I / 2) * (if m - j = 0 then 1 else 0) +
      (Complex.I / 2) * (if m + j = 0 then 1 else 0) := by
  have h := fc_sin (j : ℤ) m; simp only [Int.cast_natCast] at h; exact h

lemma PV_cos (ν : Hd P) (k : Idx P.d) (j : ℕ) :
    inner ℝ ν (funH P 1 (Tk P k (cosf j)) (smoothPer_Tk (SPer_cosf j) k)) =
      (P.lam k / (4 * π)) * (zc P ν k j).re := by
  cases j with
  | zero =>
    rw [inner_funH_Tk ν k (SPer_cosf 0) 0 (fun n hn => by
      rw [fc_cosf]; have : (n : ℤ) + 1 ≠ 0 := by omega
      simp [this])]
    simp [zc, fc_cosf]
  | succ n0 =>
    rw [inner_funH_Tk ν k (SPer_cosf (n0 + 1)) n0 (fun n hn => by
      rw [fc_cosf]
      have h1 : (n : ℤ) + 1 - ((n0 + 1 : ℕ) : ℤ) ≠ 0 := by omega
      have h2 : (n : ℤ) + 1 + ((n0 + 1 : ℕ) : ℤ) ≠ 0 := by omega
      rw [if_neg h1, if_neg h2]; simp)]
    have h1 : ((n0 : ℤ) + 1 - ((n0 + 1 : ℕ) : ℤ)) = 0 := by push_cast; ring
    have h2 : ((n0 : ℤ) + 1 + ((n0 + 1 : ℕ) : ℤ)) ≠ 0 := by omega
    rw [fc_cosf, if_pos h1, if_neg h2, pA_succ_eq ν k n0]
    have hz : zc P ν k (n0 + 1) = MF.pA P ν k (n0 + 1) := by simp [zc]
    rw [hz]
    have hl : (Real.sqrt (P.lam k)) ≠ 0 := (Real.sqrt_pos.mpr (P.lam_pos k)).ne'
    have hs : Real.sqrt (P.lam k) ^ 2 = P.lam k := Real.sq_sqrt (P.lam_pos k).le
    have hf : (freq n0 : ℝ) ≠ 0 := (freq_pos n0).ne'
    have hπ : (π : ℝ) ≠ 0 := pi_ne_zero
    have e : ((Real.sqrt (P.lam k) : ℝ) : ℂ) * (freq n0 : ℂ) * (1 / 2 * 1 + 1 / 2 * 0) *
        conj (((Real.sqrt (P.lam k) : ℝ) : ℂ) * (freq n0 : ℂ)⁻¹ * (MF.pA P ν k (n0 + 1) / (2 * π))) =
        ((P.lam k / (4 * π) : ℝ) : ℂ) * conj (MF.pA P ν k (n0 + 1)) := by
      have hl' : ((Real.sqrt (P.lam k) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl
      have hf' : ((freq n0 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hf
      have hπ' : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hπ
      simp only [map_mul, map_div₀, map_inv₀, Complex.conj_ofReal, map_ofNat]
      have : ((P.lam k : ℝ) : ℂ) = ((Real.sqrt (P.lam k) : ℝ) : ℂ) ^ 2 := by
        rw [← Complex.ofReal_pow, hs]
      push_cast
      rw [this]
      field_simp
      ring
    rw [e, Complex.re_ofReal_mul, Complex.conj_re]

lemma PV_sin (ν : Hd P) (k : Idx P.d) (j : ℕ) :
    inner ℝ ν (funH P 1 (Tk P k (sinf j)) (smoothPer_Tk (SPer_sinf j) k)) =
      -((P.lam k / (4 * π)) * (zc P ν k j).im) := by
  cases j with
  | zero =>
    rw [inner_funH_Tk ν k (SPer_sinf 0) 0 (fun n hn => by
      rw [fc_sinf]; have : (n : ℤ) + 1 ≠ 0 := by omega
      simp [this])]
    simp [zc, fc_sinf]
  | succ n0 =>
    rw [inner_funH_Tk ν k (SPer_sinf (n0 + 1)) n0 (fun n hn => by
      rw [fc_sinf]
      have h1 : (n : ℤ) + 1 - ((n0 + 1 : ℕ) : ℤ) ≠ 0 := by omega
      have h2 : (n : ℤ) + 1 + ((n0 + 1 : ℕ) : ℤ) ≠ 0 := by omega
      rw [if_neg h1, if_neg h2]; simp)]
    have h1 : ((n0 : ℤ) + 1 - ((n0 + 1 : ℕ) : ℤ)) = 0 := by push_cast; ring
    have h2 : ((n0 : ℤ) + 1 + ((n0 + 1 : ℕ) : ℤ)) ≠ 0 := by omega
    rw [fc_sinf, if_pos h1, if_neg h2, pA_succ_eq ν k n0]
    have hz : zc P ν k (n0 + 1) = MF.pA P ν k (n0 + 1) := by simp [zc]
    rw [hz]
    have hl : (Real.sqrt (P.lam k)) ≠ 0 := (Real.sqrt_pos.mpr (P.lam_pos k)).ne'
    have hs : Real.sqrt (P.lam k) ^ 2 = P.lam k := Real.sq_sqrt (P.lam_pos k).le
    have hf : (freq n0 : ℝ) ≠ 0 := (freq_pos n0).ne'
    have hπ : (π : ℝ) ≠ 0 := pi_ne_zero
    have e : ((Real.sqrt (P.lam k) : ℝ) : ℂ) * (freq n0 : ℂ) * (-Complex.I / 2 * 1 + Complex.I / 2 * 0) *
        conj (((Real.sqrt (P.lam k) : ℝ) : ℂ) * (freq n0 : ℂ)⁻¹ * (MF.pA P ν k (n0 + 1) / (2 * π))) =
        ((P.lam k / (4 * π) : ℝ) : ℂ) * (-Complex.I * conj (MF.pA P ν k (n0 + 1))) := by
      have hl' : ((Real.sqrt (P.lam k) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl
      have hf' : ((freq n0 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hf
      have hπ' : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hπ
      simp only [map_mul, map_div₀, map_inv₀, Complex.conj_ofReal, map_ofNat]
      have : ((P.lam k : ℝ) : ℂ) = ((Real.sqrt (P.lam k) : ℝ) : ℂ) ^ 2 := by
        rw [← Complex.ofReal_pow, hs]
      push_cast
      rw [this]
      field_simp
      ring
    rw [e, Complex.re_ofReal_mul]
    simp

/-- The Fourier coefficient `pA` of a smooth periodic function, as real integrals. -/
lemma pA_funH_eq {qv : Idx P.d → ℝ → ℝ} (hq : SmoothPer P qv) (k : Idx P.d) (n : ℕ) :
    MF.pA P (funH P (-1) qv hq) k (n + 1) =
      (((∫ θ in (0 : ℝ)..(2 * π), qv k θ * Real.cos (((n + 1 : ℕ) : ℝ) * θ) : ℝ) : ℂ)) -
        Complex.I * (((∫ θ in (0 : ℝ)..(2 * π), qv k θ * Real.sin (((n + 1 : ℕ) : ℝ) * θ) : ℝ) : ℂ)) := by
  rw [MF.pA_succ, coeff_funH hq]
  unfold fc
  have hcont := (hq k).cont
  have e : ∀ θ : ℝ, ((qv k θ : ℝ) : ℂ) * eN ((n : ℤ) + 1) θ =
      ((qv k θ * Real.cos (((n + 1 : ℕ) : ℝ) * θ) : ℝ) : ℂ) -
        Complex.I * ((qv k θ * Real.sin (((n + 1 : ℕ) : ℝ) * θ) : ℝ) : ℂ) := by
    intro θ
    unfold eN
    have : (-(((n : ℤ) + 1 : ℤ) : ℂ) * Complex.I * (θ : ℂ)) =
        -((((n + 1 : ℕ) : ℝ) * θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin]
    push_cast; ring
  simp_rw [e]
  rw [intervalIntegral.integral_sub, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal]
  · have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
    push_cast
    field_simp
  · exact (Complex.continuous_ofReal.comp (hcont.mul (by fun_prop))).intervalIntegrable _ _
  · exact (continuous_const.mul (Complex.continuous_ofReal.comp (hcont.mul (by fun_prop)))).intervalIntegrable _ _

section qint

variable (δ x : ℝ)

lemma int_qcos (k : Idx P.d) (j : ℕ) :
    ∫ θ in (0 : ℝ)..(2 * π), qvec P δ x k θ * cosf j θ =
      (MF.pA P (funH P (-1) (qvec P δ x) (smoothPer_qvec δ x)) k j).re := by
  cases j with
  | zero =>
    simp only [cosf, Nat.cast_zero, zero_mul, Real.cos_zero, mul_one, MF.pA_zero, Complex.one_re]
    exact Nonlin.qvec_isProbDensity P δ x k
  | succ n =>
    rw [pA_funH_eq (smoothPer_qvec δ x) k n]
    simp [cosf]

lemma int_qsin (k : Idx P.d) (j : ℕ) :
    ∫ θ in (0 : ℝ)..(2 * π), qvec P δ x k θ * sinf j θ =
      -(MF.pA P (funH P (-1) (qvec P δ x) (smoothPer_qvec δ x)) k j).im := by
  cases j with
  | zero =>
    simp [sinf, MF.pA_zero]
  | succ n =>
    rw [pA_funH_eq (smoothPer_qvec δ x) k n]
    simp [sinf]

end qint

lemma hasDerivAt_cosf (j : ℕ) (θ : ℝ) : HasDerivAt (cosf j) (-((j : ℝ) * sinf j θ)) θ := by
  have h := (Real.hasDerivAt_cos ((j : ℝ) * θ)).comp θ ((hasDerivAt_id θ).const_mul (j : ℝ))
  have h' : HasDerivAt (cosf j) (-Real.sin ((j : ℝ) * θ) * ((j : ℝ) * 1)) θ := h
  refine h'.congr_deriv ?_
  simp only [sinf]; ring

lemma hasDerivAt_sinf (j : ℕ) (θ : ℝ) : HasDerivAt (sinf j) ((j : ℝ) * cosf j θ) θ := by
  have h := (Real.hasDerivAt_sin ((j : ℝ) * θ)).comp θ ((hasDerivAt_id θ).const_mul (j : ℝ))
 
  have h' : HasDerivAt (sinf j) (Real.cos ((j : ℝ) * θ) * ((j : ℝ) * 1)) θ := h
  refine h'.congr_deriv ?_
  simp only [cosf]; ring

lemma deriv_cosf (j : ℕ) : _root_.deriv (cosf j) = fun θ => -((j : ℝ) * sinf j θ) :=
  funext fun θ => (hasDerivAt_cosf j θ).deriv

lemma deriv_sinf (j : ℕ) : _root_.deriv (sinf j) = fun θ => (j : ℝ) * cosf j θ :=
  funext fun θ => (hasDerivAt_sinf j θ).deriv

lemma deriv2_cosf (j : ℕ) : _root_.deriv (_root_.deriv (cosf j)) = fun θ => -((j : ℝ) ^ 2 * cosf j θ) := by
  rw [deriv_cosf]
  funext θ
  have h : HasDerivAt (fun θ => -((j : ℝ) * sinf j θ)) (-((j : ℝ) * ((j : ℝ) * cosf j θ))) θ :=
    ((hasDerivAt_sinf j θ).const_mul (j : ℝ)).neg
  rw [h.deriv]; ring

lemma deriv2_sinf (j : ℕ) : _root_.deriv (_root_.deriv (sinf j)) = fun θ => -((j : ℝ) ^ 2 * sinf j θ) := by
  rw [deriv_sinf]
  funext θ
  have h : HasDerivAt (fun θ => (j : ℝ) * cosf j θ) ((j : ℝ) * (-((j : ℝ) * sinf j θ))) θ :=
    (hasDerivAt_cosf j θ).const_mul (j : ℝ)
  rw [h.deriv]; ring

/-! ### The functional `PV` -/

open Classical in
/-- `⟨ν, e_k f⟩` with `e_k f` at level `1` (`0` for non-smooth `f`). -/
def PV (ν : Hd P) (k : Idx P.d) (f : ℝ → ℝ) : ℝ :=
  if hf : SPer f then inner ℝ ν (funH P 1 (Tk P k f) (smoothPer_Tk hf k)) else 0

lemma PV_eq (ν : Hd P) (k : Idx P.d) {f : ℝ → ℝ} (hf : SPer f) :
    PV ν k f = inner ℝ ν (funH P 1 (Tk P k f) (smoothPer_Tk hf k)) := dif_pos hf

lemma PV_add (ν : Hd P) (k : Idx P.d) {f g : ℝ → ℝ} (hf : SPer f) (hg : SPer g) :
    PV ν k (fun θ => f θ + g θ) = PV ν k f + PV ν k g := by
  rw [PV_eq ν k (hf.add hg), PV_eq ν k hf, PV_eq ν k hg, ← inner_add_right]
  congr 1
  have : funH P 1 (Tk P k fun θ => f θ + g θ) (smoothPer_Tk (hf.add hg) k) =
      funH P 1 (fun i θ => Tk P k f i θ + Tk P k g i θ)
        (fun i => (smoothPer_Tk hf k i).add (smoothPer_Tk hg k i)) :=
    funH_congr 1 (by funext i θ; simp only [Tk]; split_ifs <;> simp) _ _
  rw [this, funH_add]

lemma PV_smul (ν : Hd P) (k : Idx P.d) {f : ℝ → ℝ} (hf : SPer f) (c : ℝ) :
    PV ν k (fun θ => c * f θ) = c * PV ν k f := by
  rw [PV_eq ν k (hf.const_mul c), PV_eq ν k hf]
  have : funH P 1 (Tk P k fun θ => c * f θ) (smoothPer_Tk (hf.const_mul c) k) =
      funH P 1 (fun i θ => c * Tk P k f i θ) (fun i => (smoothPer_Tk hf k i).const_mul c) :=
    funH_congr 1 (by funext i θ; simp only [Tk]; split_ifs <;> simp) _ _
  rw [this, funH_smul, ← re_inner_Hd, ← re_inner_Hd, inner_smul_right, Complex.re_ofReal_mul]

lemma PV_cosf (ν : Hd P) (k : Idx P.d) (j : ℕ) :
    PV ν k (cosf j) = (P.lam k / (4 * π)) * (zc P ν k j).re := by
  rw [PV_eq ν k (SPer_cosf j)]; exact PV_cos ν k j

lemma PV_sinf (ν : Hd P) (k : Idx P.d) (j : ℕ) :
    PV ν k (sinf j) = -((P.lam k / (4 * π)) * (zc P ν k j).im) := by
  rw [PV_eq ν k (SPer_sinf j)]; exact PV_sin ν k j

lemma funL2_Tk_self {g : ℝ → ℝ} (hg : SPer g) (i : Idx P.d) :
    funL2 1 (smoothPer_Tk (P := P) hg i i) = funL2 1 hg := by
  ext n
  simp only [Nonlin.funL2_apply, Tk_self]

lemma funL2_Tk_ne {g : ℝ → ℝ} (hg : SPer g) {i j : Idx P.d} (h : j ≠ i) :
    funL2 1 (smoothPer_Tk (P := P) hg i j) = 0 := by
  ext n
  simp only [Nonlin.funL2_apply, Tk_ne h, fc_zero]
  simp

/-- The all-class pairing is the sum of the class pairings. -/
lemma inner_funH_all (ν : Hd P) {g : ℝ → ℝ} (hg : SPer g) :
    inner ℝ ν (funH P 1 (fun _ θ => g θ) (fun _ => hg)) = ∑ i, PV ν i g := by
  have key : ∀ i : Idx P.d, PV ν i g =
      inner ℝ (ν.ofLp i) (((Real.sqrt (P.lam i) : ℝ) : ℂ) • funL2 1 hg) := by
    intro i
    rw [PV_eq ν i hg, PiLp.inner_apply, Finset.sum_eq_single i]
    · have : (funH P 1 (Tk P i g) (smoothPer_Tk hg i) : Hd P) i =
          ((Real.sqrt (P.lam i) : ℝ) : ℂ) • funL2 1 (smoothPer_Tk hg i i) := rfl
      rw [this, funL2_Tk_self]
    · intro j _ hj
      have : (funH P 1 (Tk P i g) (smoothPer_Tk hg i) : Hd P) j =
          ((Real.sqrt (P.lam j) : ℝ) : ℂ) • funL2 1 (smoothPer_Tk hg i j) := rfl
      rw [this, funL2_Tk_ne hg hj]; simp
    · simp
  simp_rw [key]
  rw [PiLp.inner_apply]
  rfl

/-! ### The adjoint generator on `e_k f` -/

section LadjSec

variable {δ r : ℝ}

lemma Jstar_q (hr : SelfCons P δ r) (θ : ℝ) :
    Jstar P (qvec P δ (2 * P.K * r)) θ = -P.K * r * Real.sin θ := by
  have hS : momS P (qvec P δ (2 * P.K * r)) = 0 := sum_lam_integral_sin_q P δ _
  rw [Jstar_eq P (v := qvec P δ (2 * P.K * r)) (fun k => (q_contDiff _ _ _ 0).continuous) θ,
    hr.momC_qvec, hS]; ring

/-- The integrals `X f`, `Y f` of the `J_c` term. -/
def Xi (δ r : ℝ) (k0 : Idx P.d) (f : ℝ → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..(2 * π), Real.cos t * (P.lam k0 * (qvec P δ (2 * P.K * r) k0 t * _root_.deriv f t))

def Yi (δ r : ℝ) (k0 : Idx P.d) (f : ℝ → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..(2 * π), Real.sin t * (P.lam k0 * (qvec P δ (2 * P.K * r) k0 t * _root_.deriv f t))

lemma Ladj_Tk (hr : SelfCons P δ r) (k0 : Idx P.d) {f : ℝ → ℝ} (hf : SPer f) :
    Ladj P δ (qvec P δ (2 * P.K * r)) (Tk P k0 f) = fun i θ =>
      Tk P k0 (fun θ => (1 / 2 : ℝ) * _root_.deriv (_root_.deriv f) θ +
        (δ * P.ω k0 - P.K * r * Real.sin θ) * _root_.deriv f θ) i θ +
      (P.K * Xi (P := P) δ r k0 f * Real.sin θ - P.K * Yi (P := P) δ r k0 f * Real.cos θ) := by
  funext i θ
  have hFc : Continuous fun t => P.lam k0 * (qvec P δ (2 * P.K * r) k0 t * _root_.deriv f t) :=
    continuous_const.mul ((q_contDiff _ _ _ 0).continuous.mul hf.deriv.cont)
  have hsum : (fun t => ∑ l, P.lam l * (qvec P δ (2 * P.K * r) l t * _root_.deriv (Tk P k0 f l) t)) =
      fun t => P.lam k0 * (qvec P δ (2 * P.K * r) k0 t * _root_.deriv f t) := by
    funext t
    rw [Finset.sum_eq_single k0]
    · rw [Tk_self]
    · intro l _ hl
      rw [Tk_ne hl]; simp
    · simp
  unfold Ladj
  rw [hsum, Jc_eq P.K hFc, Jstar_q hr]
  unfold Xi Yi
  by_cases hi : i = k0
  · subst hi
    simp only [Tk_self, Tk]
    simp
    ring
  · simp only [Tk_ne hi, Tk, hi]
    simp
    ring

/-! ### Product-to-sum -/

lemma E1 (n : ℕ) (θ : ℝ) : Real.sin θ * sinf (n + 1) θ = (1 / 2) * (cosf n θ - cosf (n + 2) θ) := by
  simp only [sinf, cosf]; push_cast
  have : ((n : ℝ) + 2) * θ = ((n : ℝ) + 1) * θ + θ := by ring
  have h2 : (n : ℝ) * θ = ((n : ℝ) + 1) * θ - θ := by ring
  rw [this, h2, Real.cos_add, Real.cos_sub]; ring

lemma E2 (n : ℕ) (θ : ℝ) : Real.cos θ * sinf (n + 1) θ = (1 / 2) * (sinf (n + 2) θ + sinf n θ) := by
  simp only [sinf, cosf]; push_cast
  have : ((n : ℝ) + 2) * θ = ((n : ℝ) + 1) * θ + θ := by ring
  have h2 : (n : ℝ) * θ = ((n : ℝ) + 1) * θ - θ := by ring
  rw [this, h2, Real.sin_add, Real.sin_sub]; ring

lemma E3 (n : ℕ) (θ : ℝ) : Real.sin θ * cosf (n + 1) θ = (1 / 2) * (sinf (n + 2) θ - sinf n θ) := by
  simp only [sinf, cosf]; push_cast
  have : ((n : ℝ) + 2) * θ = ((n : ℝ) + 1) * θ + θ := by ring
  have h2 : (n : ℝ) * θ = ((n : ℝ) + 1) * θ - θ := by ring
  rw [this, h2, Real.sin_add, Real.sin_sub]; ring

lemma E4 (n : ℕ) (θ : ℝ) : Real.cos θ * cosf (n + 1) θ = (1 / 2) * (cosf (n + 2) θ + cosf n θ) := by
  simp only [sinf, cosf]; push_cast
  have : ((n : ℝ) + 2) * θ = ((n : ℝ) + 1) * θ + θ := by ring
  have h2 : (n : ℝ) * θ = ((n : ℝ) + 1) * θ - θ := by ring
  rw [this, h2, Real.cos_add, Real.cos_sub]; ring

lemma cont_cosf (j : ℕ) : Continuous (cosf j) := (SPer_cosf j).cont
lemma cont_sinf (j : ℕ) : Continuous (sinf j) := (SPer_sinf j).cont

/-- `∫ q (a f + b g) = a ∫ q f + b ∫ q g`. -/
lemma int_q_lin2 (δ x : ℝ) (k : Idx P.d) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (a b : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * π), qvec P δ x k θ * (a * f θ + b * g θ) =
      a * (∫ θ in (0 : ℝ)..(2 * π), qvec P δ x k θ * f θ) +
        b * (∫ θ in (0 : ℝ)..(2 * π), qvec P δ x k θ * g θ) := by
  have hq : Continuous (qvec P δ x k) := (q_contDiff _ _ _ 0).continuous
  have e : ∀ θ, qvec P δ x k θ * (a * f θ + b * g θ) =
      a * (qvec P δ x k θ * f θ) + b * (qvec P δ x k θ * g θ) := fun θ => by ring
  have i1 : IntervalIntegrable (fun θ => a * (qvec P δ x k θ * f θ)) volume 0 (2 * π) :=
    (by fun_prop : Continuous fun θ => a * (qvec P δ x k θ * f θ)).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun θ => b * (qvec P δ x k θ * g θ)) volume 0 (2 * π) :=
    (by fun_prop : Continuous fun θ => b * (qvec P δ x k θ * g θ)).intervalIntegrable _ _
  simp_rw [e]
  rw [intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]

lemma int_q_lin4 (δ x : ℝ) (k : Idx P.d) {f g h l : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hh : Continuous h) (hl : Continuous l) (a b c d : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * π), qvec P δ x k θ * (a * f θ + b * g θ + c * h θ + d * l θ) =
      a * (∫ θ in (0 : ℝ)..(2 * π), qvec P δ x k θ * f θ) +
        b * (∫ θ in (0 : ℝ)..(2 * π), qvec P δ x k θ * g θ) +
        c * (∫ θ in (0 : ℝ)..(2 * π), qvec P δ x k θ * h θ) +
        d * (∫ θ in (0 : ℝ)..(2 * π), qvec P δ x k θ * l θ) := by
  have hq : Continuous (qvec P δ x k) := (q_contDiff _ _ _ 0).continuous
  have e : ∀ θ, qvec P δ x k θ * (a * f θ + b * g θ + c * h θ + d * l θ) =
      (a * (qvec P δ x k θ * f θ) + b * (qvec P δ x k θ * g θ)) + c * (qvec P δ x k θ * h θ) +
        d * (qvec P δ x k θ * l θ) := fun θ => by ring
  have i1 : IntervalIntegrable (fun θ => a * (qvec P δ x k θ * f θ)) volume 0 (2 * π) :=
    (by fun_prop : Continuous fun θ => a * (qvec P δ x k θ * f θ)).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun θ => b * (qvec P δ x k θ * g θ)) volume 0 (2 * π) :=
    (by fun_prop : Continuous fun θ => b * (qvec P δ x k θ * g θ)).intervalIntegrable _ _
  have i3 : IntervalIntegrable (fun θ => c * (qvec P δ x k θ * h θ)) volume 0 (2 * π) :=
    (by fun_prop : Continuous fun θ => c * (qvec P δ x k θ * h θ)).intervalIntegrable _ _
  have i4 : IntervalIntegrable (fun θ => d * (qvec P δ x k θ * l θ)) volume 0 (2 * π) :=
    (by fun_prop : Continuous fun θ => d * (qvec P δ x k θ * l θ)).intervalIntegrable _ _
  simp_rw [e]
  rw [intervalIntegral.integral_add (i1.add i2 |>.add i3) i4, intervalIntegral.integral_add (i1.add i2) i3,
    intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]

section XY

variable (δ r : ℝ) (k0 : Idx P.d) (n : ℕ)

/-- `Aq j`: the Fourier coefficients of the stationary profile. -/
abbrev Aq (j : ℕ) : ℂ :=
  MF.pA P (funH P (-1) (qvec P δ (2 * P.K * r)) (smoothPer_qvec δ _)) k0 j

lemma Xi_cos : Xi (P := P) δ r k0 (cosf (n + 1)) =
    (((n : ℝ) + 1) * P.lam k0 / 2) * ((Aq δ r k0 (n + 2)).im + (Aq δ r k0 n).im) := by
  have hint : ∀ t, Real.cos t * (P.lam k0 * (qvec P δ (2 * P.K * r) k0 t * _root_.deriv (cosf (n + 1)) t)) =
      qvec P δ (2 * P.K * r) k0 t * ((-(((n : ℝ) + 1) * P.lam k0 / 2)) * sinf (n + 2) t +
        (-(((n : ℝ) + 1) * P.lam k0 / 2)) * sinf n t) := by
    intro t
    rw [deriv_cosf]
    have := E2 n t
    push_cast at this ⊢
    linear_combination (-(((n : ℝ) + 1) * P.lam k0 * qvec P δ (2 * P.K * r) k0 t)) * this
  unfold Xi
  simp_rw [hint]
  rw [int_q_lin2 δ (2 * P.K * r) k0 (cont_sinf _) (cont_sinf _)]
  have h1 := int_qsin (P := P) δ (2 * P.K * r) k0 (n + 2)
  have h2 := int_qsin (P := P) δ (2 * P.K * r) k0 n
  rw [h1, h2]
  simp only [Aq]; ring

lemma Yi_cos : Yi (P := P) δ r k0 (cosf (n + 1)) =
    (-(((n : ℝ) + 1) * P.lam k0 / 2)) * ((Aq δ r k0 n).re - (Aq δ r k0 (n + 2)).re) := by
  have hint : ∀ t, Real.sin t * (P.lam k0 * (qvec P δ (2 * P.K * r) k0 t * _root_.deriv (cosf (n + 1)) t)) =
      qvec P δ (2 * P.K * r) k0 t * ((-(((n : ℝ) + 1) * P.lam k0 / 2)) * cosf n t +
        (((n : ℝ) + 1) * P.lam k0 / 2) * cosf (n + 2) t) := by
    intro t
    rw [deriv_cosf]
    have := E1 n t
    push_cast at this ⊢
    linear_combination (-(((n : ℝ) + 1) * P.lam k0 * qvec P δ (2 * P.K * r) k0 t)) * this
  unfold Yi
  simp_rw [hint]
  rw [int_q_lin2 δ (2 * P.K * r) k0 (cont_cosf _) (cont_cosf _)]
  have h1 := int_qcos (P := P) δ (2 * P.K * r) k0 (n + 2)
  have h2 := int_qcos (P := P) δ (2 * P.K * r) k0 n
  rw [h1, h2]
  simp only [Aq]; ring

lemma Xi_sin : Xi (P := P) δ r k0 (sinf (n + 1)) =
    (((n : ℝ) + 1) * P.lam k0 / 2) * ((Aq δ r k0 (n + 2)).re + (Aq δ r k0 n).re) := by
  have hint : ∀ t, Real.cos t * (P.lam k0 * (qvec P δ (2 * P.K * r) k0 t * _root_.deriv (sinf (n + 1)) t)) =
      qvec P δ (2 * P.K * r) k0 t * ((((n : ℝ) + 1) * P.lam k0 / 2) * cosf (n + 2) t +
        (((n : ℝ) + 1) * P.lam k0 / 2) * cosf n t) := by
    intro t
    rw [deriv_sinf]
    have := E4 n t
    push_cast at this ⊢
    linear_combination (((n : ℝ) + 1) * P.lam k0 * qvec P δ (2 * P.K * r) k0 t) * this
  unfold Xi
  simp_rw [hint]
  rw [int_q_lin2 δ (2 * P.K * r) k0 (cont_cosf _) (cont_cosf _)]
  have h1 := int_qcos (P := P) δ (2 * P.K * r) k0 (n + 2)
  have h2 := int_qcos (P := P) δ (2 * P.K * r) k0 n
  rw [h1, h2]
  simp only [Aq]; ring

lemma Yi_sin : Yi (P := P) δ r k0 (sinf (n + 1)) =
    (((n : ℝ) + 1) * P.lam k0 / 2) * (-(Aq δ r k0 (n + 2)).im + (Aq δ r k0 n).im) := by
  have hint : ∀ t, Real.sin t * (P.lam k0 * (qvec P δ (2 * P.K * r) k0 t * _root_.deriv (sinf (n + 1)) t)) =
      qvec P δ (2 * P.K * r) k0 t * ((((n : ℝ) + 1) * P.lam k0 / 2) * sinf (n + 2) t +
        (-(((n : ℝ) + 1) * P.lam k0 / 2)) * sinf n t) := by
    intro t
    rw [deriv_sinf]
    have := E3 n t
    push_cast at this ⊢
    linear_combination (((n : ℝ) + 1) * P.lam k0 * qvec P δ (2 * P.K * r) k0 t) * this
  unfold Yi
  simp_rw [hint]
  rw [int_q_lin2 δ (2 * P.K * r) k0 (cont_sinf _) (cont_sinf _)]
  have h1 := int_qsin (P := P) δ (2 * P.K * r) k0 (n + 2)
  have h2 := int_qsin (P := P) δ (2 * P.K * r) k0 n
  rw [h1, h2]
  simp only [Aq]; ring


/-- Stationarity of `q` on the cosine test function, at the level of Fourier coefficients. -/
lemma stat_cos (hr : SelfCons P δ r) :
    -(((n : ℝ) + 1) ^ 2 / 2) * (Aq δ r k0 (n + 1)).re + ((n : ℝ) + 1) * (δ * P.ω k0) * (Aq δ r k0 (n + 1)).im +
      (((n : ℝ) + 1) * P.K * r / 2) * ((Aq δ r k0 n).re - (Aq δ r k0 (n + 2)).re) = 0 := by
  have hq : ∀ k, Smooth2 (qvec P δ (2 * P.K * r) k) := fun _ => ⟨q_contDiff _ _ _ 2, q_periodic _ _ _⟩
  have hf : Smooth2 (cosf (n + 1)) := ⟨(SPer_cosf _).cd 2, (SPer_cosf _).per⟩
  have h0 := Weak.qK_stationary hq (Weak.stationary_qvec δ r hr.momC_qvec) hf k0
  have hint : ∀ θ, (1 / 2 : ℝ) * _root_.deriv (_root_.deriv (cosf (n + 1))) θ +
      (δ * P.ω k0 + Jstar P (qvec P δ (2 * P.K * r)) θ) * _root_.deriv (cosf (n + 1)) θ =
      (-(((n : ℝ) + 1) ^ 2 / 2)) * cosf (n + 1) θ + (-(((n : ℝ) + 1) * (δ * P.ω k0))) * sinf (n + 1) θ +
        (((n : ℝ) + 1) * P.K * r / 2) * cosf n θ + (-(((n : ℝ) + 1) * P.K * r / 2)) * cosf (n + 2) θ := by
    intro θ
    rw [deriv2_cosf, deriv_cosf, Jstar_q hr]
    have := E1 n θ
    push_cast at this ⊢
    linear_combination (((n : ℝ) + 1) * P.K * r) * this
  unfold Weak.qK at h0
  simp_rw [hint] at h0
  rw [int_q_lin4 δ (2 * P.K * r) k0 (cont_cosf _) (cont_sinf _) (cont_cosf _) (cont_cosf _),
    int_qcos δ (2 * P.K * r) k0 (n + 1), int_qsin δ (2 * P.K * r) k0 (n + 1),
    int_qcos δ (2 * P.K * r) k0 n, int_qcos δ (2 * P.K * r) k0 (n + 2)] at h0
  simp only [Aq] at h0 ⊢
  linear_combination h0


lemma stat_sin (hr : SelfCons P δ r) :
    (((n : ℝ) + 1) ^ 2 / 2) * (Aq δ r k0 (n + 1)).im + ((n : ℝ) + 1) * (δ * P.ω k0) * (Aq δ r k0 (n + 1)).re +
      (((n : ℝ) + 1) * P.K * r / 2) * ((Aq δ r k0 (n + 2)).im - (Aq δ r k0 n).im) = 0 := by
  have hq : ∀ k, Smooth2 (qvec P δ (2 * P.K * r) k) := fun _ => ⟨q_contDiff _ _ _ 2, q_periodic _ _ _⟩
  have hf : Smooth2 (sinf (n + 1)) := ⟨(SPer_sinf _).cd 2, (SPer_sinf _).per⟩
  have h0 := Weak.qK_stationary hq (Weak.stationary_qvec δ r hr.momC_qvec) hf k0
  have hint : ∀ θ, (1 / 2 : ℝ) * _root_.deriv (_root_.deriv (sinf (n + 1))) θ +
      (δ * P.ω k0 + Jstar P (qvec P δ (2 * P.K * r)) θ) * _root_.deriv (sinf (n + 1)) θ =
      (-(((n : ℝ) + 1) ^ 2 / 2)) * sinf (n + 1) θ + (((n : ℝ) + 1) * (δ * P.ω k0)) * cosf (n + 1) θ +
        (-(((n : ℝ) + 1) * P.K * r / 2)) * sinf (n + 2) θ + (((n : ℝ) + 1) * P.K * r / 2) * sinf n θ := by
    intro θ
    rw [deriv2_sinf, deriv_sinf, Jstar_q hr]
    have := E3 n θ
    push_cast at this ⊢
    linear_combination (-(((n : ℝ) + 1) * P.K * r)) * this
  unfold Weak.qK at h0
  simp_rw [hint] at h0
  rw [int_q_lin4 δ (2 * P.K * r) k0 (cont_sinf _) (cont_cosf _) (cont_sinf _) (cont_sinf _),
    int_qsin δ (2 * P.K * r) k0 (n + 1), int_qcos δ (2 * P.K * r) k0 (n + 1),
    int_qsin δ (2 * P.K * r) k0 n, int_qsin δ (2 * P.K * r) k0 (n + 2)] at h0
  simp only [Aq] at h0 ⊢
  linear_combination h0

end XY

end LadjSec

/-! ### The moments `Ms`, `Mc` of `ν` -/

/-- `Ms ν = -∑ λ_i Im z^i_1` and `Mc ν = ∑ λ_i Re z^i_1`. -/
def Ms (P : Params) (ν : Hd P) : ℝ := -∑ i, P.lam i * (zc P ν i 1).im
def Mc (P : Params) (ν : Hd P) : ℝ := ∑ i, P.lam i * (zc P ν i 1).re

lemma zc_one (ν : Hd P) (i : Idx P.d) : zc P ν i 1 = MF.pA P ν i 1 := by simp [zc]

lemma re_mode0 (ν : Hd P) (i : Idx P.d) :
    (ν.ofLp i 0).re = Real.sqrt (P.lam i) * (MF.pA P ν i 1).re / (2 * π) := by
  have := pA_succ_eq ν i 0
  simp only [freq, Nat.cast_zero, zero_add, Complex.ofReal_one, inv_one, mul_one] at this
  rw [this]
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
  rw [show ((Real.sqrt (P.lam i) : ℝ) : ℂ) * (MF.pA P ν i 1 / (2 * π)) =
    (((Real.sqrt (P.lam i) / (2 * π) : ℝ)) : ℂ) * MF.pA P ν i 1 by push_cast; ring, Complex.re_ofReal_mul]
  ring

lemma im_mode0 (ν : Hd P) (i : Idx P.d) :
    (ν.ofLp i 0).im = Real.sqrt (P.lam i) * (MF.pA P ν i 1).im / (2 * π) := by
  have := pA_succ_eq ν i 0
  simp only [freq, Nat.cast_zero, zero_add, Complex.ofReal_one, inv_one, mul_one] at this
  rw [this]
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
  rw [show ((Real.sqrt (P.lam i) : ℝ) : ℂ) * (MF.pA P ν i 1 / (2 * π)) =
    (((Real.sqrt (P.lam i) / (2 * π) : ℝ)) : ℂ) * MF.pA P ν i 1 by push_cast; ring, Complex.im_ofReal_mul]
  ring

lemma momCH_Mc (ν : Hd P) : Nonlin.momCH P P.lam ν = Mc P ν := by
  unfold Nonlin.momCH Mc
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hl : Real.sqrt (P.lam i) ≠ 0 := (Real.sqrt_pos.mpr (P.lam_pos i)).ne'
  have hs : Real.sqrt (P.lam i) ^ 2 = P.lam i := Real.sq_sqrt (P.lam_pos i).le
  rw [re_mode0, zc_one]
  field_simp

lemma momSH_Ms (ν : Hd P) : Nonlin.momSH P P.lam ν = Ms P ν := by
  unfold Nonlin.momSH Ms
  rw [← Finset.sum_neg_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hl : Real.sqrt (P.lam i) ≠ 0 := (Real.sqrt_pos.mpr (P.lam_pos i)).ne'
  have hs : Real.sqrt (P.lam i) ^ 2 = P.lam i := Real.sq_sqrt (P.lam_pos i).le
  rw [im_mode0, zc_one]
  field_simp

section Phi

variable {δ r : ℝ}

lemma deriv_Tk (k0 : Idx P.d) (f : ℝ → ℝ) (k : Idx P.d) :
    _root_.deriv (Tk P k0 f k) = Tk P k0 (_root_.deriv f) k := by
  by_cases h : k = k0
  · subst h; rw [Tk_self, Tk_self]
  · rw [Tk_ne h, Tk_ne h]; funext θ; simp

lemma inner_L_gen (hr : SelfCons P δ r) (k0 : Idx P.d) (ν : Hd P) {f f1 : ℝ → ℝ} (hf : SPer f)
    (hf1 : SPer f1)
    (h1 : ∀ θ, (1 / 2 : ℝ) * _root_.deriv (_root_.deriv f) θ +
      (δ * P.ω k0 - P.K * r * Real.sin θ) * _root_.deriv f θ = f1 θ) :
    inner ℝ ν (funH P 1 (Ladj P δ (qvec P δ (2 * P.K * r)) (Tk P k0 f))
      (SmoothPer.ladj (smoothPer_qvec δ _) (smoothPer_Tk hf k0) δ)) =
    PV ν k0 f1 + ∑ i, PV ν i (fun θ => (P.K * Xi (P := P) δ r k0 f) * sinf 1 θ +
      (-(P.K * Yi (P := P) δ r k0 f)) * cosf 1 θ) := by
  have hg : SPer (fun θ => (P.K * Xi (P := P) δ r k0 f) * sinf 1 θ +
      (-(P.K * Yi (P := P) δ r k0 f)) * cosf 1 θ) :=
    ((SPer_sinf 1).const_mul _).add ((SPer_cosf 1).const_mul _)
  have e := Ladj_Tk hr k0 hf
  have hfun : Ladj P δ (qvec P δ (2 * P.K * r)) (Tk P k0 f) =
      fun i θ => Tk P k0 f1 i θ + ((P.K * Xi (P := P) δ r k0 f) * sinf 1 θ +
        (-(P.K * Yi (P := P) δ r k0 f)) * cosf 1 θ) := by
    rw [e]
    funext i θ
    have : Tk P k0 (fun θ => (1 / 2 : ℝ) * _root_.deriv (_root_.deriv f) θ +
        (δ * P.ω k0 - P.K * r * Real.sin θ) * _root_.deriv f θ) = Tk P k0 f1 := by
      congr 1; funext θ; exact h1 θ
    rw [this]
    simp only [sinf, cosf, Nat.cast_one, one_mul]
    ring
  rw [funH_congr 1 hfun _ (fun i => (smoothPer_Tk hf1 k0 i).add hg), funH_add (smoothPer_Tk hf1 k0)
    (fun _ => hg), inner_add_right, ← PV_eq ν k0 hf1, inner_funH_all ν hg]

lemma inner_R_gen (k0 : Idx P.d) (ν : Hd P) {f : ℝ → ℝ} (hf : SPer f) :
    inner ℝ (T3.Rdet (P := P) δ (2 * P.K * r) 0 ν)
      (funH P 1 (fun k => _root_.deriv (Tk P k0 f k)) (fun k => (smoothPer_Tk hf k0 k).deriv)) =
    PV ν k0 (fun θ => _root_.deriv f θ * (Nonlin.JA P P.lam ν * Real.cos θ +
      Nonlin.JB P P.lam ν * Real.sin θ)) := by
  rw [Rdet_eq]
  have hm : ∀ k, ∫ θ in (0 : ℝ)..(2 * π), _root_.deriv (Tk P k0 f k) θ = 0 :=
    fun k => (smoothPer_Tk hf k0 k).integral_deriv
  rw [Nonlin.inner_mulTrigH_funH P _ _ ν (fun k => (smoothPer_Tk hf k0 k).deriv) hm]
  rw [PV_eq ν k0 (Nonlin.sper_mul_trig hf.deriv _ _)]
  congr 1
  refine funH_congr 1 ?_ _ _
  funext i θ
  rw [deriv_Tk]
  by_cases h : i = k0
  · subst h; simp [Tk]
  · simp [Tk, h]

lemma sum_PV_trig1 (ν : Hd P) (a b : ℝ) :
    ∑ i, PV ν i (fun θ => a * sinf 1 θ + b * cosf 1 θ) = (a * Ms P ν + b * Mc P ν) / (4 * π) := by
  have : ∀ i, PV ν i (fun θ => a * sinf 1 θ + b * cosf 1 θ) =
      a * (-((P.lam i / (4 * π)) * (zc P ν i 1).im)) + b * ((P.lam i / (4 * π)) * (zc P ν i 1).re) := by
    intro i
    rw [PV_add ν i ((SPer_sinf 1).const_mul a) ((SPer_cosf 1).const_mul b),
      PV_smul ν i (SPer_sinf 1) a, PV_smul ν i (SPer_cosf 1) b, PV_sinf, PV_cosf]
  simp_rw [this]
  have h2 : a * Ms P ν + b * Mc P ν =
      ∑ i, (a * (-(P.lam i * (zc P ν i 1).im)) + b * (P.lam i * (zc P ν i 1).re)) := by
    unfold Ms Mc
    simp only [Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_neg_distrib, mul_neg]
  rw [h2, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

lemma PV_lin4 (ν : Hd P) (k : Idx P.d) {f g h l : ℝ → ℝ} (hf : SPer f) (hg : SPer g) (hh : SPer h)
    (hl : SPer l) (a b c d : ℝ) :
    PV ν k (fun θ => a * f θ + b * g θ + c * h θ + d * l θ) =
      a * PV ν k f + b * PV ν k g + c * PV ν k h + d * PV ν k l := by
  rw [PV_add ν k (((hf.const_mul a).add (hg.const_mul b)).add (hh.const_mul c)) (hl.const_mul d),
    PV_add ν k ((hf.const_mul a).add (hg.const_mul b)) (hh.const_mul c),
    PV_add ν k (hf.const_mul a) (hg.const_mul b), PV_smul ν k hf, PV_smul ν k hg, PV_smul ν k hh,
    PV_smul ν k hl]

/-- The weak-form functional for the cosine test function. -/
def PhiC (δ r : ℝ) (k0 : Idx P.d) (n : ℕ) (ν : Hd P) : ℝ :=
    inner ℝ ν (funH P 1 (Ladj P δ (qvec P δ (2 * P.K * r)) (Tk P k0 (cosf (n + 1))))
      (SmoothPer.ladj (smoothPer_qvec δ _) (smoothPer_Tk (SPer_cosf (n + 1)) k0) δ)) +
    inner ℝ (T3.Rdet (P := P) δ (2 * P.K * r) 0 ν)
      (funH P 1 (fun k => _root_.deriv (Tk P k0 (cosf (n + 1)) k))
        (fun k => (smoothPer_Tk (SPer_cosf (n + 1)) k0 k).deriv))

/-- The weak-form functional for the cosine test function, in coordinates. -/
lemma Phi_cos (hr : SelfCons P δ r) (k0 : Idx P.d) (n : ℕ) (ν : Hd P) :
    PhiC δ r k0 n ν =
    (P.lam k0 / (4 * π)) * (
      -(((n : ℝ) + 1) ^ 2 / 2) * (zc P ν k0 (n + 1)).re + ((n : ℝ) + 1) * (δ * P.ω k0) * (zc P ν k0 (n + 1)).im +
        (((n : ℝ) + 1) * P.K * r / 2) * ((zc P ν k0 n).re - (zc P ν k0 (n + 2)).re) +
      (P.K * ((n : ℝ) + 1) / 2) * (((Aq δ r k0 (n + 2)).im + (Aq δ r k0 n).im) * Ms P ν +
        ((Aq δ r k0 n).re - (Aq δ r k0 (n + 2)).re) * Mc P ν) +
      (((n : ℝ) + 1) * (P.K * Ms P ν) / 2) * ((zc P ν k0 (n + 2)).im + (zc P ν k0 n).im) -
      (((n : ℝ) + 1) * (-P.K * Mc P ν) / 2) * ((zc P ν k0 n).re - (zc P ν k0 (n + 2)).re)) := by
  unfold PhiC
  have hf := SPer_cosf (n + 1)
  have hf1 : SPer (fun θ => (-(((n : ℝ) + 1) ^ 2 / 2)) * cosf (n + 1) θ +
      (-(((n : ℝ) + 1) * (δ * P.ω k0))) * sinf (n + 1) θ +
        (((n : ℝ) + 1) * P.K * r / 2) * cosf n θ + (-(((n : ℝ) + 1) * P.K * r / 2)) * cosf (n + 2) θ) :=
    ((((SPer_cosf _).const_mul _).add ((SPer_sinf _).const_mul _)).add ((SPer_cosf _).const_mul _)).add
      ((SPer_cosf _).const_mul _)
  rw [inner_L_gen hr k0 ν hf hf1 (f1 := fun θ => (-(((n : ℝ) + 1) ^ 2 / 2)) * cosf (n + 1) θ +
      (-(((n : ℝ) + 1) * (δ * P.ω k0))) * sinf (n + 1) θ +
        (((n : ℝ) + 1) * P.K * r / 2) * cosf n θ + (-(((n : ℝ) + 1) * P.K * r / 2)) * cosf (n + 2) θ) (by
      intro θ
      rw [deriv2_cosf, deriv_cosf]
      have := E1 n θ
      push_cast at this ⊢
      linear_combination (((n : ℝ) + 1) * P.K * r) * this)]
  rw [inner_R_gen k0 ν hf]
  rw [PV_lin4 ν k0 (SPer_cosf _) (SPer_sinf _) (SPer_cosf _) (SPer_cosf _),
    sum_PV_trig1 ν, Xi_cos δ r k0 n, Yi_cos δ r k0 n]
  have eR : (fun θ => _root_.deriv (cosf (n + 1)) θ * (Nonlin.JA P P.lam ν * Real.cos θ +
      Nonlin.JB P P.lam ν * Real.sin θ)) = fun θ =>
      (-(((n : ℝ) + 1) * Nonlin.JA P P.lam ν / 2)) * sinf (n + 2) θ +
        (-(((n : ℝ) + 1) * Nonlin.JA P P.lam ν / 2)) * sinf n θ +
        (-(((n : ℝ) + 1) * Nonlin.JB P P.lam ν / 2)) * cosf n θ +
        (((n : ℝ) + 1) * Nonlin.JB P P.lam ν / 2) * cosf (n + 2) θ := by
    funext θ
    rw [deriv_cosf]
    have h1 := E1 n θ
    have h2 := E2 n θ
    push_cast at h1 h2 ⊢
    linear_combination (-(((n : ℝ) + 1) * Nonlin.JB P P.lam ν)) * h1 +
      (-(((n : ℝ) + 1) * Nonlin.JA P P.lam ν)) * h2
  rw [eR, PV_lin4 ν k0 (SPer_sinf _) (SPer_sinf _) (SPer_cosf _) (SPer_cosf _)]
  simp only [PV_cosf, PV_sinf, Nonlin.JA, Nonlin.JB, momSH_Ms, momCH_Mc]
  have h4 : (4 * π) ≠ 0 := by positivity
  field_simp
  ring

/-- The weak-form functional for the sine test function. -/
def PhiS (δ r : ℝ) (k0 : Idx P.d) (n : ℕ) (ν : Hd P) : ℝ :=
    inner ℝ ν (funH P 1 (Ladj P δ (qvec P δ (2 * P.K * r)) (Tk P k0 (sinf (n + 1))))
      (SmoothPer.ladj (smoothPer_qvec δ _) (smoothPer_Tk (SPer_sinf (n + 1)) k0) δ)) +
    inner ℝ (T3.Rdet (P := P) δ (2 * P.K * r) 0 ν)
      (funH P 1 (fun k => _root_.deriv (Tk P k0 (sinf (n + 1)) k))
        (fun k => (smoothPer_Tk (SPer_sinf (n + 1)) k0 k).deriv))

/-- The weak-form functional for the sine test function, in coordinates. -/
lemma Phi_sin (hr : SelfCons P δ r) (k0 : Idx P.d) (n : ℕ) (ν : Hd P) :
    PhiS δ r k0 n ν =
    (P.lam k0 / (4 * π)) * (
      (((n : ℝ) + 1) ^ 2 / 2) * (zc P ν k0 (n + 1)).im + ((n : ℝ) + 1) * (δ * P.ω k0) * (zc P ν k0 (n + 1)).re +
        (((n : ℝ) + 1) * P.K * r / 2) * ((zc P ν k0 (n + 2)).im - (zc P ν k0 n).im) +
      (P.K * ((n : ℝ) + 1) / 2) * (((Aq δ r k0 (n + 2)).re + (Aq δ r k0 n).re) * Ms P ν -
        (-(Aq δ r k0 (n + 2)).im + (Aq δ r k0 n).im) * Mc P ν) +
      (((n : ℝ) + 1) * (P.K * Ms P ν) / 2) * ((zc P ν k0 (n + 2)).re + (zc P ν k0 n).re) +
      (((n : ℝ) + 1) * (-P.K * Mc P ν) / 2) * (-(zc P ν k0 (n + 2)).im + (zc P ν k0 n).im)) := by
  unfold PhiS
  have hf := SPer_sinf (n + 1)
  have hf1 : SPer (fun θ => (-(((n : ℝ) + 1) ^ 2 / 2)) * sinf (n + 1) θ +
      (((n : ℝ) + 1) * (δ * P.ω k0)) * cosf (n + 1) θ +
        (-(((n : ℝ) + 1) * P.K * r / 2)) * sinf (n + 2) θ + (((n : ℝ) + 1) * P.K * r / 2) * sinf n θ) :=
    ((((SPer_sinf _).const_mul _).add ((SPer_cosf _).const_mul _)).add ((SPer_sinf _).const_mul _)).add
      ((SPer_sinf _).const_mul _)
  rw [inner_L_gen hr k0 ν hf hf1 (f1 := fun θ => (-(((n : ℝ) + 1) ^ 2 / 2)) * sinf (n + 1) θ +
      (((n : ℝ) + 1) * (δ * P.ω k0)) * cosf (n + 1) θ +
        (-(((n : ℝ) + 1) * P.K * r / 2)) * sinf (n + 2) θ + (((n : ℝ) + 1) * P.K * r / 2) * sinf n θ) (by
      intro θ
      rw [deriv2_sinf, deriv_sinf]
      have := E3 n θ
      push_cast at this ⊢
      linear_combination (-(((n : ℝ) + 1) * P.K * r)) * this)]
  rw [inner_R_gen k0 ν hf]
  rw [PV_lin4 ν k0 (SPer_sinf _) (SPer_cosf _) (SPer_sinf _) (SPer_sinf _),
    sum_PV_trig1 ν, Xi_sin δ r k0 n, Yi_sin δ r k0 n]
  have eR : (fun θ => _root_.deriv (sinf (n + 1)) θ * (Nonlin.JA P P.lam ν * Real.cos θ +
      Nonlin.JB P P.lam ν * Real.sin θ)) = fun θ =>
      (((n : ℝ) + 1) * Nonlin.JA P P.lam ν / 2) * cosf (n + 2) θ +
        (((n : ℝ) + 1) * Nonlin.JA P P.lam ν / 2) * cosf n θ +
        (((n : ℝ) + 1) * Nonlin.JB P P.lam ν / 2) * sinf (n + 2) θ +
        (-(((n : ℝ) + 1) * Nonlin.JB P P.lam ν / 2)) * sinf n θ := by
    funext θ
    rw [deriv_sinf]
    have h1 := E3 n θ
    have h2 := E4 n θ
    push_cast at h1 h2 ⊢
    linear_combination (((n : ℝ) + 1) * Nonlin.JB P P.lam ν) * h1 +
      (((n : ℝ) + 1) * Nonlin.JA P P.lam ν) * h2
  rw [eR, PV_lin4 ν k0 (SPer_cosf _) (SPer_cosf _) (SPer_sinf _) (SPer_sinf _)]
  simp only [PV_cosf, PV_sinf, Nonlin.JA, Nonlin.JB, momSH_Ms, momCH_Mc]
  have h4 : (4 * π) ≠ 0 := by positivity
  field_simp
  ring

end Phi

section Coef

variable {δ r : ℝ}

/-- The stationary profile as an element of `Hd`. -/
abbrev q0H (P : Params) (δ r : ℝ) : Hd P := funH P (-1) (qvec P δ (2 * P.K * r)) (smoothPer_qvec δ _)

lemma coeff_add' (u v : Hd P) (k : Idx P.d) (n : ℕ) :
    Hd.coeff P (-1) (u + v) k n = Hd.coeff P (-1) u k n + Hd.coeff P (-1) v k n := by
  unfold Hd.coeff Kuramoto.coeff
  simp only [WithLp.ofLp_add, Pi.add_apply, lp.coeFn_add]
  ring

lemma pA_add (x y : Hd P) (k : Idx P.d) (j : ℕ) :
    MF.pA P (x + y) k j = MF.pA P x k j + zc P y k j := by
  cases j with
  | zero => simp [MF.pA_zero, zc]
  | succ n => simp only [MF.pA_succ, coeff_add', zc, Nat.succ_ne_zero, if_false]; ring

lemma moments_q (hr : SelfCons P δ r) :
    MF.cosMom P.lam (MF.pA P (q0H P δ r)) = r ∧ MF.sinMom P.lam (MF.pA P (q0H P δ r)) = 0 := by
  have hc : ∀ i, (MF.pA P (q0H P δ r) i 1).re =
      ∫ θ in (0 : ℝ)..(2 * π), Real.cos θ * qvec P δ (2 * P.K * r) i θ := by
    intro i
    have := int_qcos (P := P) δ (2 * P.K * r) i 1
    simp only [cosf, Nat.cast_one, one_mul] at this
    rw [← this]
    congr 1; funext θ; ring
  have hs : ∀ i, -(MF.pA P (q0H P δ r) i 1).im =
      ∫ θ in (0 : ℝ)..(2 * π), Real.sin θ * qvec P δ (2 * P.K * r) i θ := by
    intro i
    have := int_qsin (P := P) δ (2 * P.K * r) i 1
    simp only [sinf, Nat.cast_one, one_mul] at this
    rw [← this]
    congr 1; funext θ; ring
  constructor
  · unfold MF.cosMom
    simp_rw [hc]
    exact hr.momC_qvec
  · unfold MF.sinMom
    have e : -∑ i, P.lam i * (MF.pA P (q0H P δ r) i 1).im =
        ∑ i, P.lam i * (-(MF.pA P (q0H P δ r) i 1).im) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [e]
    simp_rw [hs]
    have : momS P (qvec P δ (2 * P.K * r)) = 0 := sum_lam_integral_sin_q P δ _
    exact this

lemma nl_q (hr : SelfCons P δ r) (k0 : Idx P.d) (n : ℕ) :
    MF.nl P δ P.lam (MF.pA P (q0H P δ r)) k0 (n + 1) =
      ((((n + 1 : ℕ) : ℝ) ^ 2 / 2 : ℝ) : ℂ) * MF.pA P (q0H P δ r) k0 (n + 1) := by
  obtain ⟨hc, hs⟩ := moments_q hr
  have h1 := stat_cos δ r k0 n hr
  have h2 := stat_sin δ r k0 n hr
  unfold MF.nl MF.flux MF.cMin MF.cPlu MF.acoef MF.bcoef
  rw [hc, hs]
  obtain ⟨c, hcd⟩ : ∃ c : ℝ, c = (((n + 1 : ℕ) : ℝ) ^ 2 / 2 : ℝ) := ⟨_, rfl⟩
  rw [← hcd]
  apply Complex.ext
  · simp only [Aq] at h1 h2
    simp [Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im, Complex.re_ofReal_mul,
      Complex.im_ofReal_mul]
    rw [hcd]
    push_cast
    simp only [show n + 1 + 1 = n + 2 from rfl]
    linear_combination (1 : ℝ) * h1
  · simp only [Aq] at h1 h2
    simp [Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im, Complex.re_ofReal_mul,
      Complex.im_ofReal_mul]
    rw [hcd]
    push_cast
    simp only [show n + 1 + 1 = n + 2 from rfl]
    linear_combination (-1 : ℝ) * h2

lemma moments_A (hr : SelfCons P δ r) (ν : Hd P) :
    MF.cosMom P.lam (MF.pA P (q0H P δ r + ν)) = r + Mc P ν ∧
      MF.sinMom P.lam (MF.pA P (q0H P δ r + ν)) = Ms P ν := by
  obtain ⟨hc, hs⟩ := moments_q hr
  constructor
  · unfold MF.cosMom at hc ⊢
    simp only [pA_add, Complex.add_re, mul_add, Finset.sum_add_distrib, hc]
    rfl
  · unfold MF.sinMom at hs ⊢
    simp only [pA_add, Complex.add_im, mul_add, Finset.sum_add_distrib, neg_add]
    unfold Ms; linarith

/-- The coefficient right-hand side `-(m²/2) c + nl(c)` evaluated at `q0 + ν`. -/
def Fco (δ r : ℝ) (k0 : Idx P.d) (n : ℕ) (ν : Hd P) : ℂ :=
  -((((n + 1 : ℕ) : ℝ) ^ 2 / 2 : ℝ) : ℂ) * MF.pA P (q0H P δ r + ν) k0 (n + 1) +
    MF.nl P δ P.lam (MF.pA P (q0H P δ r + ν)) k0 (n + 1)

lemma coef_re (hr : SelfCons P δ r) (k0 : Idx P.d) (n : ℕ) (ν : Hd P) :
    (4 * π / P.lam k0) * PhiC δ r k0 n ν = (Fco δ r k0 n ν).re := by
  have h1 := stat_cos δ r k0 n hr
  have hl := P.lam_pos k0
  rw [Phi_cos hr, ← mul_assoc, show (4 * π / P.lam k0) * (P.lam k0 / (4 * π)) = 1 by field_simp,
    one_mul]
  obtain ⟨hc, hs⟩ := moments_A hr ν
  unfold Fco MF.nl MF.flux MF.cMin MF.cPlu MF.acoef MF.bcoef
  rw [hc, hs]
  obtain ⟨c, hcd⟩ : ∃ c : ℝ, c = (((n + 1 : ℕ) : ℝ) ^ 2 / 2 : ℝ) := ⟨_, rfl⟩
  rw [← hcd]
  simp only [pA_add]
  simp [Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im, Complex.re_ofReal_mul,
    Complex.im_ofReal_mul]
  rw [hcd]
  push_cast
  simp only [show n + 1 + 1 = n + 2 from rfl]
  simp only [Aq] at h1
  unfold zc
  simp
  linear_combination (-1 : ℝ) * h1

lemma coef_im (hr : SelfCons P δ r) (k0 : Idx P.d) (n : ℕ) (ν : Hd P) :
    -((4 * π / P.lam k0) * PhiS δ r k0 n ν) = (Fco δ r k0 n ν).im := by
  have h1 := stat_sin δ r k0 n hr
  have hl := P.lam_pos k0
  rw [Phi_sin hr, ← mul_assoc, show (4 * π / P.lam k0) * (P.lam k0 / (4 * π)) = 1 by field_simp,
    one_mul]
  obtain ⟨hc, hs⟩ := moments_A hr ν
  unfold Fco MF.nl MF.flux MF.cMin MF.cPlu MF.acoef MF.bcoef
  rw [hc, hs]
  obtain ⟨c, hcd⟩ : ∃ c : ℝ, c = (((n + 1 : ℕ) : ℝ) ^ 2 / 2 : ℝ) := ⟨_, rfl⟩
  rw [← hcd]
  simp only [pA_add]
  simp [Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im, Complex.re_ofReal_mul,
    Complex.im_ofReal_mul]
  rw [hcd]
  push_cast
  simp only [show n + 1 + 1 = n + 2 from rfl]
  simp only [Aq] at h1
  unfold zc
  simp
  linear_combination (1 : ℝ) * h1

end Coef


end PartB

section PartC

variable {P : Params} {δ r : ℝ} {hr : SelfCons P δ r} (LA : LinearAt P δ r hr)

lemma integral_cosf (j : ℕ) (hj : 1 ≤ j) : ∫ θ in (0 : ℝ)..(2 * π), cosf j θ = 0 := by
  have hj' : (j : ℝ) ≠ 0 := by exact_mod_cast (by omega : j ≠ 0)
  have := intervalIntegral.integral_comp_mul_left (a := 0) (b := 2 * π) (fun x => Real.cos x) hj'
  simp only [cosf]
  rw [this, integral_cos]
  have e : (j : ℝ) * (2 * π) = ((2 * j : ℕ) : ℝ) * π := by push_cast; ring
  rw [e, Real.sin_nat_mul_pi]; simp

lemma integral_sinf (j : ℕ) (hj : 1 ≤ j) : ∫ θ in (0 : ℝ)..(2 * π), sinf j θ = 0 := by
  have hj' : (j : ℝ) ≠ 0 := by exact_mod_cast (by omega : j ≠ 0)
  have := intervalIntegral.integral_comp_mul_left (a := 0) (b := 2 * π) (fun x => Real.sin x) hj'
  simp only [sinf]
  rw [this, integral_sin, mul_zero, Real.cos_zero, Real.cos_nat_mul_two_pi]; simp

lemma mean_Tk (k0 : Idx P.d) {f : ℝ → ℝ} (hf : ∫ θ in (0 : ℝ)..(2 * π), f θ = 0) (k : Idx P.d) :
    ∫ θ in (0 : ℝ)..(2 * π), Tk P k0 f k θ = 0 := by
  by_cases h : k = k0
  · subst h; rw [Tk_self]; exact hf
  · rw [Tk_ne h]; simp

lemma continuous_pA_add (x : Hd P) (i : Idx P.d) (j : ℕ) :
    Continuous fun ν : Hd P => MF.pA P (x + ν) i j := by
  cases j with
  | zero => simp only [MF.pA_zero]; exact continuous_const
  | succ n =>
    simp only [MF.pA_succ]
    exact continuous_const.mul ((MF.continuous_coeff (-1) i n).comp (continuous_const.add continuous_id))

lemma continuous_Fco (δ r : ℝ) (k0 : Idx P.d) (n : ℕ) : Continuous (Fco (P := P) δ r k0 n) := by
  have hA := continuous_pA_add (q0H P δ r)
  unfold Fco MF.nl MF.flux MF.cMin MF.cPlu MF.acoef MF.bcoef MF.sinMom MF.cosMom
  have hs : Continuous fun ν : Hd P => ∑ i, P.lam i * (MF.pA P (q0H P δ r + ν) i 1).re :=
    by
    have := fun i => Complex.continuous_re.comp (hA i 1)
    fun_prop
  have hs' : Continuous fun ν : Hd P => ∑ i, P.lam i * (MF.pA P (q0H P δ r + ν) i 1).im :=
    by
    have := fun i => Complex.continuous_im.comp (hA i 1)
    fun_prop
  have h1 := hA k0 (n + 1)
  have h2 := hA k0 (n + 1 - 1)
  have h3 := hA k0 (n + 1 + 1)
  fun_prop

section Block0

variable {r0 : ℝ} (hr0 : 0 < r0)

/-- **The coefficient ODE of a frame-`0` mild block**: `c(t) = c(0) + ∫₀ᵗ (-(m²/2) c + nl(c))`
for the coefficients of `q₀ + u_t`. -/
theorem block_coef0 {u0 : Hd P} {u : ℝ → Hd P} {T : ℝ} (hT : 0 ≤ T)
    (hm : (setting LA r0 hr0).MildOn u0 u T) (hb : (setting LA r0 hr0).InBall u T)
    (k0 : Idx P.d) (n : ℕ) :
    ∀ t ∈ Icc 0 T, MF.pA P (q0H P δ r + u t) k0 (n + 1) =
      MF.pA P (q0H P δ r + u 0) k0 (n + 1) + ∫ s in (0 : ℝ)..t, Fco δ r k0 n (u s) := by
  intro t ht
  have hcont : ContinuousOn (fun s => Fco δ r k0 n (u s)) (Icc 0 T) :=
    (continuous_Fco δ r k0 n).comp_continuousOn hm.1
  have hsub : uIcc 0 t ⊆ Icc 0 T := by
    rw [uIcc_of_le ht.1]; exact Icc_subset_Icc le_rfl ht.2
  have hint : IntervalIntegrable (fun s => Fco δ r k0 n (u s)) volume 0 t :=
    (hcont.mono hsub).intervalIntegrable
  have hl := P.lam_pos k0
  have hπ : (4 * π / P.lam k0) ≠ 0 := by positivity
  have hc := mild_weak LA hr0 hT hm hb (smoothPer_Tk (SPer_cosf (n + 1)) k0)
    (mean_Tk k0 (integral_cosf (n + 1) (by omega))) t ht
  have hs := mild_weak LA hr0 hT hm hb (smoothPer_Tk (SPer_sinf (n + 1)) k0)
    (mean_Tk k0 (integral_sinf (n + 1) (by omega))) t ht
  rw [PV_cos, PV_cos] at hc
  rw [PV_sin, PV_sin] at hs
  change _ = ∫ s in (0 : ℝ)..t, PhiC δ r k0 n (u s) at hc
  change _ = ∫ s in (0 : ℝ)..t, PhiS δ r k0 n (u s) at hs
  have hre : (MF.pA P (q0H P δ r + u t) k0 (n + 1)).re - (MF.pA P (q0H P δ r + u 0) k0 (n + 1)).re =
      ∫ s in (0 : ℝ)..t, (Fco δ r k0 n (u s)).re := by
    have e : ∫ s in (0 : ℝ)..t, (Fco δ r k0 n (u s)).re =
        (4 * π / P.lam k0) * ∫ s in (0 : ℝ)..t, PhiC δ r k0 n (u s) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun s _ => (coef_re hr k0 n (u s)).symm
    rw [e, ← hc]
    simp only [pA_add, zc, Nat.succ_ne_zero, if_false, Complex.add_re]
    field_simp
    ring
  have him : (MF.pA P (q0H P δ r + u t) k0 (n + 1)).im - (MF.pA P (q0H P δ r + u 0) k0 (n + 1)).im =
      ∫ s in (0 : ℝ)..t, (Fco δ r k0 n (u s)).im := by
    have e : ∫ s in (0 : ℝ)..t, (Fco δ r k0 n (u s)).im =
        -((4 * π / P.lam k0) * ∫ s in (0 : ℝ)..t, PhiS δ r k0 n (u s)) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun s _ => (coef_im hr k0 n (u s)).symm
    rw [e, ← hs]
    simp only [pA_add, zc, Nat.succ_ne_zero, if_false, Complex.add_im]
    field_simp
    ring
  apply Complex.ext
  · rw [Complex.add_re]
    have := intervalIntegral.intervalIntegral_re hint
    simp only [RCLike.re_to_complex] at this
    rw [← this, ← hre]; ring
  · rw [Complex.add_im]
    have := intervalIntegral.intervalIntegral_im hint
    simp only [RCLike.im_to_complex] at this
    rw [← this, ← him]; ring

end Block0

end PartC

section PartD

variable {P : Params}

/-- The rotation phase `e^{-ijψ}`. -/
def eph (ψ : ℝ) (j : ℕ) : ℂ := Complex.exp (((-((j : ℝ) * ψ) : ℝ) : ℂ) * Complex.I)

lemma eph_add (ψ : ℝ) (a b : ℕ) : eph ψ (a + b) = eph ψ a * eph ψ b := by
  unfold eph; rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma conj_eph (ψ : ℝ) (j : ℕ) : conj (eph ψ j) * eph ψ j = 1 := by
  unfold eph
  rw [← Complex.exp_conj, ← Complex.exp_add]
  simp [map_mul, Complex.conj_ofReal]

lemma pA_rot (ψ : ℝ) (x : Hd P) (k : Idx P.d) (j : ℕ) :
    MF.pA P (rotH P ψ x) k j = eph ψ j * MF.pA P x k j := by
  cases j with
  | zero => simp [MF.pA_zero, eph]
  | succ n =>
    simp only [MF.pA_succ, Hd.coeff, Kuramoto.coeff, mapH_apply, rotH, rot_apply, eph, freq]
    push_cast
    ring_nf

lemma cMin_eq (A : MF.Coef P) :
    MF.cMin P P.lam A = Complex.I * (P.K : ℂ) / 2 * ∑ i, (P.lam i : ℂ) * A i 1 := by
  apply Complex.ext
  · simp [MF.cMin, MF.acoef, MF.bcoef, MF.sinMom, MF.cosMom, Complex.re_sum, Complex.im_sum]
    ring
  · simp [MF.cMin, MF.acoef, MF.bcoef, MF.sinMom, MF.cosMom, Complex.re_sum, Complex.im_sum]
    ring

lemma cPlu_eq (A : MF.Coef P) :
    MF.cPlu P P.lam A = -(Complex.I * (P.K : ℂ) / 2) * conj (∑ i, (P.lam i : ℂ) * A i 1) := by
  apply Complex.ext
  · simp [MF.cPlu, MF.acoef, MF.bcoef, MF.sinMom, MF.cosMom, Complex.re_sum, Complex.im_sum]
    ring
  · simp [MF.cPlu, MF.acoef, MF.bcoef, MF.sinMom, MF.cosMom, Complex.re_sum, Complex.im_sum]
    ring

lemma nl_rot (δ ψ : ℝ) (A : MF.Coef P) (k : Idx P.d) (n : ℕ) :
    MF.nl P δ P.lam (fun k j => eph ψ j * A k j) k (n + 1) =
      eph ψ (n + 1) * MF.nl P δ P.lam A k (n + 1) := by
  have hS : ∑ i, (P.lam i : ℂ) * (eph ψ 1 * A i 1) = eph ψ 1 * ∑ i, (P.lam i : ℂ) * A i 1 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  have h1 := eph_add ψ n 1
  have h2 := eph_add ψ (n + 1) 1
  have hc := conj_eph ψ 1
  unfold MF.nl MF.flux
  rw [cMin_eq, cPlu_eq, cMin_eq, cPlu_eq]
  simp only [hS, map_mul, Nat.add_sub_cancel]
  rw [h2, h1]
  linear_combination
    ((-(Complex.I * ((n + 1 : ℕ) : ℂ))) * (-(Complex.I * (P.K : ℂ) / 2)) *
      conj (∑ i, (P.lam i : ℂ) * A i 1) * A k (n + 1 + 1) * eph ψ n * eph ψ 1) * hc

/-- The right-hand side of the coefficient ODE, as a function of the state. -/
def Gco (P : Params) (δ : ℝ) (k : Idx P.d) (m : ℕ) (x : Hd P) : ℂ :=
  -(((m : ℝ) ^ 2 / 2 : ℝ) : ℂ) * MF.pA P x k m + MF.nl P δ P.lam (MF.pA P x) k m

lemma Gco_rot (δ ψ : ℝ) (x : Hd P) (k : Idx P.d) (n : ℕ) :
    Gco P δ k (n + 1) (rotH P ψ x) = eph ψ (n + 1) * Gco P δ k (n + 1) x := by
  unfold Gco
  have : MF.pA P (rotH P ψ x) = fun k j => eph ψ j * MF.pA P x k j := by
    funext k j; exact pA_rot ψ x k j
  rw [this, nl_rot]
  beta_reduce
  ring

lemma continuous_pA (i : Idx P.d) (j : ℕ) : Continuous fun ν : Hd P => MF.pA P ν i j := by
  have := continuous_pA_add (0 : Hd P) i j
  simpa using this

lemma continuous_Gco (δ : ℝ) (k : Idx P.d) (m : ℕ) : Continuous (Gco P δ k m) := by
  have hA := continuous_pA (P := P)
  unfold Gco MF.nl MF.flux MF.cMin MF.cPlu MF.acoef MF.bcoef MF.sinMom MF.cosMom
  have hs : Continuous fun ν : Hd P => ∑ i, P.lam i * (MF.pA P ν i 1).re := by
    have := fun i => Complex.continuous_re.comp (hA i 1)
    fun_prop
  have hs' : Continuous fun ν : Hd P => ∑ i, P.lam i * (MF.pA P ν i 1).im := by
    have := fun i => Complex.continuous_im.comp (hA i 1)
    fun_prop
  have h1 := hA k m
  have h2 := hA k (m - 1)
  have h3 := hA k (m + 1)
  fun_prop

end PartD

section PartE

open Stab

variable {P : Params} {δ r : ℝ} {hr : SelfCons P δ r} (LA : LinearAt P δ r hr)

/-- **Coefficient ODE of one block** (global frame). -/
theorem block_weak {ψ : ℝ} {x : Hd P} {g : ℝ → Hd P} {b : ℝ} (hb0 : 0 ≤ b)
    (hB : BlockSol LA ψ x g b) (k : Idx P.d) (n : ℕ) :
    ∀ t ∈ Icc 0 b, MF.pA P (g t) k (n + 1) =
      MF.pA P (g 0) k (n + 1) + ∫ s in (0 : ℝ)..t, Gco P δ k (n + 1) (g s) := by
  obtain ⟨u, hm, hbl, hg⟩ := hB
  intro t ht
  have hq : LA.Q.q0 = q0H P δ r := rfl
  have hgu : ∀ s ∈ Icc 0 b, g s = rotH P ψ (q0H P δ r + u s) := fun s hs => by
    rw [hg s hs, map_add, hq]
  have h0 : (0 : ℝ) ∈ Icc 0 b := ⟨le_rfl, hb0⟩
  have key := block_coef0 LA (r0S_pos LA) hb0 hm hbl k n t ht
  have hsub : uIcc 0 t ⊆ Icc 0 b := by
    rw [uIcc_of_le ht.1]; exact Icc_subset_Icc le_rfl ht.2
  have e1 : ∫ s in (0 : ℝ)..t, Gco P δ k (n + 1) (g s) =
      eph ψ (n + 1) * ∫ s in (0 : ℝ)..t, Fco δ r k n (u s) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s hs => ?_
    simp only [hgu s (hsub hs)]
    exact Gco_rot δ ψ _ k n
  rw [e1, hgu t ht, hgu 0 h0, pA_rot, pA_rot, key]
  ring

variable {ψ0 : ℝ} {p0 : Hd P} {p : ℝ → Hd P} {ψs : ℕ → ℝ}

/-- The pointwise coefficient ODE for the PDE path, on `[0, ∞)`. -/
theorem pdePath_weak (hP : IsPDEPath LA ψ0 p0 p ψs) (hc : Continuous p) (k : Idx P.d) (n : ℕ) :
    ∀ t, 0 ≤ t → MF.pA P (p t) k (n + 1) =
      MF.pA P (p 0) k (n + 1) + ∫ s in (0 : ℝ)..t, Gco P δ k (n + 1) (p s) := by
  have hT := T_pos LA
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun s => Gco P δ k (n + 1) (p s)) volume a b :=
    fun a b => ((continuous_Gco δ k (n + 1)).comp hc).intervalIntegrable a b
  -- one block, shifted
  have hblk : ∀ (j : ℕ) (s : ℝ), s ∈ Icc 0 LA.K.T →
      MF.pA P (p (j * LA.K.T + s)) k (n + 1) = MF.pA P (p (j * LA.K.T)) k (n + 1) +
        ∫ σ in (j * LA.K.T)..(j * LA.K.T + s), Gco P δ k (n + 1) (p σ) := by
    intro j s hs
    have := block_weak LA hT.le (hP.block j) k n s hs
    simp only [add_zero] at this
    rw [this, intervalIntegral.integral_comp_add_left (fun σ => Gco P δ k (n + 1) (p σ)) (j * LA.K.T)]
    simp
  have hnode : ∀ j : ℕ, MF.pA P (p (j * LA.K.T)) k (n + 1) =
      MF.pA P (p 0) k (n + 1) + ∫ σ in (0 : ℝ)..(j * LA.K.T), Gco P δ k (n + 1) (p σ) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have h := hblk j LA.K.T ⟨hT.le, le_rfl⟩
      have e : (((j + 1 : ℕ) : ℝ)) * LA.K.T = j * LA.K.T + LA.K.T := by push_cast; ring
      rw [e, h, ih, add_assoc, intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _)]
  intro t ht
  set j := ⌊t / LA.K.T⌋₊ with hj
  have h1 : (j : ℝ) * LA.K.T ≤ t := by
    have := Nat.floor_le (div_nonneg ht hT.le)
    rw [← hj] at this
    calc (j : ℝ) * LA.K.T ≤ (t / LA.K.T) * LA.K.T := mul_le_mul_of_nonneg_right this hT.le
      _ = t := by field_simp
  have h2 : t - j * LA.K.T ≤ LA.K.T := by
    have := Nat.lt_floor_add_one (t / LA.K.T)
    rw [← hj] at this
    have h3 : t / LA.K.T * LA.K.T < ((j : ℝ) + 1) * LA.K.T := mul_lt_mul_of_pos_right this hT
    rw [div_mul_cancel₀ _ hT.ne'] at h3
    linarith
  have := hblk j (t - j * LA.K.T) ⟨by linarith, h2⟩
  rw [add_sub_cancel] at this
  rw [this, hnode j, add_assoc, intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _)]

/-- **T3-4a**: the T3-2 path satisfies the coefficient ODE of `MF.IsMildFP.weak`
(`c(t) = c(0) + ∫₀ᵗ (-(m²/2) c + nl c)`, `m ≥ 1`), for all `t ≥ 0`. -/
theorem pdePath_weak_coef (hP : IsPDEPath LA ψ0 p0 p ψs) (hc : Continuous p) (k : Idx P.d) (m : ℕ)
    (hm : 1 ≤ m) : ∀ t, 0 ≤ t → MF.pA P (p t) k m = MF.pA P (p 0) k m +
      ∫ u in (0 : ℝ)..t, (-(((m : ℝ) ^ 2 / 2 : ℝ) : ℂ) * MF.pA P (p u) k m +
        MF.nl P δ P.lam (MF.pA P (p u)) k m) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  exact pdePath_weak LA hP hc k n

/-- The path is continuous on every `[0, s]` (from the global continuity given by `stability`). -/
theorem pdePath_cont (hc : Continuous p) (s : ℝ) : ContinuousOn p (Icc 0 s) := hc.continuousOn

end PartE

end T3
end Kuramoto
