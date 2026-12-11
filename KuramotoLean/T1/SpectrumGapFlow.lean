module

public import KuramotoLean.T1.SpectrumVectorGap
public import KuramotoLean.T1.SpectrumEnergyDensity
public import KuramotoLean.T1.SpectrumEnergySymm
public import KuramotoLean.T1.SpectrumPoincare

/-! # T1-4: exponential decay on the transverse space at zero disorder -/

@[expose] public section

noncomputable section

open Set Real MeasureTheory intervalIntegral

namespace Kuramoto.SpecEnergy

open T1

variable {P : Params} {r : ℝ}

local notation "J" => ContinuousLinearMap.restrictScalars ℝ (inclH P 1 (-1) (by norm_num))
local notation "B" => formBGP P.K r
local notation "L₀" => Prof.Lop_H (Prof.ofSmooth (smoothPer_qvec (P := P) 0 (2 * P.K * r))) 0 1

/-- Pairing with a neutral vector is conserved along a level-one orbit. -/
theorem formBGP_Tq_kernel (hr : momC P (qv0 P r) = r) {e : Hd P} (he : L₀ e = 0)
    (w : Hd P) {t : ℝ} (ht : 0 ≤ t) :
    B (J e) (J (Tq 0 r 0 1 t w)) = B (J e) (J w) := by
  let ℓ := formBGPCLM P.K r (J e)
  let f (s : ℝ) := ℓ (J (Tq 0 r 0 1 s w))
  have hf : ContinuousOn f (Icc 0 t) :=
    ℓ.continuous.comp_continuousOn ((J).continuous.comp_continuousOn
      ((Tq_cont 0 r 0 1 w).mono fun _ hs => hs.1))
  have hd (s : ℝ) (hs : s ∈ Ioo 0 t) : HasDerivWithinAt f 0 (Ioi s) s := by
    have d := Tq_hasDerivWithinAt_right 0 r 0 1 w hs.1.le
    norm_num only [show (1 : ℝ) - 2 = -1 by norm_num] at d
    rw [profRot_zero_phase] at d
    have h := ℓ.hasFDerivAt.comp_hasDerivWithinAt s (d.mono Ioi_subset_Ici_self)
    have hz : ℓ (L₀ (Tq 0 r 0 1 s w)) = 0 := by
      change B (J e) (L₀ _) = 0
      simp only [ContinuousLinearMap.coe_restrictScalars']
      rw [formBGP_Lop_H_symm hr, he]
      exact (formBGPCLM P.K r (J (Tq 0 r 0 1 s w))).map_zero
    rw [hz] at h
    exact h
  have h := integral_eq_sub_of_hasDeriv_right_of_le ht hf hd (intervalIntegrable_const (c := (0 : ℝ)))
  rw [intervalIntegral.integral_zero] at h
  simpa [f, ℓ, Tq_zero] using sub_eq_zero.mp h.symm

/-- The integrated BGP identity gives exponential energy decay on level-one
data orthogonal to the kernel, at rate twice the Hilbert norm decay rate. -/
theorem formBGP_Tq_decay_domain (hr : momC P (qv0 P r) = r) {e : Hd P} (he : L₀ e = 0)
    {c : ℝ} (hc : 0 ≤ c)
    (hgap : ∀ v : Hd P, B (J e) (J v) = 0 → 2 * π * c * B (J v) (J v) ≤ Dh P r v)
    (w : Hd P) (hw : B (J e) (J w) = 0) {t : ℝ} (ht : 0 ≤ t) :
    B (J (Tq 0 r 0 1 t w)) (J (Tq 0 r 0 1 t w)) ≤
      exp (-(2 * c) * t) * B (J w) (J w) := by
  let v (s : ℝ) := Tq 0 r 0 1 s w
  let E (s : ℝ) := B (J (v (max s 0))) (J (v (max s 0)))
  have hv : Continuous (fun s => v (max s 0)) :=
    (Tq_cont 0 r 0 1 w).comp_continuous (continuous_id.max continuous_const) (fun s => le_max_right _ _)
  have hE : Continuous E :=
    (formBGPCLM P.K r).continuous₂.comp (((J).continuous.comp hv).prodMk ((J).continuous.comp hv))
  have hEv {s : ℝ} (hs : 0 ≤ s) : E s = B (J (v s)) (J (v s)) := by
    simp [E, max_eq_left hs]
  have h := SpecPoincare.decay_of_integral_ineq hc hE (fun a b ha hab => by
    have hs := formBGP_Tq_sub_eq_integral_Dh r w ha hab
    have hv' : ContinuousOn v (Icc a b) := (Tq_cont 0 r 0 1 w).mono (fun s hs => ha.trans hs.1)
    have hd := (continuous_Dh P r).comp_continuousOn hv'
    have hi := intervalIntegral.integral_mono_on (μ := volume) hab
      ((continuous_const.mul hE).intervalIntegrable a b) (hd.intervalIntegrable_of_Icc hab)
      (fun s hs => by
        have hst := ha.trans hs.1
        change 2 * π * c * E s ≤ Dh P r (v s)
        rw [hEv hst]
        exact hgap _ ((formBGP_Tq_kernel hr he w hst).trans hw))
    change (∫ s in a..b, 2 * π * c * E s) ≤ ∫ s in a..b, Dh P r (v s) at hi
    rw [intervalIntegral.integral_const_mul] at hi
    have hdiff : E b - E a = -π⁻¹ * ∫ s in a..b, Dh P r (v s) := by
      rw [hEv (ha.trans hab), hEv ha]; exact hs
    have hi' := mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr pi_pos.le)
    have hc' : π⁻¹ * (2 * π * c * (∫ s in a..b, E s)) = 2 * c * ∫ s in a..b, E s := by
      field_simp
    rw [hc'] at hi'
    linarith) t ht
  rw [hEv ht, hEv le_rfl] at h
  simpa only [v, Tq_zero, ContinuousLinearMap.id_apply] using h

/-- Density of level-one data after removing the neutral component extends the
energy decay estimate to every transverse datum in level minus one. -/
theorem formBGP_Tq_decay_of_gap (hr : momC P (qv0 P r) = r) {e : Hd P}
    (he : L₀ e = 0) (hne : B (J e) (J e) ≠ 0) {c : ℝ} (hc : 0 ≤ c)
    (hgap : ∀ v : Hd P, B (J e) (J v) = 0 → 2 * π * c * B (J v) (J v) ≤ Dh P r v)
    (w : Hd P) (hw : B (J e) w = 0) {t : ℝ} (ht : 0 ≤ t) :
    B (Tq 0 r 0 (-1) t w) (Tq 0 r 0 (-1) t w) ≤ exp (-(2 * c) * t) * B w w := by
  let ℓ := formBGPCLM P.K r (J e)
  let Q (x : Hd P) := x - (ℓ x / ℓ (J e)) • J e
  have hQ : Continuous Q := continuous_id.sub ((ℓ.continuous.div_const _).smul continuous_const)
  let T := Tq (P := P) 0 r 0 (-1) t
  let E (x : Hd P) := B x x
  have hE : Continuous E := (formBGPCLM P.K r).continuous₂.comp (continuous_id.prodMk continuous_id)
  have hall (x : Hd P) : E (T (Q x)) ≤ exp (-(2 * c) * t) * E (Q x) := by
    apply (dense_funH_mean_zero P (-1)).induction (P := fun y => E (T (Q y)) ≤ exp (-(2 * c) * t) * E (Q y))
      _ (isClosed_le (hE.comp (T.continuous.comp hQ)) (continuous_const.mul (hE.comp hQ))) x
    rintro _ ⟨u, hu, _, rfl⟩
    let y := funH P 1 u hu
    have hy : J y = funH P (-1) u hu := funH_incl hu _ _ _
    let z := y - (ℓ (J y) / ℓ (J e)) • e
    have hz : J z = Q (J y) := by simp [z, Q]
    have horth : B (J e) (J z) = 0 := by
      change ℓ (J z) = 0
      have hn : ℓ (J e) ≠ 0 := hne
      rw [hz]; simp only [Q, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hn, sub_self]
    have hi : J (Tq 0 r 0 1 t z) = T (J z) :=
      DFunLike.congr_fun (Tq_incl (P := P) 0 r 0 (s := 1) (t := -1) (by norm_num) t) z
    have h := formBGP_Tq_decay_domain hr he hc hgap z horth ht
    rw [hi, hz, hy] at h
    exact h
  have hQw : Q w = w := by
    have hz : ℓ w = 0 := hw
    simp only [Q, hz, zero_div, zero_smul, sub_zero]
  simpa only [hQw] using hall w

/-- Convert BGP energy decay to the Hilbert norm using the two explicit
equivalence constants. The square root of their ratio is `exp |2 K r|`. -/
theorem norm_le_of_formBGP_decay (u w : Hd P) {a : ℝ}
    (h : B u u ≤ exp (2 * a) * B w w) :
    ‖u‖ ≤ exp |2 * P.K * r| * exp a * ‖w‖ := by
  let x := |2 * P.K * r|
  let Z := 2 * Zvm (2 * P.K * r)
  have hZ : 0 < Z := by dsimp [Z]; positivity [Zvm_pos (2 * P.K * r)]
  have hu : (Z * exp (-x)) * ‖u‖ ^ 2 ≤ B u u := by
    simpa only [Z, x, mul_assoc] using (formBGP_equiv P.K r u).1
  have hw : B w w ≤ (Z * exp x) * ‖w‖ ^ 2 := by
    simpa only [Z, x, mul_assoc] using (formBGP_equiv P.K r w).2
  have h' := (hu.trans h).trans (mul_le_mul_of_nonneg_left hw (exp_pos _).le)
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  apply (le_of_mul_le_mul_left ?_ (show 0 < Z * exp (-x) by positivity))
  calc
    (Z * exp (-x)) * ‖u‖ ^ 2 ≤ exp (2 * a) * ((Z * exp x) * ‖w‖ ^ 2) := h'
    _ = (Z * exp (-x)) * (exp x * exp a * ‖w‖) ^ 2 := by
      rw [two_mul a, exp_add, exp_neg]
      field_simp

/-- A level-one BGP gap of size `g` yields exponential decay in the usual
level-minus-one norm on the transverse projection. The Haar normalization
converts `g` into the norm decay rate `g/(2π)`. -/
theorem norm_Tq_transverse_of_gap (hr : momC P (qv0 P r) = r) (hr0 : r ≠ 0)
    {g : ℝ} (hg : 0 ≤ g)
    (hgap : ∀ v : Hd P, B (J v) (neutralMode P r (-1)) = 0 →
      g * B (J v) (J v) ≤ Dh P r v)
    (x : Hd P) {t : ℝ} (ht : 0 ≤ t) :
    ‖Tq 0 r 0 (-1) t (transverse P r x)‖ ≤
      exp |2 * P.K * r| * exp (-(g / (2 * π)) * t) * ‖transverse P r x‖ := by
  let e := neutralMode P r 1
  let w := transverse P r x
  have he : J e = neutralMode P r (-1) := neutralMode_incl P r 1 (-1) _
  have hn : B (J e) (J e) ≠ 0 := by
    rw [he]; exact (formBGP_neutralMode_pos P hr hr0 (-1)).ne'
  let c := g / (2 * π)
  have hc : 0 ≤ c := div_nonneg hg (by positivity)
  have hscale : 2 * π * c = g := by dsimp [c]; field_simp
  have h := formBGP_Tq_decay_of_gap hr (Lop_H_neutralMode P hr 1) hn hc
    (fun v hv => by
      rw [hscale]
      apply hgap v
      rw [formBGP_comm, ← he]
      exact hv) w (by
        rw [he, formBGP_comm]
        exact formBGP_transverse_eq_zero P r x) ht
  apply norm_le_of_formBGP_decay
  rwa [show 2 * (-(g / (2 * π)) * t) = -(2 * c) * t by dsimp [c]; ring]

/-- **T1-4**. At the synchronized zero-disorder profile, the semigroup
decays exponentially on the transverse space in the level-minus-one norm. -/
theorem exists_Tq_transverse_decay_stBranch (P : Params) (hK : 1 < P.K) :
    let r := (stBranch P hK).r₀
    ∃ γ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ t, 0 ≤ t → ∀ u : Hd P,
      ‖Tq 0 r 0 (-1) t (transverse P r u)‖ ≤ C * exp (-γ * t) * ‖transverse P r u‖ := by
  let r := (stBranch P hK).r₀
  obtain ⟨hδ, hr, _, h0, hsc, _⟩ := stBranch_spec P hK
  have hs := hsc 0 ⟨by linarith, hδ⟩
  rw [h0] at hs
  obtain ⟨g, hg, hgap⟩ := Dh_transverse_gap_stBranch P hK
  refine ⟨g / (2 * π), by positivity, exp |2 * P.K * r|, exp_pos _, fun t ht u => ?_⟩
  apply norm_Tq_transverse_of_gap hs.momC_qvec hr.ne' hg.le _ u ht
  intro v hv
  change formBGP P.K r ((inclH P 1 (-1) _) v) (neutralMode P r (-1)) = 0 at hv
  have h := hgap v
  change g * formBGP P.K r (transverse P r _) (transverse P r _) ≤ _ at h
  change g * formBGP P.K r ((inclH P 1 (-1) _) v) ((inclH P 1 (-1) _) v) ≤ Dh P r v
  simpa only [transverse, hv, zero_div, zero_smul, sub_zero] using h

end Kuramoto.SpecEnergy
