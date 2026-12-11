module

public import KuramotoLean.T1.SpectrumForm
public import KuramotoLean.T1.SpectrumStable
public import KuramotoLean.T1.Consistency

/-!
# Energy identity at `δ = 0` (T1-4, sub-packet B): link of the form to functions (B1)
-/

@[expose] public section

noncomputable section

open MeasureTheory AddCircle Real intervalIntegral

namespace Kuramoto
namespace SpecEnergy

/-- The primitive `∫₀^θ u`. -/
def prim (u : ℝ → ℝ) (θ : ℝ) : ℝ := ∫ t in (0 : ℝ)..θ, u t

lemma hasDerivAt_prim {u : ℝ → ℝ} (hu : Continuous u) (θ : ℝ) : HasDerivAt (prim u) (u θ) θ :=
  intervalIntegral.integral_hasDerivAt_right (hu.intervalIntegrable _ _)
    (hu.stronglyMeasurableAtFilter _ _) hu.continuousAt

lemma deriv_prim {u : ℝ → ℝ} (hu : Continuous u) : _root_.deriv (prim u) = u :=
  funext fun θ => (hasDerivAt_prim hu θ).deriv

lemma prim_periodic {u : ℝ → ℝ} (hu : SPer u) (h0 : ∫ θ in (0 : ℝ)..(2 * π), u θ = 0) (θ : ℝ) :
    prim u (θ + 2 * π) = prim u θ := by
  have h1 : ∫ t in (0 : ℝ)..(θ + 2 * π), u t = (∫ t in (0 : ℝ)..θ, u t) + ∫ t in θ..(θ + 2 * π), u t :=
    (intervalIntegral.integral_add_adjacent_intervals (hu.cont.intervalIntegrable _ _)
      (hu.cont.intervalIntegrable _ _)).symm
  have h2 : ∫ t in θ..(θ + 2 * π), u t = ∫ t in (0 : ℝ)..(2 * π), u t := by
    have := hu.per
    exact (Function.Periodic.intervalIntegral_add_eq (f := u) (by simpa using this) θ 0).trans (by simp)
  show ∫ t in (0 : ℝ)..(θ + 2 * π), u t = ∫ t in (0 : ℝ)..θ, u t
  rw [h1, h2, h0, add_zero]

lemma sper_prim {u : ℝ → ℝ} (hu : SPer u) (h0 : ∫ θ in (0 : ℝ)..(2 * π), u θ = 0) :
    SPer (prim u) := by
  refine ⟨fun n => ?_, prim_periodic hu h0⟩
  cases n with
  | zero =>
    simp only [Nat.cast_zero]
    exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun x => (hasDerivAt_prim hu.cont x).continuousAt)
  | succ n =>
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨fun x => (hasDerivAt_prim hu.cont x).differentiableAt, by simp, ?_⟩
    rw [deriv_prim hu.cont]; exact hu.cd n


/-- The mean-zero primitive (Haar mean). -/
def prim0 (u : ℝ → ℝ) (θ : ℝ) : ℝ := prim u θ - (2 * π)⁻¹ * ∫ t in (0 : ℝ)..(2 * π), prim u t

lemma sper_prim0 {u : ℝ → ℝ} (hu : SPer u) (h0 : ∫ θ in (0 : ℝ)..(2 * π), u θ = 0) :
    SPer (prim0 u) :=
  (sper_prim hu h0).sub (SPer.const _)

lemma integral_prim0 {u : ℝ → ℝ} (hu : SPer u) (h0 : ∫ θ in (0 : ℝ)..(2 * π), u θ = 0) :
    ∫ θ in (0 : ℝ)..(2 * π), prim0 u θ = 0 := by
  unfold prim0
  have hc := (sper_prim hu h0).cont
  rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
    intervalIntegral.integral_const]
  simp only [smul_eq_mul, sub_zero]
  field_simp
  ring

lemma fc_sub_const' {u : ℝ → ℝ} (hu : SPer u) (c : ℝ) (m : ℤ) (hm : m ≠ 0) :
    fc (fun θ => u θ - c) m = fc u m := by
  have h := fc_sub hu.cont (continuous_const : Continuous fun _ : ℝ => c) m
  have h1 : fc (fun _ : ℝ => c) m = 0 := by
    have := fc_const_mul c (fun _ => (1:ℝ)) m
    simp only [mul_one] at this
    rw [this, Nonlin.fc_const_one]; simp [hm]
  rw [h, h1, sub_zero]

lemma fc_prim0 {u : ℝ → ℝ} (hu : SPer u) (h0 : ∫ θ in (0 : ℝ)..(2 * π), u θ = 0) (m : ℤ)
    (hm : m ≠ 0) : fc (prim0 u) m = fc u m / (Complex.I * (m : ℂ)) := by
  have h := fc_deriv (sper_prim hu h0) m
  rw [deriv_prim hu.cont] at h
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  have e : fc (prim0 u) m = fc (prim u) m := fc_sub_const' (sper_prim hu h0) _ m hm
  rw [e, h]
  field_simp



open SpecForm in
/-- **(B1)** the primitive `U_a` of the level `-1` element of a smooth mean-zero function is the
(Haar-mean-zero) primitive function. -/
theorem U_funL2 {f : ℝ → ℝ} (hf : SPer f) (h0 : ∫ θ in (0 : ℝ)..(2 * π), f θ = 0) :
    U (funL2 (-1) hf) =
      ContinuousMap.toLp (E := ℂ) 2 (haarAddCircle (T := 2 * π)) ℂ (circC (sper_prim0 hf h0)) := by
  have : Fact (0 < 2 * π) := ⟨by positivity⟩
  unfold U
  rw [LinearIsometryEquiv.symm_apply_eq]
  ext m
  rw [fourierBasis_repr, fourierCoeff_toLp, fourierCoeff_circC, lpseq_apply]
  have hf1 : ∀ n : ℕ, funL2 (-1) hf n = (((freq n)⁻¹ : ℝ) : ℂ) * fc f ((n : ℤ) + 1) := fun n => by
    rw [Nonlin.funL2_apply, Real.rpow_neg_one]
  rcases m with (_ | n) | n
  · simp only [Int.ofNat_eq_natCast, Nat.cast_zero]
    rw [cseq_zero]
    exact (fc_zero_mode (integral_prim0 hf h0)).symm
  · have hn : ((Int.ofNat (n + 1)) : ℤ) = (n : ℤ) + 1 := by push_cast; rfl
    rw [hn, cseq_pos, hf1, fc_prim0 hf h0 _ (by omega), cast_idx_c]
    have hfr : (freq n : ℂ) ≠ 0 := by exact_mod_cast (freq_pos n).ne'
    push_cast
    field_simp
    ring_nf
    rw [Complex.I_sq]; ring
  · have hn : (Int.negSucc n : ℤ) = -((n : ℤ) + 1) := by push_cast; rfl
    rw [hn, cseq_neg, hf1, fc_neg, fc_prim0 hf h0 _ (by omega), cast_idx_c]
    have hfr : (freq n : ℂ) ≠ 0 := by exact_mod_cast (freq_pos n).ne'
    simp only [map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal, map_inv₀]
    push_cast
    field_simp
    rw [Complex.I_sq]; ring


lemma haar_integral (h : Circ → ℝ) :
    ∫ x, h x ∂(haarAddCircle (T := 2 * π)) = (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), h (θ : Circ) := by
  have : Fact (0 < 2 * π) := ⟨by positivity⟩
  rw [integral_haarAddCircle, smul_eq_mul]
  congr 1
  have := AddCircle.intervalIntegral_preimage (2 * π) 0 h
  rw [zero_add] at this
  exact this.symm

open SpecForm in
theorem Q_funL2 (K r : ℝ) {f g : ℝ → ℝ} (hf : SPer f) (hg : SPer g)
    (hf0 : ∫ θ in (0 : ℝ)..(2 * π), f θ = 0) (hg0 : ∫ θ in (0 : ℝ)..(2 * π), g θ = 0) :
    Q (wq K r) (funL2 (-1) hf) (funL2 (-1) hg) =
      (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), prim0 f θ * prim0 g θ / q0LP K r θ := by
  have : Fact (0 < 2 * π) := ⟨by positivity⟩
  unfold Q
  rw [U_funL2 hf hf0, U_funL2 hg hg0]
  have hae := ContinuousMap.coeFn_toLp (E := ℂ) (p := 2) (μ := haarAddCircle (T := 2 * π)) (𝕜 := ℂ) (circC (sper_prim0 hf hf0))
  have hae2 := ContinuousMap.coeFn_toLp (E := ℂ) (p := 2) (μ := haarAddCircle (T := 2 * π)) (𝕜 := ℂ) (circC (sper_prim0 hg hg0))
  have e : ∫ x, (starRingEnd ℂ) ((ContinuousMap.toLp (E := ℂ) 2 (haarAddCircle (T := 2 * π)) ℂ (circC (sper_prim0 hf hf0))) x) *
        (wq K r x : ℂ) * (ContinuousMap.toLp (E := ℂ) 2 (haarAddCircle (T := 2 * π)) ℂ (circC (sper_prim0 hg hg0))) x ∂(haarAddCircle (T := 2 * π)) =
      ((∫ x, circFun (sper_prim0 hf hf0) x * wq K r x * circFun (sper_prim0 hg hg0) x ∂(haarAddCircle (T := 2 * π)) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae ?_
    filter_upwards [hae, hae2] with x h1 h2
    rw [h1, h2]
    simp [circC]
  rw [e, Complex.ofReal_re, haar_integral]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ => ?_
  simp only [circFun_coe, wq_coe]
  ring


/-! ### The BGP form: primitive normalised by `∫ U / q = 0` -/

section BGP

open SpecForm

variable (K r : ℝ)

/-- `∫ U_a / q₀` (Haar). -/
def Gw (a : L2) : ℂ := ∫ x, U a x * (wq K r x : ℂ) ∂(haarAddCircle (T := 2 * π))

/-- `∫ 1/q₀` (Haar). -/
def Zw : ℝ := ∫ x, wq K r x ∂(haarAddCircle (T := 2 * π))

lemma Zw_pos : 0 < Zw K r := by
  have : Fact (0 < 2 * π) := ⟨by positivity⟩
  have hc := continuous_wq K r
  unfold Zw
  have hZ := Zvm_pos (2 * K * r)
  have hint : Integrable (wq K r) (haarAddCircle (T := 2 * π)) :=
    Integrable.of_bound hc.aestronglyMeasurable (Zvm (2 * K * r) * Real.exp |2 * K * r|)
      (ae_of_all _ fun x => by simpa using wq_abs_le K r x)
  have := integral_mono (integrable_const (Zvm (2 * K * r) * Real.exp (-|2 * K * r|))) hint
    (fun x => (wq_bounds K r x).1)
  simp only [MeasureTheory.integral_const, probReal_univ, one_smul] at this
  exact lt_of_lt_of_le (by positivity) this

lemma integrable_Uw (a : L2) :
    Integrable (fun x => U a x * (wq K r x : ℂ)) (haarAddCircle (T := 2 * π)) := by
  have : Fact (0 < 2 * π) := ⟨by positivity⟩
  have h := (Lp.memLp (U a)).integrable (by norm_num : (1 : ENNReal) ≤ 2)
  have := h.bdd_mul (c := Zvm (2 * K * r) * Real.exp |2 * K * r|) (f := fun x => (wq K r x : ℂ))
    (Complex.continuous_ofReal.comp (continuous_wq K r)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by simpa using wq_abs_le K r x)
  exact this.congr (Filter.Eventually.of_forall fun x => by simp [mul_comm])

lemma Gw_add (a b : L2) : Gw K r (a + b) = Gw K r a + Gw K r b := by
  unfold Gw
  rw [← integral_add (integrable_Uw K r a) (integrable_Uw K r b)]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_add (U a) (U b)] with x h1
  rw [U_add, h1]; simp only [Pi.add_apply]; ring

lemma Gw_smul (t : ℝ) (a : L2) : Gw K r (t • a) = (t : ℂ) * Gw K r a := by
  unfold Gw
  rw [← MeasureTheory.integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_smul (t : ℂ) (U a)] with x h1
  rw [U_smul, h1]; simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- The BGP form on one class: `Re ∫ conj(U_a - m_a) q⁻¹ (U_b - m_b)`, `m = ∫(U/q)/∫(1/q)`. -/
def QB (a b : L2) : ℝ := Q (wq K r) a b - ((starRingEnd ℂ) (Gw K r a) * Gw K r b).re / Zw K r

lemma QB_add_right (a b b' : L2) : QB K r a (b + b') = QB K r a b + QB K r a b' := by
  unfold QB
  rw [Q_add_right (continuous_wq K r) (wq_abs_le K r), Gw_add, mul_add, Complex.add_re, add_div]
  ring

lemma QB_smul_right (t : ℝ) (a b : L2) : QB K r a (t • b) = t * QB K r a b := by
  unfold QB
  rw [Q_smul_right, Gw_smul, show (starRingEnd ℂ) (Gw K r a) * ((t : ℂ) * Gw K r b) =
    (t : ℂ) * ((starRingEnd ℂ) (Gw K r a) * Gw K r b) by ring, Complex.re_ofReal_mul]
  ring

lemma QB_comm (a b : L2) : QB K r a b = QB K r b a := by
  unfold QB
  rw [Q_comm]
  congr 2
  rw [← Complex.conj_re]; simp [mul_comm]

lemma QB_add_left (a a' b : L2) : QB K r (a + a') b = QB K r a b + QB K r a' b := by
  rw [QB_comm, QB_add_right, QB_comm K r b a, QB_comm K r b a']

lemma QB_smul_left (t : ℝ) (a b : L2) : QB K r (t • a) b = t * QB K r a b := by
  rw [QB_comm, QB_smul_right, QB_comm]


lemma Zw_eq : Zw K r = (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), 1 / q0LP K r θ := by
  unfold Zw
  rw [haar_integral]
  simp only [wq_coe]

theorem Gw_funL2 {f : ℝ → ℝ} (hf : SPer f) (hf0 : ∫ θ in (0 : ℝ)..(2 * π), f θ = 0) :
    Gw K r (funL2 (-1) hf) =
      (((2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), prim0 f θ / q0LP K r θ : ℝ) : ℂ) := by
  have : Fact (0 < 2 * π) := ⟨by positivity⟩
  unfold Gw
  rw [U_funL2 hf hf0]
  have hae := ContinuousMap.coeFn_toLp (E := ℂ) (p := 2) (μ := haarAddCircle (T := 2 * π)) (𝕜 := ℂ) (circC (sper_prim0 hf hf0))
  have e : ∫ x, (ContinuousMap.toLp (E := ℂ) 2 (haarAddCircle (T := 2 * π)) ℂ (circC (sper_prim0 hf hf0))) x * (wq K r x : ℂ) ∂(haarAddCircle (T := 2 * π)) =
      ((∫ x, circFun (sper_prim0 hf hf0) x * wq K r x ∂(haarAddCircle (T := 2 * π)) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae ?_
    filter_upwards [hae] with x h1
    rw [h1]
    simp [circC]
  rw [e, haar_integral]
  congr 2
  refine intervalIntegral.integral_congr fun θ _ => ?_
  simp only [circFun_coe, wq_coe]
  ring

/-- **(B1)** function-level formula for the BGP form on smooth mean-zero data. -/
theorem QB_funL2 {f g : ℝ → ℝ} (hf : SPer f) (hg : SPer g)
    (hf0 : ∫ θ in (0 : ℝ)..(2 * π), f θ = 0) (hg0 : ∫ θ in (0 : ℝ)..(2 * π), g θ = 0) :
    QB K r (funL2 (-1) hf) (funL2 (-1) hg) =
      (2 * π)⁻¹ * ((∫ θ in (0 : ℝ)..(2 * π), prim0 f θ * prim0 g θ / q0LP K r θ) -
        (∫ θ in (0 : ℝ)..(2 * π), prim0 f θ / q0LP K r θ) *
          (∫ θ in (0 : ℝ)..(2 * π), prim0 g θ / q0LP K r θ) /
            ∫ θ in (0 : ℝ)..(2 * π), 1 / q0LP K r θ) := by
  unfold QB
  rw [Q_funL2 K r hf hg hf0 hg0, Gw_funL2 K r hf hf0, Gw_funL2 K r hg hg0, Zw_eq]
  simp only [Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hpi : (0 : ℝ) < 2 * π := by positivity
  have hW : (0 : ℝ) < ∫ θ in (0 : ℝ)..(2 * π), 1 / q0LP K r θ := by
    have := Zw_pos K r
    rw [Zw_eq] at this
    exact pos_of_mul_pos_right this (by positivity) |> fun h => by simpa using h
  field_simp


lemma integral_U (a : L2) : ∫ x, U a x ∂(haarAddCircle (T := 2 * π)) = 0 := by
  have : Fact (0 < 2 * π) := ⟨by positivity⟩
  have h := fourierBasis_repr (T := 2 * π) (U a) 0
  rw [U, LinearIsometryEquiv.apply_symm_apply] at h
  have h2 : fourierCoeff (⇑(fourierBasis (T := 2 * π)).repr.symm (lpseq a)) 0 = _ := rfl
  unfold fourierCoeff at h
  simp only [neg_zero, fourier_zero, one_smul] at h
  rw [lpseq_apply, cseq_zero] at h
  exact h.symm

lemma var_expand (f : Lp ℂ 2 (haarAddCircle (T := 2 * π))) {v : Circ → ℝ} (hv : Continuous v) {C : ℝ}
    (hC : ∀ x, |v x| ≤ C) (m : ℂ) :
    ∫ x, ‖f x - m‖ ^ 2 * v x ∂(haarAddCircle (T := 2 * π)) =
      (∫ x, ‖f x‖ ^ 2 * v x ∂(haarAddCircle (T := 2 * π))) -
        2 * ((starRingEnd ℂ) m * ∫ x, f x * (v x : ℂ) ∂(haarAddCircle (T := 2 * π))).re +
          ‖m‖ ^ 2 * ∫ x, v x ∂(haarAddCircle (T := 2 * π)) := by
  have : Fact (0 < 2 * π) := ⟨by positivity⟩
  have i1 : Integrable (fun x => ‖f x‖ ^ 2 * v x) (haarAddCircle (T := 2 * π)) :=
    (integrable_norm_sq f).mul_bdd (c := C) hv.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by simpa using hC x)
  have i2 : Integrable (fun x => f x * (v x : ℂ)) (haarAddCircle (T := 2 * π)) := by
    have h := (Lp.memLp f).integrable (by norm_num : (1 : ENNReal) ≤ 2)
    exact h.mul_bdd (c := C) (Complex.continuous_ofReal.comp hv).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by simpa using hC x)
  have i3 : Integrable v (haarAddCircle (T := 2 * π)) :=
    Integrable.of_bound hv.aestronglyMeasurable C (ae_of_all _ fun x => by simpa using hC x)
  have i2' : Integrable (fun x => ((starRingEnd ℂ) m * (f x * (v x : ℂ))).re) (haarAddCircle (T := 2 * π)) :=
    (i2.const_mul _).re
  have e : ∀ x, ‖f x - m‖ ^ 2 * v x = ‖f x‖ ^ 2 * v x -
      2 * ((starRingEnd ℂ) m * (f x * (v x : ℂ))).re + ‖m‖ ^ 2 * v x := fun x => by
    have h1 : ‖f x - m‖ ^ 2 = ‖f x‖ ^ 2 - 2 * ((starRingEnd ℂ) m * f x).re + ‖m‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_sub]
      rw [mul_comm ((starRingEnd ℂ) m), ← Complex.conj_conj (f x), ← map_mul, Complex.conj_re]
      simp [mul_comm]
      ring
    have h2 : ((starRingEnd ℂ) m * (f x * (v x : ℂ))).re = ((starRingEnd ℂ) m * f x).re * v x := by
      rw [← mul_assoc, Complex.re_mul_ofReal]
    rw [h2, h1]; ring
  have i4 : Integrable (fun x => ‖f x‖ ^ 2 * v x - 2 * ((starRingEnd ℂ) m * (f x * (v x : ℂ))).re)
      (haarAddCircle (T := 2 * π)) := i1.sub (i2'.const_mul 2)
  simp_rw [e]
  rw [integral_add i4 (i3.const_mul _), integral_sub i1 (i2'.const_mul 2),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
  have h3 : ∫ x, ((starRingEnd ℂ) m * (f x * (v x : ℂ))).re ∂(haarAddCircle (T := 2 * π)) =
      ((starRingEnd ℂ) m * ∫ x, f x * (v x : ℂ) ∂(haarAddCircle (T := 2 * π))).re := by
    have := integral_re (i2.const_mul ((starRingEnd ℂ) m))
    simp only [RCLike.re_to_complex] at this
    rw [this, MeasureTheory.integral_const_mul]
  rw [h3]


lemma QB_self_eq (a : L2) :
    QB K r a a = ∫ x, ‖U a x - Gw K r a / (Zw K r : ℂ)‖ ^ 2 * wq K r x
      ∂(haarAddCircle (T := 2 * π)) := by
  have hZ := Zw_pos K r
  rw [var_expand (U a) (continuous_wq K r) (wq_abs_le K r)]
  have hG : (∫ x, U a x * (wq K r x : ℂ) ∂(haarAddCircle (T := 2 * π))) = Gw K r a := rfl
  rw [hG]
  have hQ := Q_self (continuous_wq K r) (wq_abs_le K r) a
  unfold QB
  rw [hQ]
  have hZ' : (Zw K r : ℂ) ≠ 0 := by exact_mod_cast hZ.ne'
  set g := Gw K r a with hg
  have e1 : (starRingEnd ℂ) (g / (Zw K r : ℂ)) * g = ((‖g‖ ^ 2 / Zw K r : ℝ) : ℂ) := by
    rw [map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div, Complex.conj_mul']
    push_cast; ring
  have e2 : (starRingEnd ℂ) g * g = ((‖g‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.conj_mul']; push_cast; ring
  rw [e1, e2, Complex.ofReal_re, Complex.ofReal_re]
  have : ‖g / (Zw K r : ℂ)‖ ^ 2 = ‖g‖ ^ 2 / Zw K r ^ 2 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hZ, div_pow]
  have h2 : ∫ x, wq K r x ∂(haarAddCircle (T := 2 * π)) = Zw K r := rfl
  rw [this, h2]
  field_simp
  ring


theorem QB_le_Q (a : L2) : QB K r a a ≤ Q (wq K r) a a := by
  unfold QB
  have hZ := Zw_pos K r
  have : 0 ≤ ((starRingEnd ℂ) (Gw K r a) * Gw K r a).re := by
    rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]; positivity
  have := div_nonneg this hZ.le
  linarith

theorem QB_lower (a : L2) :
    2 * (Zvm (2 * K * r) * Real.exp (-|2 * K * r|)) * ‖a‖ ^ 2 ≤ QB K r a a := by
  have : Fact (0 < 2 * π) := ⟨by positivity⟩
  have hZv := Zvm_pos (2 * K * r)
  set c := Zvm (2 * K * r) * Real.exp (-|2 * K * r|) with hc
  have hc0 : 0 ≤ c := by positivity
  set m : ℂ := Gw K r a / (Zw K r : ℂ)
  have h1 := var_expand (U a) (v := fun _ => (1 : ℝ)) continuous_const (C := 1) (fun x => by simp) m
  simp only [mul_one, MeasureTheory.integral_const, probReal_univ, one_smul, Complex.ofReal_one] at h1
  have hU0 := integral_U a
  rw [hU0] at h1
  simp only [mul_zero, Complex.zero_re, sub_zero] at h1
  have hI : Integrable (fun x => ‖U a x - m‖ ^ 2) (haarAddCircle (T := 2 * π)) := by
    have hA := integrable_norm_sq (U a)
    refine Integrable.mono' ((hA.const_mul 2).add (integrable_const (2 * ‖m‖ ^ 2))) ?_ ?_
    · exact (((Lp.stronglyMeasurable (U a)).aestronglyMeasurable.sub aestronglyMeasurable_const).norm).pow 2
    · refine Filter.Eventually.of_forall fun x => ?_
      have := norm_sub_le (U a x) m
      simp only [norm_pow, norm_norm, Pi.add_apply]
      nlinarith [norm_nonneg (U a x), norm_nonneg m, norm_nonneg (U a x - m),
        sq_nonneg (‖U a x‖ - ‖m‖)]
  have hw := hI.mul_bdd (c := Zvm (2 * K * r) * Real.exp |2 * K * r|)
    (continuous_wq K r).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by simpa using wq_abs_le K r x)
  rw [QB_self_eq]
  have hmono := integral_mono (hI.const_mul c) hw (fun x => by
    have := (wq_bounds K r x).1
    simp only
    nlinarith [sq_nonneg ‖U a x - m‖])
  rw [MeasureTheory.integral_const_mul, h1, ← norm_sq_eq_integral, norm_U_sq] at hmono
  have : 0 ≤ c * ‖m‖ ^ 2 := by positivity
  nlinarith


end BGP

/-! ### The form on `Hd P` -/

section HdForm

open SpecForm

variable {P : Params}

/-- **The BGP form** `⟪u,v⟫_{-1,1/q₀}` on `Hd P` (level `-1`; primitive normalised by `∫U/q₀=0`
per class). It is `formH` minus the rank-one terms `(∫U/q₀)(∫V/q₀)/∫(1/q₀)`. -/
def formBGP (K r : ℝ) (u v : Hd P) : ℝ := ∑ k, QB K r (u k) (v k)

lemma formBGP_add_right (K r : ℝ) (u v v' : Hd P) :
    formBGP K r u (v + v') = formBGP K r u v + formBGP K r u v' := by
  unfold formBGP; rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => QB_add_right K r _ _ _

lemma formBGP_smul_right (K r t : ℝ) (u v : Hd P) :
    formBGP K r u (t • v) = t * formBGP K r u v := by
  unfold formBGP; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => QB_smul_right K r t _ _

lemma formBGP_comm (K r : ℝ) (u v : Hd P) : formBGP K r u v = formBGP K r v u :=
  Finset.sum_congr rfl fun _ _ => QB_comm K r _ _

lemma formBGP_add_left (K r : ℝ) (u u' v : Hd P) :
    formBGP K r (u + u') v = formBGP K r u v + formBGP K r u' v := by
  rw [formBGP_comm, formBGP_add_right, formBGP_comm K r v u, formBGP_comm K r v u']

lemma formBGP_smul_left (K r t : ℝ) (u v : Hd P) :
    formBGP K r (t • u) v = t * formBGP K r u v := by
  rw [formBGP_comm, formBGP_smul_right, formBGP_comm]

lemma formBGP_sub_right (K r : ℝ) (u v v' : Hd P) :
    formBGP K r u (v - v') = formBGP K r u v - formBGP K r u v' := by
  have := formBGP_add_right K r u v ((-1 : ℝ) • v')
  rw [formBGP_smul_right] at this
  rw [sub_eq_add_neg, show -v' = (-1 : ℝ) • v' by simp, this]; ring

/-- **Equivalence** with the `Hd` norm, with the constants of `formH_equiv`. -/
theorem formBGP_equiv (K r : ℝ) (u : Hd P) :
    (2 * (Zvm (2 * K * r) * Real.exp (-|2 * K * r|))) * ‖u‖ ^ 2 ≤ formBGP K r u u ∧
      formBGP K r u u ≤ (2 * (Zvm (2 * K * r) * Real.exp |2 * K * r|)) * ‖u‖ ^ 2 := by
  have hZ := Zvm_pos (2 * K * r)
  have hc : 0 ≤ Zvm (2 * K * r) * Real.exp (-|2 * K * r|) := by positivity
  have hk := fun k => Q_self_le (continuous_wq K r) hc (fun x => (wq_bounds K r x).1)
    (fun x => (wq_bounds K r x).2) (u k)
  rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum, Finset.mul_sum]
  constructor
  · refine Finset.sum_le_sum fun k _ => ?_
    have := QB_lower K r (u k); linarith
  · refine Finset.sum_le_sum fun k _ => ?_
    have := (hk k).2; have := QB_le_Q K r (u k); linarith

theorem formBGP_nonneg (K r : ℝ) (u : Hd P) : 0 ≤ formBGP K r u u := by
  have hZ := Zvm_pos (2 * K * r)
  have := (formBGP_equiv K r u).1
  have h2 : 0 ≤ (2 * (Zvm (2 * K * r) * Real.exp (-|2 * K * r|))) * ‖u‖ ^ 2 := by positivity
  linarith

end HdForm


/-! ### Function level: the primitive normalised by `∫ U/q = 0` and the IBP identity (B2) -/

section Func

variable (K r : ℝ)

/-- The weight `1/q₀`. -/
def Wf (θ : ℝ) : ℝ := 1 / q0LP K r θ

lemma Wf_eq (θ : ℝ) : Wf K r θ = Zvm (2 * K * r) * Real.exp (-(2 * K * r * Real.cos θ)) :=
  SpecForm.inv_q0LP K r θ

lemma sper_Wf : SPer (Wf K r) := by
  have e : Wf K r = fun θ => Zvm (2 * K * r) * Real.exp (-(2 * K * r * Real.cos θ)) := funext (Wf_eq K r)
  rw [e]
  refine ⟨fun n => ?_, fun x => by simp [Real.cos_add_two_pi]⟩
  exact contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul Real.contDiff_cos).neg)

lemma Wf_pos (θ : ℝ) : 0 < Wf K r θ := by
  rw [Wf_eq]; have := Zvm_pos (2 * K * r); positivity

lemma q_mul_Wf (θ : ℝ) : q0LP K r θ * Wf K r θ = 1 := by
  have := (q0LP_pos K r θ).ne'
  unfold Wf; field_simp

lemma deriv_Wf (θ : ℝ) : _root_.deriv (Wf K r) θ = 2 * K * r * Real.sin θ * Wf K r θ := by
  have h0 := ((Real.hasDerivAt_cos θ).const_mul (2 * K * r)).neg
  have h : HasDerivAt (fun θ => Zvm (2 * K * r) * Real.exp (-(2 * K * r * Real.cos θ)))
      (Zvm (2 * K * r) * (Real.exp (-(2 * K * r * Real.cos θ)) * (-(2 * K * r * -Real.sin θ)))) θ :=
    (h0.exp).const_mul (Zvm (2 * K * r))
  have e : Wf K r = fun θ => Zvm (2 * K * r) * Real.exp (-(2 * K * r * Real.cos θ)) := funext (Wf_eq K r)
  rw [e, h.deriv]; ring

/-- `∫ 1/q₀`. -/
def Wt : ℝ := ∫ θ in (0 : ℝ)..(2 * π), Wf K r θ

lemma Wt_pos : 0 < Wt K r :=
  intervalIntegral.intervalIntegral_pos_of_pos ((sper_Wf K r).cont.intervalIntegrable _ _)
    (fun θ => Wf_pos K r θ) (by positivity)

/-- The BGP primitive of `f`: `∫ bp f / q₀ = 0`. -/
def bp (f : ℝ → ℝ) (θ : ℝ) : ℝ :=
  prim0 f θ - (∫ t in (0 : ℝ)..(2 * π), prim0 f t * Wf K r t) / Wt K r

lemma sper_bp {f : ℝ → ℝ} (hf : SPer f) (h0 : ∫ θ in (0 : ℝ)..(2 * π), f θ = 0) :
    SPer (bp K r f) := (sper_prim0 hf h0).sub (SPer.const _)

lemma deriv_bp {f : ℝ → ℝ} (hf : SPer f) (h0 : ∫ θ in (0 : ℝ)..(2 * π), f θ = 0) :
    _root_.deriv (bp K r f) = f := by
  funext θ
  have h : HasDerivAt (bp K r f) (f θ) θ := by
    have := (hasDerivAt_prim hf.cont θ).sub_const ((2 * π)⁻¹ * ∫ t in (0 : ℝ)..(2 * π), prim f t)
    have h2 := this.sub_const ((∫ t in (0 : ℝ)..(2 * π), prim0 f t * Wf K r t) / Wt K r)
    exact h2
  exact h.deriv

lemma integral_bp {f : ℝ → ℝ} (hf : SPer f) (h0 : ∫ θ in (0 : ℝ)..(2 * π), f θ = 0) :
    ∫ θ in (0 : ℝ)..(2 * π), bp K r f θ * Wf K r θ = 0 := by
  have hc := (sper_prim0 hf h0).cont
  have hw := (sper_Wf K r).cont
  unfold bp
  have : ∀ θ, (prim0 f θ - (∫ t in (0 : ℝ)..(2 * π), prim0 f t * Wf K r t) / Wt K r) * Wf K r θ =
      prim0 f θ * Wf K r θ - ((∫ t in (0 : ℝ)..(2 * π), prim0 f t * Wf K r t) / Wt K r) * Wf K r θ :=
    fun θ => by ring
  simp_rw [this]
  rw [intervalIntegral.integral_sub (f := fun θ => prim0 f θ * Wf K r θ)
    (g := fun θ => ((∫ t in (0 : ℝ)..(2 * π), prim0 f t * Wf K r t) / Wt K r) * Wf K r θ)
    ((hc.mul hw).intervalIntegrable _ _)
    ((continuous_const.mul hw).intervalIntegrable _ _), intervalIntegral.integral_const_mul]
  have hW : ∫ θ in (0 : ℝ)..(2 * π), Wf K r θ = Wt K r := rfl
  rw [hW]
  have := (Wt_pos K r).ne'
  field_simp
  ring


lemma sper_Wmode (Ac Bs : ℝ) : SPer (fun θ => K * (Real.cos θ * Ac + Real.sin θ * Bs)) := by
  refine ⟨fun n => ?_, fun x => by simp [Real.cos_add_two_pi, Real.sin_add_two_pi]⟩
  exact contDiff_const.mul ((Real.contDiff_cos.mul contDiff_const).add (Real.contDiff_sin.mul contDiff_const))

lemma hasDerivAt_Wmode (Ac Bs θ : ℝ) :
    HasDerivAt (fun θ => K * (Real.cos θ * Ac + Real.sin θ * Bs))
      (-K * (Real.sin θ * Ac - Real.cos θ * Bs)) θ := by
  have h := (((Real.hasDerivAt_cos θ).mul_const Ac).add ((Real.hasDerivAt_sin θ).mul_const Bs)).const_mul K
  convert h using 1; ring

/-- **(B2), one class.** IBP identity for the BGP primitive. -/
theorem ibp_class {u : ℝ → ℝ} (hu : SPer u) (hu0 : ∫ θ in (0 : ℝ)..(2 * π), u θ = 0) (Ac Bs : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * π), bp K r u θ *
        ((1 / 2 * _root_.deriv u θ - u θ * (-K * r * Real.sin θ) -
          q0LP K r θ * (-K * (Real.sin θ * Ac - Real.cos θ * Bs))) * Wf K r θ) =
      -(1 / 2) * (∫ θ in (0 : ℝ)..(2 * π), u θ * u θ * Wf K r θ) +
        K * (Ac * (∫ θ in (0 : ℝ)..(2 * π), Real.cos θ * u θ) +
          Bs * ∫ θ in (0 : ℝ)..(2 * π), Real.sin θ * u θ) := by
  have hb := sper_bp K r hu hu0
  have hdb := deriv_bp K r hu hu0
  have hUw : SPer (fun θ => u θ * Wf K r θ) := hu.mul (sper_Wf K r)
  have hW := sper_Wmode K Ac Bs
  have hdU : ∀ θ, _root_.deriv (fun θ => u θ * Wf K r θ) θ =
      _root_.deriv u θ * Wf K r θ + u θ * (2 * K * r * Real.sin θ * Wf K r θ) := fun θ => by
    have : HasDerivAt (fun θ => u θ * Wf K r θ)
        (_root_.deriv u θ * Wf K r θ + u θ * _root_.deriv (Wf K r) θ) θ :=
      (hu.hasDerivAt θ).mul ((sper_Wf K r).hasDerivAt θ)
    rw [this.deriv, deriv_Wf]
  have hdW : ∀ θ, _root_.deriv (fun θ => K * (Real.cos θ * Ac + Real.sin θ * Bs)) θ =
      -K * (Real.sin θ * Ac - Real.cos θ * Bs) := fun θ => (hasDerivAt_Wmode K Ac Bs θ).deriv
  have e : ∀ θ, bp K r u θ * ((1 / 2 * _root_.deriv u θ - u θ * (-K * r * Real.sin θ) -
          q0LP K r θ * (-K * (Real.sin θ * Ac - Real.cos θ * Bs))) * Wf K r θ) =
      1 / 2 * (_root_.deriv (fun θ => u θ * Wf K r θ) θ * bp K r u θ) -
        _root_.deriv (fun θ => K * (Real.cos θ * Ac + Real.sin θ * Bs)) θ * bp K r u θ := fun θ => by
    rw [hdU, hdW]
    have := q_mul_Wf K r θ
    linear_combination (bp K r u θ * (-K * (Real.sin θ * Ac - Real.cos θ * Bs))) * (-this)
  simp_rw [e]
  have c1 : IntervalIntegrable (fun θ => _root_.deriv (fun θ => u θ * Wf K r θ) θ * bp K r u θ)
      MeasureTheory.volume 0 (2 * π) := (hUw.deriv.cont.mul hb.cont).intervalIntegrable _ _
  have c2 : IntervalIntegrable (fun θ => _root_.deriv (fun θ => K * (Real.cos θ * Ac + Real.sin θ * Bs)) θ * bp K r u θ)
      MeasureTheory.volume 0 (2 * π) := (hW.deriv.cont.mul hb.cont).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub (c1.const_mul (1 / 2)) c2, intervalIntegral.integral_const_mul,
    SPer.integral_deriv_mul hUw hb, SPer.integral_deriv_mul hW hb, hdb]
  have i1 : ∫ θ in (0 : ℝ)..(2 * π), u θ * Wf K r θ * u θ = ∫ θ in (0 : ℝ)..(2 * π), u θ * u θ * Wf K r θ :=
    intervalIntegral.integral_congr fun θ _ => by ring
  have i2 : ∫ θ in (0 : ℝ)..(2 * π), K * (Real.cos θ * Ac + Real.sin θ * Bs) * u θ =
      K * (Ac * (∫ θ in (0 : ℝ)..(2 * π), Real.cos θ * u θ) +
        Bs * ∫ θ in (0 : ℝ)..(2 * π), Real.sin θ * u θ) := by
    have hc := SpecKer.sper_cos.cont
    have hs := SpecKer.sper_sin.cont
    have := hu.cont
    rw [← intervalIntegral.integral_const_mul Ac, ← intervalIntegral.integral_const_mul Bs,
      ← intervalIntegral.integral_add, ← intervalIntegral.integral_const_mul]
    · exact intervalIntegral.integral_congr fun θ _ => by ring
    · exact ((continuous_const.mul (hc.mul this)).intervalIntegrable _ _)
    · exact ((continuous_const.mul (hs.mul this)).intervalIntegrable _ _)
  rw [i1, i2]; ring


lemma eq_bp {f : ℝ → ℝ} (hf : SPer f) (h0 : ∫ θ in (0 : ℝ)..(2 * π), f θ = 0) {H : ℝ → ℝ}
    (hH : ∀ θ, HasDerivAt H (f θ) θ) (hint : ∫ θ in (0 : ℝ)..(2 * π), H θ * Wf K r θ = 0) :
    H = bp K r f := by
  have hb := sper_bp K r hf h0
  have hdb := deriv_bp K r hf h0
  have hD : Differentiable ℝ (fun θ => H θ - bp K r f θ) := fun θ =>
    (((hH θ).sub (hb.hasDerivAt θ)).differentiableAt : DifferentiableAt ℝ (fun θ => H θ - bp K r f θ) θ)
  have hD' : ∀ θ, _root_.deriv (fun θ => H θ - bp K r f θ) θ = 0 := fun θ => by
    have : HasDerivAt (fun θ => H θ - bp K r f θ) (f θ - _root_.deriv (bp K r f) θ) θ :=
      (hH θ).sub (hb.hasDerivAt θ)
    rw [this.deriv, hdb]; ring
  have hc : ∀ θ, H θ = bp K r f θ + (H 0 - bp K r f 0) := fun θ => by
    have h := is_const_of_deriv_eq_zero hD hD' θ 0
    have h' : H θ - bp K r f θ = H 0 - bp K r f 0 := h
    linarith
  have hint2 := integral_bp K r hf h0
  have hHc : Continuous H := continuous_iff_continuousAt.2 fun θ => (hH θ).continuousAt
  have e : ∀ θ, H θ * Wf K r θ = bp K r f θ * Wf K r θ + (H 0 - bp K r f 0) * Wf K r θ := fun θ => by
    rw [hc θ]; ring
  simp_rw [e] at hint
  rw [intervalIntegral.integral_add (f := fun θ => bp K r f θ * Wf K r θ)
    (g := fun θ => (H 0 - bp K r f 0) * Wf K r θ) ((hb.cont.mul (sper_Wf K r).cont).intervalIntegrable _ _)
    ((continuous_const.mul (sper_Wf K r).cont).intervalIntegrable _ _), hint2,
    intervalIntegral.integral_const_mul, zero_add] at hint
  have hW : ∫ θ in (0 : ℝ)..(2 * π), Wf K r θ = Wt K r := rfl
  rw [hW] at hint
  have hc0 : H 0 - bp K r f 0 = 0 := by
    rcases mul_eq_zero.1 hint with h | h
    · exact h
    · exact absurd h (Wt_pos K r).ne'
  funext θ; rw [hc θ, hc0, add_zero]


lemma bp_mul_form {f g : ℝ → ℝ} (hf : SPer f) (hg : SPer g)
    (hf0 : ∫ θ in (0 : ℝ)..(2 * π), f θ = 0) (hg0 : ∫ θ in (0 : ℝ)..(2 * π), g θ = 0) :
    ∫ θ in (0 : ℝ)..(2 * π), bp K r f θ * bp K r g θ * Wf K r θ =
      (∫ θ in (0 : ℝ)..(2 * π), prim0 f θ * prim0 g θ / q0LP K r θ) -
        (∫ θ in (0 : ℝ)..(2 * π), prim0 f θ / q0LP K r θ) *
          (∫ θ in (0 : ℝ)..(2 * π), prim0 g θ / q0LP K r θ) /
            ∫ θ in (0 : ℝ)..(2 * π), 1 / q0LP K r θ := by
  have cF := (sper_prim0 hf hf0).cont
  have cG := (sper_prim0 hg hg0).cont
  have cw := (sper_Wf K r).cont
  set a := ∫ t in (0 : ℝ)..(2 * π), prim0 f t * Wf K r t with ha
  set b := ∫ t in (0 : ℝ)..(2 * π), prim0 g t * Wf K r t with hb
  have hWt : Wt K r ≠ 0 := (Wt_pos K r).ne'
  have e : ∀ θ, bp K r f θ * bp K r g θ * Wf K r θ =
      prim0 f θ * prim0 g θ * Wf K r θ - (b / Wt K r) * (prim0 f θ * Wf K r θ)
        - (a / Wt K r) * (prim0 g θ * Wf K r θ) + (a * b / Wt K r ^ 2) * Wf K r θ := fun θ => by
    unfold bp; ring
  simp_rw [e]
  have i1 : IntervalIntegrable (fun θ => prim0 f θ * prim0 g θ * Wf K r θ) MeasureTheory.volume 0 (2 * π) :=
    ((cF.mul cG).mul cw).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun θ => (b / Wt K r) * (prim0 f θ * Wf K r θ)) MeasureTheory.volume 0 (2 * π) :=
    (continuous_const.mul (cF.mul cw)).intervalIntegrable _ _
  have i3 : IntervalIntegrable (fun θ => (a / Wt K r) * (prim0 g θ * Wf K r θ)) MeasureTheory.volume 0 (2 * π) :=
    (continuous_const.mul (cG.mul cw)).intervalIntegrable _ _
  have i4 : IntervalIntegrable (fun θ => (a * b / Wt K r ^ 2) * Wf K r θ) MeasureTheory.volume 0 (2 * π) :=
    (continuous_const.mul cw).intervalIntegrable _ _
  rw [intervalIntegral.integral_add (i1.sub i2 |>.sub i3) i4, intervalIntegral.integral_sub (i1.sub i2) i3,
    intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hW : ∫ θ in (0 : ℝ)..(2 * π), Wf K r θ = Wt K r := rfl
  have h1 : ∫ θ in (0 : ℝ)..(2 * π), prim0 f θ * prim0 g θ * Wf K r θ =
      ∫ θ in (0 : ℝ)..(2 * π), prim0 f θ * prim0 g θ / q0LP K r θ :=
    intervalIntegral.integral_congr fun θ _ => by simp [Wf, div_eq_mul_inv]
  have h2 : ∀ h : ℝ → ℝ, ∫ θ in (0 : ℝ)..(2 * π), h θ * Wf K r θ =
      ∫ θ in (0 : ℝ)..(2 * π), h θ / q0LP K r θ := fun h =>
    intervalIntegral.integral_congr fun θ _ => by simp [Wf, div_eq_mul_inv]
  have h3 : ∫ θ in (0 : ℝ)..(2 * π), 1 / q0LP K r θ = Wt K r := rfl
  rw [hW, h1, h3, ← h2 (prim0 f), ← h2 (prim0 g)]
  rw [← ha, ← hb]
  field_simp
  ring

end Func


/-! ### Vector level -/

section Vec

variable {P : Params}

lemma ofLp_funH_class {s : ℝ} {u : Idx P.d → ℝ → ℝ} (hu : SmoothPer P u) (k : Idx P.d) :
    WithLp.ofLp (funH P s u hu) k = (Real.sqrt (P.lam k)) • funL2 s (hu k) := by
  show ((Real.sqrt (P.lam k) : ℝ) : ℂ) • funL2 s (hu k) = _
  exact (RCLike.real_smul_eq_coe_smul (K := ℂ) _ _).symm

/-- **(B1)** link `formBGP` ↔ function level, via `funH` (`2π`-normalised coefficients). -/
theorem formBGP_funH (K r : ℝ) {u v : Idx P.d → ℝ → ℝ} (hu : SmoothPer P u) (hv : SmoothPer P v) :
    formBGP K r (funH P (-1) u hu) (funH P (-1) v hv) =
      ∑ k, P.lam k * QB K r (funL2 (-1) (hu k)) (funL2 (-1) (hv k)) := by
  unfold formBGP
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [ofLp_funH_class, ofLp_funH_class, QB_smul_left, QB_smul_right, ← mul_assoc,
    Real.mul_self_sqrt (P.lam_pos k).le]


/-- The `δ = 0` stationary profile vector for `x = 2Kr`. -/
abbrev qv0 (P : Params) (r : ℝ) : Idx P.d → ℝ → ℝ := qvec P 0 (2 * P.K * r)

lemma Jstar_qv0 (hr : momC P (qv0 P r) = r) (θ : ℝ) :
    Jstar P (qv0 P r) θ = -P.K * r * Real.sin θ := by
  have hS : momS P (qv0 P r) = 0 := sum_lam_integral_sin_q P 0 (2 * P.K * r)
  rw [Jstar_eq P (fun j => ((smoothPer_qvec (P := P) 0 (2 * P.K * r)) j).cont), hS, hr]; ring

lemma qv0_apply (k : Idx P.d) (θ : ℝ) : qv0 P r k θ = q0LP P.K r θ :=
  q_zero_eq_q0LP P.K r _ θ

/-- The primitive-level function `G` with `G' = L u`. -/
def Gop (hr : momC P (qv0 P r) = r) (u : Idx P.d → ℝ → ℝ) (k : Idx P.d) (θ : ℝ) : ℝ :=
  1 / 2 * _root_.deriv (u k) θ - u k θ * (-P.K * r * Real.sin θ) -
    q0LP P.K r θ * (-P.K * (Real.sin θ * momC P u - Real.cos θ * momS P u))

lemma Gop_spec (hr : momC P (qv0 P r) = r) {u : Idx P.d → ℝ → ℝ} (hu : SmoothPer P u) (k : Idx P.d) :
    SPer (Gop hr u k) ∧ ∀ θ, HasDerivAt (Gop hr u k) (Lop P 0 (qv0 P r) u k θ) θ := by
  have hq := smoothPer_qvec (P := P) 0 (2 * P.K * r)
  have hF1 : SPer (fun t => u k t * (0 * P.ω k + Jstar P (qv0 P r) t)) :=
    (hu k).mul ((SPer.const _).add (SPer.jstar hq))
  have hF2 : SPer (fun t => qv0 P r k t * Jstar P u t) := (hq k).mul (SPer.jstar hu)
  have e : Gop hr u k = fun θ => 1 / 2 * _root_.deriv (u k) θ -
      u k θ * (0 * P.ω k + Jstar P (qv0 P r) θ) - qv0 P r k θ * Jstar P u θ := by
    funext θ
    rw [Jstar_qv0 hr, Jstar_eq P (fun j => (hu j).cont), qv0_apply]
    unfold Gop; ring
  rw [e]
  refine ⟨((hu k).deriv.const_mul (1 / 2)).sub hF1 |>.sub hF2, fun θ => ?_⟩
  exact ((((hu k).deriv.hasDerivAt θ).const_mul (1 / 2)).sub (hF1.hasDerivAt θ)).sub (hF2.hasDerivAt θ)


theorem QB_Lop_class (hr : momC P (qv0 P r) = r) {u : Idx P.d → ℝ → ℝ} (hu : SmoothPer P u)
    (hLu : SmoothPer P (Lop P 0 (qv0 P r) u))
    (hmean : ∀ k, ∫ θ in (0 : ℝ)..(2 * π), u k θ = 0) (k : Idx P.d) :
    ∫ θ in (0 : ℝ)..(2 * π), (Lop P 0 (qv0 P r) u k θ) = 0 ∧
    QB P.K r (funL2 (-1) (hu k)) (funL2 (-1) (hLu k)) =
      (2 * π)⁻¹ * (-(1 / 2) * (∫ θ in (0 : ℝ)..(2 * π), u k θ * u k θ * Wf P.K r θ) +
        P.K * (momC P u * (∫ θ in (0 : ℝ)..(2 * π), Real.cos θ * u k θ) +
          momS P u * ∫ θ in (0 : ℝ)..(2 * π), Real.sin θ * u k θ)) := by
  obtain ⟨hGs, hGd⟩ := Gop_spec hr hu k
  have hL0 : ∫ θ in (0 : ℝ)..(2 * π), (Lop P 0 (qv0 P r) u k θ) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := Gop hr u k) (fun x _ => hGd x)
      ((hLu k).cont.intervalIntegrable _ _)]
    have := hGs.per 0
    rw [zero_add] at this
    rw [this, sub_self]
  refine ⟨hL0, ?_⟩
  set g0 := (∫ θ in (0 : ℝ)..(2 * π), Gop hr u k θ * Wf P.K r θ) / Wt P.K r with hg0
  have hcw := (sper_Wf P.K r).cont
  have hint : ∫ θ in (0 : ℝ)..(2 * π), (Gop hr u k θ - g0) * Wf P.K r θ = 0 := by
    have e : ∀ θ, (Gop hr u k θ - g0) * Wf P.K r θ = Gop hr u k θ * Wf P.K r θ - g0 * Wf P.K r θ :=
      fun θ => by ring
    simp_rw [e]
    rw [intervalIntegral.integral_sub (f := fun θ => Gop hr u k θ * Wf P.K r θ)
      (g := fun θ => g0 * Wf P.K r θ) (hGs.cont.mul hcw |>.intervalIntegrable _ _)
      ((continuous_const.mul hcw).intervalIntegrable _ _), intervalIntegral.integral_const_mul]
    have hW : ∫ θ in (0 : ℝ)..(2 * π), Wf P.K r θ = Wt P.K r := rfl
    rw [hW, hg0]
    have := (Wt_pos P.K r).ne'
    field_simp; ring
  have hbp := eq_bp P.K r (hLu k) hL0 (H := fun θ => Gop hr u k θ - g0)
    (fun θ => (hGd θ).sub_const g0) hint
  rw [QB_funL2 P.K r (hu k) (hLu k) (hmean k) hL0, ← bp_mul_form P.K r (hu k) (hLu k) (hmean k) hL0,
    ← hbp]
  congr 1
  have hb := sper_bp P.K r (hu k) (hmean k)
  have e : ∀ θ, bp P.K r (u k) θ * (Gop hr u k θ - g0) * Wf P.K r θ =
      bp P.K r (u k) θ * (Gop hr u k θ * Wf P.K r θ) - g0 * (bp P.K r (u k) θ * Wf P.K r θ) :=
    fun θ => by ring
  simp_rw [e]
  rw [intervalIntegral.integral_sub (f := fun θ => bp P.K r (u k) θ * (Gop hr u k θ * Wf P.K r θ))
    (g := fun θ => g0 * (bp P.K r (u k) θ * Wf P.K r θ))
    ((hb.cont.mul (hGs.cont.mul hcw)).intervalIntegrable _ _)
    ((continuous_const.mul (hb.cont.mul hcw)).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, integral_bp P.K r (hu k) (hmean k), mul_zero, sub_zero]
  exact ibp_class P.K r (hu k) (hmean k) (momC P u) (momS P u)


/-- The Dirichlet form `D(u) = ½ ∑ₖ λᵏ ∫ (uᵏ)²/q₀ - K ((∑ λᵏ ∫cos uᵏ)² + (∑ λᵏ ∫ sin uᵏ)²)`
(function level; `dθ` over `[0, 2π]`). -/
def Dfun (P : Params) (r : ℝ) (u : Idx P.d → ℝ → ℝ) : ℝ :=
  1 / 2 * (∑ k, P.lam k * ∫ θ in (0 : ℝ)..(2 * π), u k θ * u k θ * Wf P.K r θ) -
    P.K * (momC P u ^ 2 + momS P u ^ 2)

/-- **(B2) IBP identity at `δ = 0`, function data**: `⟪u, L₀ u⟫_{-1,1/q₀} = -(2π)⁻¹ D(u)`
for smooth mean-zero `u`, where `L₀u = funH (-1) (Lop u)`. -/
theorem formBGP_Lop (hr : momC P (qv0 P r) = r) {u : Idx P.d → ℝ → ℝ} (hu : SmoothPer P u)
    (hLu : SmoothPer P (Lop P 0 (qv0 P r) u))
    (hmean : ∀ k, ∫ θ in (0 : ℝ)..(2 * π), u k θ = 0) :
    formBGP P.K r (funH P (-1) u hu) (funH P (-1) (Lop P 0 (qv0 P r) u) hLu) =
      -(2 * π)⁻¹ * Dfun P r u := by
  rw [formBGP_funH]
  have h : ∀ k, P.lam k * QB P.K r (funL2 (-1) (hu k)) (funL2 (-1) (hLu k)) =
      (2 * π)⁻¹ * (-(1 / 2) * (P.lam k * ∫ θ in (0 : ℝ)..(2 * π), u k θ * u k θ * Wf P.K r θ) +
        P.K * (momC P u * (P.lam k * ∫ θ in (0 : ℝ)..(2 * π), Real.cos θ * u k θ) +
          momS P u * (P.lam k * ∫ θ in (0 : ℝ)..(2 * π), Real.sin θ * u k θ))) := fun k => by
    rw [(QB_Lop_class hr hu hLu hmean k).2]; ring
  simp_rw [h]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hC : ∑ k, P.lam k * ∫ θ in (0 : ℝ)..(2 * π), Real.cos θ * u k θ = momC P u := rfl
  have hS : ∑ k, P.lam k * ∫ θ in (0 : ℝ)..(2 * π), Real.sin θ * u k θ = momS P u := rfl
  rw [hC, hS]
  unfold Dfun
  ring


/-- **(B2) at `Hd` level.** For smooth mean-zero `u`, with `L₀ : H¹ → H^{-1}` the operator
`Lop_H 0 1` of the stationary profile `q₀`: `⟪u, L₀ u⟫_{-1,1/q₀} = -(2π)⁻¹ D(u)`. -/
theorem formBGP_Lop_H (hr : momC P (qv0 P r) = r) {u : Idx P.d → ℝ → ℝ} (hu : SmoothPer P u)
    (hmean : ∀ k, ∫ θ in (0 : ℝ)..(2 * π), u k θ = 0) :
    formBGP P.K r (funH P (-1) u hu)
        ((T1.Prof.ofSmooth (smoothPer_qvec (P := P) 0 (2 * P.K * r))).Lop_H 0 1 (funH P 1 u hu)) =
      -(2 * π)⁻¹ * Dfun P r u := by
  have h := T1.Lop_H_funH (smoothPer_qvec (P := P) 0 (2 * P.K * r)) hu hmean 0 1
  rw [show (1 : ℝ) - 2 = -1 by norm_num] at h
  rw [h]
  exact formBGP_Lop hr hu _ hmean

end Vec

end SpecEnergy
end Kuramoto
