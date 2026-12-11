module

public import KuramotoLean.GRR
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic

/-!
# The noise event `A^N` (proof of [LP, Prop. 4.1] from [LP, Lemma 4.3])

Abstract probabilistic consequence of the moment bound for the noise: Garsia–Rodemich–Rumsey
(`KuramotoLean.grr_power`) applied pathwise, Tonelli for `E[B]`, and Markov's inequality.
-/

@[expose] public section

open MeasureTheory Set Filter Topology ENNReal intervalIntegral

noncomputable section

namespace KuramotoLean
namespace NoiseEvent

/-- Lebesgue integral over `[a,b]` of a nonnegative interval-integrable function, as an
`ℝ≥0∞`-valued integral. -/
theorem lintegral_Icc_ofReal {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume a b) (h0 : ∀ t ∈ Icc a b, 0 ≤ g t) :
    ∫⁻ t in Icc a b, ENNReal.ofReal (g t) = ENNReal.ofReal (∫ t in a..b, g t) := by
  rw [integral_of_le hab, setLIntegral_congr Ioc_ae_eq_Icc.symm,
    ofReal_integral_eq_lintegral_ofReal ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hg)]
  exact (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun t ht =>
    h0 t (Ioc_subset_Icc_self ht))

/-- `∫₀ᵀ |t-s|^r dt ≤ 2 T^(r+1)/(r+1)` for `-1 < r` and `0 ≤ s ≤ T`. -/
theorem kernel_int {r T s : ℝ} (hr : -1 < r) (hs : 0 ≤ s) (hsT : s ≤ T) :
    ∫⁻ t in Icc 0 T, ENNReal.ofReal (|t - s| ^ r) ≤
      ENNReal.ofReal (2 * T ^ (r + 1) / (r + 1)) := by
  have hr1 : 0 < r + 1 := by linarith
  have hT : 0 ≤ T := hs.trans hsT
  have iL : IntervalIntegrable (fun t : ℝ => (s - t) ^ r) volume 0 s := by
    simpa using (intervalIntegrable_rpow' hr (a := 0) (b := s)).comp_sub_left s |>.symm
  have iR : IntervalIntegrable (fun t : ℝ => (t - s) ^ r) volume s T := by
    simpa using (intervalIntegrable_rpow' hr (a := 0) (b := T - s)).comp_sub_right s
  have hL : ∫⁻ t in Icc 0 s, ENNReal.ofReal (|t - s| ^ r) =
      ENNReal.ofReal (s ^ (r + 1) / (r + 1)) := by
    rw [setLIntegral_congr_fun measurableSet_Icc (g := fun t => ENNReal.ofReal ((s - t) ^ r))
      (fun t ht => by rw [abs_of_nonpos (by linarith [ht.2]), neg_sub]),
      lintegral_Icc_ofReal hs iL (fun t ht => Real.rpow_nonneg (by linarith [ht.2]) _),
      intervalIntegral.integral_comp_sub_left (fun u : ℝ => u ^ r) s]
    simp [integral_rpow (Or.inl hr), Real.zero_rpow hr1.ne']
  have hR : ∫⁻ t in Icc s T, ENNReal.ofReal (|t - s| ^ r) =
      ENNReal.ofReal ((T - s) ^ (r + 1) / (r + 1)) := by
    rw [setLIntegral_congr_fun measurableSet_Icc (g := fun t => ENNReal.ofReal ((t - s) ^ r))
      (fun t ht => by rw [abs_of_nonneg (by linarith [ht.1])]),
      lintegral_Icc_ofReal hsT iR (fun t ht => Real.rpow_nonneg (by linarith [ht.1]) _),
      intervalIntegral.integral_comp_sub_right (fun u : ℝ => u ^ r) s]
    simp [integral_rpow (Or.inl hr), Real.zero_rpow hr1.ne']
  have hsub : Icc 0 T ⊆ Icc 0 s ∪ Icc s T := by
    intro t ht
    rcases le_total t s with h | h
    · exact Or.inl ⟨ht.1, h⟩
    · exact Or.inr ⟨h, ht.2⟩
  calc ∫⁻ t in Icc 0 T, ENNReal.ofReal (|t - s| ^ r)
      ≤ ∫⁻ t in Icc 0 s ∪ Icc s T, ENNReal.ofReal (|t - s| ^ r) := lintegral_mono_set hsub
    _ ≤ (∫⁻ t in Icc 0 s, ENNReal.ofReal (|t - s| ^ r)) + ∫⁻ t in Icc s T, ENNReal.ofReal (|t - s| ^ r) :=
        lintegral_union_le (fun t => ENNReal.ofReal (|t - s| ^ r)) (Icc 0 s) (Icc s T)
    _ = ENNReal.ofReal (s ^ (r + 1) / (r + 1) + (T - s) ^ (r + 1) / (r + 1)) := by
        rw [hL, hR, ENNReal.ofReal_add (by positivity) (by
          have : 0 ≤ T - s := by linarith
          positivity)]
    _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        have h1 : s ^ (r + 1) ≤ T ^ (r + 1) := Real.rpow_le_rpow hs hsT hr1.le
        have h2 : (T - s) ^ (r + 1) ≤ T ^ (r + 1) :=
          Real.rpow_le_rpow (by linarith) (by linarith) hr1.le
        rw [← add_div]
        gcongr
        linarith


/-- Double integral of `|t-s|^r` over `[0,T]²`. -/
theorem double_kernel_int {r T : ℝ} (hr : -1 < r) (hT : 0 ≤ T) :
    ∫⁻ s in Icc 0 T, ∫⁻ t in Icc 0 T, ENNReal.ofReal (|t - s| ^ r) ≤
      ENNReal.ofReal (T * (2 * T ^ (r + 1) / (r + 1))) := by
  calc ∫⁻ s in Icc 0 T, ∫⁻ t in Icc 0 T, ENNReal.ofReal (|t - s| ^ r)
      ≤ ∫⁻ s in Icc 0 T, ENNReal.ofReal (2 * T ^ (r + 1) / (r + 1)) :=
        setLIntegral_mono' measurableSet_Icc fun s hs => kernel_int hr hs.1 hs.2
    _ = ENNReal.ofReal (T * (2 * T ^ (r + 1) / (r + 1))) := by
        rw [setLIntegral_const, Real.volume_Icc, sub_zero, mul_comm,
          ENNReal.ofReal_mul (by
            have : -1 < r := hr
            have h1 : 0 < r + 1 := by linarith
            positivity)]

section Tonelli

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [SFinite μ]

/-- Tonelli for the triple integral `E ∫∫ G`. -/
theorem lintegral_triple_swap (I : Set ℝ) (G : Ω → ℝ → ℝ → ℝ≥0∞)
    (hG : Measurable (fun z : Ω × ℝ × ℝ => G z.1 z.2.1 z.2.2)) :
    ∫⁻ ω, (∫⁻ u in I, ∫⁻ v in I, G ω u v) ∂μ =
      ∫⁻ u in I, ∫⁻ v in I, ∫⁻ ω, G ω u v ∂μ := by
  have h1 : Measurable (Function.uncurry fun (ω : Ω) (u : ℝ) => ∫⁻ v in I, G ω u v) := by
    have : Measurable (fun w : (Ω × ℝ) × ℝ => G w.1.1 w.1.2 w.2) :=
      hG.comp ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
    exact this.lintegral_prod_right'
  rw [lintegral_lintegral_swap (μ := μ) (ν := volume.restrict I) h1.aemeasurable]
  refine lintegral_congr fun u => ?_
  have h2 : Measurable (Function.uncurry fun (ω : Ω) (v : ℝ) => G ω u v) :=
    hG.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  exact lintegral_lintegral_swap (μ := μ) (ν := volume.restrict I) h2.aemeasurable

/-- Measurability of the double integral in the parameter. -/
theorem measurable_double (I : Set ℝ) (G : Ω → ℝ → ℝ → ℝ≥0∞)
    (hG : Measurable (fun z : Ω × ℝ × ℝ => G z.1 z.2.1 z.2.2)) :
    Measurable (fun ω => ∫⁻ u in I, ∫⁻ v in I, G ω u v) := by
  have h1 : Measurable (Function.uncurry fun (ω : Ω) (u : ℝ) => ∫⁻ v in I, G ω u v) := by
    have : Measurable (fun w : (Ω × ℝ) × ℝ => G w.1.1 w.1.2 w.2) :=
      hG.comp ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
    exact this.lintegral_prod_right'
  exact h1.lintegral_prod_right'

end Tonelli


section Main

variable {Ω : Type*} [MeasurableSpace Ω] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- The constant `C'` in `P(sup ‖Z_t‖ ≥ √(T/N) N^ζ) ≤ C' N^(-2mζ)`; it depends only on `m`, `ζ`
and the moment constant `C`, not on `N` or `T`. -/
def noiseConst (m : ℕ) (ζ C : ℝ) : ℝ :=
  GRR.grrConst (2 * (m : ℝ)) ζ * C * (4 / ((m : ℝ) / 4 - 1 - ζ))

/-- Pointwise (in `u ≠ v`) estimate of the expected kernel. -/
theorem expected_kernel_le (μ : Measure Ω) {T : ℝ} (hT : 1 ≤ T) {m : ℕ} {ζ : ℝ} (hζ : 0 < ζ)
    (hm : 4 * (1 + ζ) < m) {K : ℝ} (hK : 0 ≤ K) (Z : ℝ → Ω → E)
    (hmom : ∀ s t : ℝ, 0 ≤ s → s < t → t ≤ T →
      ∫⁻ ω, ENNReal.ofReal (‖Z t ω - Z s ω‖ ^ (2 * m)) ∂μ ≤
        ENNReal.ofReal (K * ((t - s) ^ ((m : ℝ) / 4) + (t - s) ^ m)))
    {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (htT : t ≤ T) :
    ∫⁻ ω, ENNReal.ofReal (‖Z t ω - Z s ω‖ ^ ((2 * m : ℕ) : ℝ) / (t - s) ^ (2 + ζ)) ∂μ ≤
      ENNReal.ofReal (K * (1 + T ^ (((m : ℝ) - 2 - ζ) - ((m : ℝ) / 4 - 2 - ζ))) *
        (t - s) ^ ((m : ℝ) / 4 - 2 - ζ)) := by
  have hd : 0 < t - s := by linarith
  have hdT : t - s ≤ T := by linarith
  set d := t - s with hddef
  have hmr : (4 : ℝ) < m := by nlinarith
  set r1 : ℝ := (m : ℝ) / 4 - 2 - ζ with hr1
  set r2 : ℝ := (m : ℝ) - 2 - ζ with hr2
  have hdq : 0 < d ^ (2 + ζ) := by positivity
  have h1 : ∫⁻ ω, ENNReal.ofReal (‖Z t ω - Z s ω‖ ^ ((2 * m : ℕ) : ℝ) / d ^ (2 + ζ)) ∂μ =
      (∫⁻ ω, ENNReal.ofReal (‖Z t ω - Z s ω‖ ^ (2 * m)) ∂μ) *
        ENNReal.ofReal ((d ^ (2 + ζ))⁻¹) := by
    rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun ω => ?_
    rw [Real.rpow_natCast, div_eq_mul_inv, ENNReal.ofReal_mul (by positivity)]
  rw [h1]
  refine (mul_le_mul_left (hmom s t hs hst htT) _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have e1 : d ^ ((m : ℝ) / 4) * (d ^ (2 + ζ))⁻¹ = d ^ r1 := by
    rw [show r1 = (m : ℝ) / 4 - (2 + ζ) by rw [hr1]; ring, Real.rpow_sub hd]
    exact (div_eq_mul_inv _ _).symm
  have e2 : d ^ m * (d ^ (2 + ζ))⁻¹ = d ^ r2 := by
    rw [show r2 = (m : ℝ) - (2 + ζ) by rw [hr2]; ring, Real.rpow_sub hd, ← Real.rpow_natCast]
    exact (div_eq_mul_inv _ _).symm
  have h3 : d ^ r2 ≤ T ^ (r2 - r1) * d ^ r1 := by
    have : d ^ r2 = d ^ (r2 - r1) * d ^ r1 := by rw [← Real.rpow_add hd]; ring_nf
    rw [this]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact Real.rpow_le_rpow hd.le hdT (by rw [hr1, hr2]; linarith)
  calc K * (d ^ ((m : ℝ) / 4) + d ^ m) * (d ^ (2 + ζ))⁻¹
      = K * (d ^ r1 + d ^ r2) := by rw [mul_assoc, add_mul, e1, e2]
    _ ≤ K * (d ^ r1 + T ^ (r2 - r1) * d ^ r1) := by gcongr
    _ = _ := by ring


/-- **Proof of [LP, Prop. 4.1] from [LP, Lemma 4.3], one block.**  Let `Z` have continuous paths
on `[0,T]`, `T ≥ 1`, `Z 0 = 0`, and satisfy the moment bound of [LP, Lemma 4.3] with `ε = 1/8`
(so the exponent `m (1/2 - 2ε)` is `m/4`):
`E ‖Z_t - Z_s‖^(2m) ≤ (C/N^m) ((t-s)^(m/4) + (t-s)^m)`.  If `m > 4 (1 + ζ)`, then
`P(∃ t ∈ [0,T], ‖Z_t‖ ≥ √(T/N) N^ζ) ≤ C' N^(-2mζ)` with `C' = noiseConst m ζ C`.
(`μ` of the possibly non-measurable event is the outer measure.) -/
theorem prob_noise_le (μ : Measure Ω) [SFinite μ] {T : ℝ} (hT : 1 ≤ T) {m : ℕ} {ζ : ℝ}
    (hζ : 0 < ζ) (hm : 4 * (1 + ζ) < m) {C : ℝ} (hC : 0 ≤ C) {N : ℝ} (hN : 0 < N)
    (Z : ℝ → Ω → E) (hZm : ∀ t, Measurable (Z t))
    (hZc : ∀ ω, ContinuousOn (fun t => Z t ω) (Icc 0 T)) (hZ0 : ∀ ω, Z 0 ω = 0)
    (hmom : ∀ s t : ℝ, 0 ≤ s → s < t → t ≤ T →
      ∫⁻ ω, ENNReal.ofReal (‖Z t ω - Z s ω‖ ^ (2 * m)) ∂μ ≤
        ENNReal.ofReal (C / N ^ m * ((t - s) ^ ((m : ℝ) / 4) + (t - s) ^ m))) :
    μ {ω | ∃ t ∈ Icc (0 : ℝ) T, Real.sqrt (T / N) * N ^ ζ ≤ ‖Z t ω‖} ≤
      ENNReal.ofReal (noiseConst m ζ C * N ^ (-(2 * (m : ℝ) * ζ))) := by
  have hT0 : 0 < T := by linarith
  have hmr : (4 : ℝ) < m := by nlinarith
  have hm1 : 1 ≤ m := by exact_mod_cast (by linarith : (1 : ℝ) ≤ m)
  set p : ℝ := ((2 * m : ℕ) : ℝ) with hpdef
  have hp : 1 < p := by
    rw [hpdef]; exact_mod_cast (by omega : 1 < 2 * m)
  have hp0 : 0 < p := by linarith
  set K : ℝ := C / N ^ m with hKdef
  have hK : 0 ≤ K := by positivity
  set r1 : ℝ := (m : ℝ) / 4 - 2 - ζ with hr1
  set r2 : ℝ := (m : ℝ) - 2 - ζ with hr2
  have hr1' : 0 < r1 + 1 := by rw [hr1]; linarith
  -- extension of `Z` to all of `ℝ`
  set pr : ℝ → ℝ := fun x => max 0 (min x T) with hpr
  have hprc : Continuous pr := by fun_prop
  have hprm : ∀ x, pr x ∈ Icc (0 : ℝ) T := fun x => ⟨le_max_left _ _, max_le hT0.le (min_le_right _ _)⟩
  have hpri : ∀ x ∈ Icc (0 : ℝ) T, pr x = x := fun x hx => by
    simp only [hpr]; rw [min_eq_left hx.2, max_eq_right hx.1]
  set Zt : ℝ → Ω → E := fun t ω => Z (pr t) ω with hZt
  have hZtc : ∀ ω, Continuous (fun t => Zt t ω) := fun ω =>
    (hZc ω).comp_continuous hprc hprm
  have hZtm : Measurable (fun z : ℝ × Ω => Zt z.1 z.2) :=
    measurable_uncurry_of_continuous_of_measurable (u := Zt) hZtc (fun t => hZm _)
  set F : Ω → ℝ → ℝ → ℝ≥0∞ := fun ω u v =>
    ENNReal.ofReal (‖Zt v ω - Zt u ω‖ ^ p / |v - u| ^ (2 + ζ)) with hF
  have hFm : Measurable (fun z : Ω × ℝ × ℝ => F z.1 z.2.1 z.2.2) := by
    have h1 : Measurable (fun z : Ω × ℝ × ℝ => Zt z.2.2 z.1) :=
      hZtm.comp (measurable_snd.comp measurable_snd |>.prodMk measurable_fst)
    have h2 : Measurable (fun z : Ω × ℝ × ℝ => Zt z.2.1 z.1) :=
      hZtm.comp ((measurable_fst.comp measurable_snd).prodMk measurable_fst)
    have h3 : Measurable (fun z : Ω × ℝ × ℝ => |z.2.2 - z.2.1|) :=
      continuous_abs.measurable.comp
        ((measurable_snd.comp measurable_snd).sub (measurable_fst.comp measurable_snd))
    exact ((((h1.sub h2).norm.pow_const p).div (h3.pow_const _))).ennreal_ofReal
  set B : Ω → ℝ≥0∞ := fun ω => ∫⁻ u in Icc 0 T, ∫⁻ v in Icc 0 T, F ω u v with hB
  have hBm : Measurable B := measurable_double _ F hFm
  -- expectation of `B`
  have hpt : ∀ u ∈ Icc (0 : ℝ) T, ∀ v ∈ Icc (0 : ℝ) T, ∫⁻ ω, F ω u v ∂μ ≤
      ENNReal.ofReal (K * (1 + T ^ (r2 - r1)) * |v - u| ^ r1) := by
    intro u hu v hv
    rcases lt_trichotomy u v with h | rfl | h
    · have := expected_kernel_le μ hT hζ hm hK Z hmom hu.1 h hv.2
      have e : ∀ ω, F ω u v = ENNReal.ofReal (‖Z v ω - Z u ω‖ ^ p / (v - u) ^ (2 + ζ)) := by
        intro ω
        simp only [hF, hZt, hpri u hu, hpri v hv, abs_of_pos (sub_pos.2 h)]
      simp_rw [e]
      rw [abs_of_pos (sub_pos.2 h)]
      exact this
    · simp [hF, Real.zero_rpow hp0.ne']
    · have := expected_kernel_le μ hT hζ hm hK Z hmom hv.1 h hu.2
      have e : ∀ ω, F ω u v = ENNReal.ofReal (‖Z u ω - Z v ω‖ ^ p / (u - v) ^ (2 + ζ)) := by
        intro ω
        simp only [hF, hZt, hpri u hu, hpri v hv, abs_sub_comm v u, abs_of_pos (sub_pos.2 h),
          norm_sub_rev (Z v ω)]
      simp_rw [e]
      rw [abs_sub_comm v u, abs_of_pos (sub_pos.2 h)]
      exact this
  have hEB0 : ∫⁻ ω, B ω ∂μ ≤ ENNReal.ofReal (K * (1 + T ^ (r2 - r1)) *
      (T * (2 * T ^ (r1 + 1) / (r1 + 1)))) := by
    have hK' : 0 ≤ K * (1 + T ^ (r2 - r1)) := by positivity
    calc ∫⁻ ω, B ω ∂μ = ∫⁻ u in Icc 0 T, ∫⁻ v in Icc 0 T, ∫⁻ ω, F ω u v ∂μ :=
          lintegral_triple_swap μ _ F hFm
      _ ≤ ∫⁻ u in Icc 0 T, ∫⁻ v in Icc 0 T,
            ENNReal.ofReal (K * (1 + T ^ (r2 - r1)) * |v - u| ^ r1) :=
          setLIntegral_mono' measurableSet_Icc fun u hu =>
            setLIntegral_mono' measurableSet_Icc fun v hv => hpt u hu v hv
      _ = ENNReal.ofReal (K * (1 + T ^ (r2 - r1))) *
            ∫⁻ u in Icc 0 T, ∫⁻ v in Icc 0 T, ENNReal.ofReal (|v - u| ^ r1) := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_congr fun u => ?_
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_congr fun v => ?_
          rw [ENNReal.ofReal_mul hK']
      _ ≤ ENNReal.ofReal (K * (1 + T ^ (r2 - r1))) *
            ENNReal.ofReal (T * (2 * T ^ (r1 + 1) / (r1 + 1))) :=
          mul_le_mul_right (double_kernel_int (by linarith) hT0.le) _
      _ = _ := by rw [ENNReal.ofReal_mul hK']
  have hW : 0 < r1 + 1 := hr1'
  have hEB : ∫⁻ ω, B ω ∂μ ≤ ENNReal.ofReal (K * T ^ ((m : ℝ) - ζ) * (4 / (r1 + 1))) := by
    refine hEB0.trans (ENNReal.ofReal_le_ofReal ?_)
    have hA : T * T ^ (r1 + 1) = T ^ (r1 + 2) := by
      rw [show r1 + 2 = 1 + (r1 + 1) by ring, Real.rpow_add hT0 1 (r1 + 1), Real.rpow_one]
    have hX : 1 ≤ T ^ (r2 - r1) := Real.one_le_rpow hT (by rw [hr1, hr2]; linarith)
    have hAB : T ^ (r2 - r1) * T ^ (r1 + 2) = T ^ ((m : ℝ) - ζ) := by
      rw [← Real.rpow_add hT0]; congr 1; rw [hr2]; ring
    have key : K * (1 + T ^ (r2 - r1)) * (T * (2 * T ^ (r1 + 1) / (r1 + 1))) =
        (K * 2 * T ^ (r1 + 2) / (r1 + 1)) * (1 + T ^ (r2 - r1)) := by
      rw [← hA]; ring
    rw [key]
    calc (K * 2 * T ^ (r1 + 2) / (r1 + 1)) * (1 + T ^ (r2 - r1))
        ≤ (K * 2 * T ^ (r1 + 2) / (r1 + 1)) * (2 * T ^ (r2 - r1)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = K * (T ^ (r2 - r1) * T ^ (r1 + 2)) * (4 / (r1 + 1)) := by ring
      _ = _ := by rw [hAB]
  -- Markov
  set lam : ℝ := Real.sqrt (T / N) * N ^ ζ with hlam
  have hlam0 : 0 < lam := by positivity
  have hlamp : 0 < lam ^ p := by positivity
  have hg0 := GRR.grrConst_pos hp hζ
  set c0 : ℝ≥0∞ := ENNReal.ofReal (GRR.grrConst p ζ * T ^ ζ) with hc0
  have hsub : {ω | ∃ t ∈ Icc (0 : ℝ) T, lam ≤ ‖Z t ω‖} ⊆
      {ω | ENNReal.ofReal (lam ^ p) ≤ c0 * B ω} := by
    rintro ω ⟨t, ht, hlt⟩
    have hg := grr_power (φ := fun t => Zt t ω) (T := T) (p := p) (ζ := ζ) hp hζ
      (hZtc ω).continuousOn (s := 0) (t := t) le_rfl ht.1 ht.2
    have e1 : Zt t ω = Z t ω := by simp [hZt, hpri t ht]
    have e0 : Zt 0 ω = 0 := by simp [hZt, hpri 0 ⟨le_rfl, hT0.le⟩, hZ0]
    show ENNReal.ofReal (lam ^ p) ≤ c0 * B ω
    calc ENNReal.ofReal (lam ^ p) ≤ ENNReal.ofReal (‖Z t ω‖ ^ p) :=
          ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hlam0.le hlt hp0.le)
      _ = ENNReal.ofReal (‖Zt t ω - Zt 0 ω‖ ^ p) := by rw [e1, e0, sub_zero]
      _ ≤ _ := hg
      _ ≤ c0 * B ω :=
          mul_le_mul_left (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (by linarith [ht.1]) (by linarith [ht.2]) hζ.le) hg0.le)) _
  have hpm : p = 2 * (m : ℝ) := by rw [hpdef]; push_cast; ring
  have hlp : lam ^ p = (T / N) ^ m * N ^ (2 * (m : ℝ) * ζ) := by
    rw [hpdef, Real.rpow_natCast, hlam, mul_pow, pow_mul, Real.sq_sqrt (by positivity),
      ← Real.rpow_natCast (N ^ ζ), ← Real.rpow_mul hN.le]
    congr 2
    push_cast; ring
  have hTT : T ^ ζ * T ^ ((m : ℝ) - ζ) = T ^ m := by
    rw [← Real.rpow_add hT0]; simp
  have hrw : r1 + 1 = (m : ℝ) / 4 - 1 - ζ := by rw [hr1]; ring
  calc μ {ω | ∃ t ∈ Icc (0 : ℝ) T, lam ≤ ‖Z t ω‖}
      ≤ μ {ω | ENNReal.ofReal (lam ^ p) ≤ c0 * B ω} := measure_mono hsub
    _ ≤ (∫⁻ ω, c0 * B ω ∂μ) / ENNReal.ofReal (lam ^ p) :=
        meas_ge_le_lintegral_div (hBm.const_mul c0).aemeasurable
          (by simpa using hlamp) ENNReal.ofReal_ne_top
    _ = c0 * (∫⁻ ω, B ω ∂μ) / ENNReal.ofReal (lam ^ p) := by
        rw [lintegral_const_mul _ hBm]
    _ ≤ c0 * ENNReal.ofReal (K * T ^ ((m : ℝ) - ζ) * (4 / (r1 + 1))) / ENNReal.ofReal (lam ^ p) := by
        gcongr
    _ = ENNReal.ofReal (GRR.grrConst p ζ * T ^ ζ * (K * T ^ ((m : ℝ) - ζ) * (4 / (r1 + 1))) /
          lam ^ p) := by
        rw [hc0, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_div_of_pos hlamp]
    _ = ENNReal.ofReal (noiseConst m ζ C * N ^ (-(2 * (m : ℝ) * ζ))) := by
        congr 1
        have hTm : (T : ℝ) ^ m ≠ 0 := by positivity
        have hNm : (N : ℝ) ^ m ≠ 0 := by positivity
        have hNz : (N : ℝ) ^ (2 * (m : ℝ) * ζ) ≠ 0 := by positivity
        have hr1ne : r1 + 1 ≠ 0 := hW.ne'
        rw [hlp, Real.rpow_neg hN.le, noiseConst, hpm, hKdef, hrw]
        rw [hrw] at hr1ne
        have : GRR.grrConst (2 * (m : ℝ)) ζ * T ^ ζ * (C / N ^ m * T ^ ((m : ℝ) - ζ) *
            (4 / ((m : ℝ) / 4 - 1 - ζ))) = GRR.grrConst (2 * (m : ℝ)) ζ * (T ^ ζ * T ^ ((m : ℝ) - ζ)) *
            (C / N ^ m * (4 / ((m : ℝ) / 4 - 1 - ζ))) := by ring
        rw [this, hTT, div_pow]
        field_simp

/-- `ofReal (C' N^(-a)) → 0` as `N → ∞` along `ℕ`, for `a > 0`. -/
theorem tendsto_ofReal_rpow_neg {a : ℝ} (ha : 0 < a) (C' : ℝ) :
    Tendsto (fun N : ℕ => ENNReal.ofReal (C' * (N : ℝ) ^ (-a))) atTop (𝓝 0) := by
  have h : Tendsto (fun N : ℕ => C' * (N : ℝ) ^ (-a)) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop ha).comp tendsto_natCast_atTop_atTop).const_mul C'
  simpa using ENNReal.tendsto_ofReal h

/-- **[LP, Prop. 4.1] (abstract form).**  For a family `Z N` of processes satisfying the hypotheses
of `prob_noise_le` with the same constants `T ≥ 1`, `C`, `m`, `ζ` (and `m > 4 (1+ζ)`),
`P(∃ t ∈ [0,T], ‖Z^N_t‖ ≥ √(T/N) N^ζ) → 0`. -/
theorem tendsto_prob_noise (μ : Measure Ω) [SFinite μ] {T : ℝ} (hT : 1 ≤ T) {m : ℕ} {ζ : ℝ}
    (hζ : 0 < ζ) (hm : 4 * (1 + ζ) < m) {C : ℝ} (hC : 0 ≤ C)
    (Z : ℕ → ℝ → Ω → E) (hZm : ∀ N t, Measurable (Z N t))
    (hZc : ∀ N ω, ContinuousOn (fun t => Z N t ω) (Icc 0 T)) (hZ0 : ∀ N ω, Z N 0 ω = 0)
    (hmom : ∀ N : ℕ, 1 ≤ N → ∀ s t : ℝ, 0 ≤ s → s < t → t ≤ T →
      ∫⁻ ω, ENNReal.ofReal (‖Z N t ω - Z N s ω‖ ^ (2 * m)) ∂μ ≤
        ENNReal.ofReal (C / (N : ℝ) ^ m * ((t - s) ^ ((m : ℝ) / 4) + (t - s) ^ m))) :
    Tendsto (fun N : ℕ => μ {ω | ∃ t ∈ Icc (0 : ℝ) T,
      Real.sqrt (T / N) * (N : ℝ) ^ ζ ≤ ‖Z N t ω‖}) atTop (𝓝 0) := by
  have hm0 : 0 < 2 * (m : ℝ) * ζ := by
    have : (0 : ℝ) < m := by linarith
    positivity
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_ofReal_rpow_neg hm0 (noiseConst m ζ C)) (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  exact prob_noise_le μ hT hζ hm hC (by exact_mod_cast hN) (Z N) (hZm N) (hZc N) (hZ0 N)
    (hmom N hN)

/-- **Union over `n ≤ n_f(N)` blocks** (end of the proof of [LP, Prop. 4.1]).  If
`n_f(N) ≤ K₀ √N`, `m > 4(1+ζ)` and `4 m ζ > 1` (so `N^(1/2 - 2mζ) → 0`), then
`P(A^N complement) → 0`, where the complement of `A^N` is the event that for some block
`1 ≤ n ≤ n_f(N)` some `t ∈ [0,T]` has `‖Z^{N,n}_t‖ ≥ √(T/N) N^ζ`.  The bound is
`n_f(N) · C' N^(-2mζ) ≤ K₀ C' N^(1/2 - 2mζ)`. -/
theorem tendsto_prob_noise_union (μ : Measure Ω) [SFinite μ] {T : ℝ} (hT : 1 ≤ T) {m : ℕ}
    {ζ : ℝ} (hζ : 0 < ζ) (hm : 4 * (1 + ζ) < m) (hmζ : 1 < 4 * (m : ℝ) * ζ) {C : ℝ}
    (hC : 0 ≤ C) {K₀ : ℝ} (nf : ℕ → ℕ) (hnf : ∀ N : ℕ, (nf N : ℝ) ≤ K₀ * Real.sqrt N)
    (Z : ℕ → ℕ → ℝ → Ω → E) (hZm : ∀ N n t, Measurable (Z N n t))
    (hZc : ∀ N n ω, ContinuousOn (fun t => Z N n t ω) (Icc 0 T)) (hZ0 : ∀ N n ω, Z N n 0 ω = 0)
    (hmom : ∀ N : ℕ, 1 ≤ N → ∀ n ∈ Finset.Icc 1 (nf N), ∀ s t : ℝ, 0 ≤ s → s < t → t ≤ T →
      ∫⁻ ω, ENNReal.ofReal (‖Z N n t ω - Z N n s ω‖ ^ (2 * m)) ∂μ ≤
        ENNReal.ofReal (C / (N : ℝ) ^ m * ((t - s) ^ ((m : ℝ) / 4) + (t - s) ^ m))) :
    Tendsto (fun N : ℕ => μ {ω | ∃ n ∈ Finset.Icc 1 (nf N), ∃ t ∈ Icc (0 : ℝ) T,
      Real.sqrt (T / N) * (N : ℝ) ^ ζ ≤ ‖Z N n t ω‖}) atTop (𝓝 0) := by
  have ha : 0 < 2 * (m : ℝ) * ζ - 1 / 2 := by linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_ofReal_rpow_neg ha (K₀ * noiseConst m ζ C)) (Eventually.of_forall fun _ => zero_le)
    ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hset : {ω | ∃ n ∈ Finset.Icc 1 (nf N), ∃ t ∈ Icc (0 : ℝ) T,
      Real.sqrt (T / N) * (N : ℝ) ^ ζ ≤ ‖Z N n t ω‖} ⊆
      ⋃ n ∈ Finset.Icc 1 (nf N), {ω | ∃ t ∈ Icc (0 : ℝ) T,
        Real.sqrt (T / N) * (N : ℝ) ^ ζ ≤ ‖Z N n t ω‖} := by
    intro ω ⟨n, hn, ht⟩
    simp only [mem_iUnion]
    exact ⟨n, hn, ht⟩
  have hblock : ∀ n ∈ Finset.Icc 1 (nf N), μ {ω | ∃ t ∈ Icc (0 : ℝ) T,
      Real.sqrt (T / N) * (N : ℝ) ^ ζ ≤ ‖Z N n t ω‖} ≤
      ENNReal.ofReal (noiseConst m ζ C * (N : ℝ) ^ (-(2 * (m : ℝ) * ζ))) := fun n hn =>
    prob_noise_le μ hT hζ hm hC hN0 (Z N n) (hZm N n) (hZc N n) (hZ0 N n) (hmom N hN n hn)
  calc μ _ ≤ μ (⋃ n ∈ Finset.Icc 1 (nf N), {ω | ∃ t ∈ Icc (0 : ℝ) T,
        Real.sqrt (T / N) * (N : ℝ) ^ ζ ≤ ‖Z N n t ω‖}) := measure_mono hset
    _ ≤ ∑ n ∈ Finset.Icc 1 (nf N), μ {ω | ∃ t ∈ Icc (0 : ℝ) T,
        Real.sqrt (T / N) * (N : ℝ) ^ ζ ≤ ‖Z N n t ω‖} := measure_biUnion_finset_le _ _
    _ ≤ ∑ n ∈ Finset.Icc 1 (nf N),
        ENNReal.ofReal (noiseConst m ζ C * (N : ℝ) ^ (-(2 * (m : ℝ) * ζ))) :=
        Finset.sum_le_sum hblock
    _ = (nf N : ℝ≥0∞) * ENNReal.ofReal (noiseConst m ζ C * (N : ℝ) ^ (-(2 * (m : ℝ) * ζ))) := by
        simp
    _ ≤ ENNReal.ofReal (K₀ * Real.sqrt N) *
        ENNReal.ofReal (noiseConst m ζ C * (N : ℝ) ^ (-(2 * (m : ℝ) * ζ))) := by
        gcongr
        rw [← ENNReal.ofReal_natCast]
        exact ENNReal.ofReal_le_ofReal (hnf N)
    _ = ENNReal.ofReal (K₀ * noiseConst m ζ C * (N : ℝ) ^ (-(2 * (m : ℝ) * ζ - 1 / 2))) := by
        rw [← ENNReal.ofReal_mul ((Nat.cast_nonneg _).trans (hnf N)),
          show -(2 * (m : ℝ) * ζ - 1 / 2) = 1 / 2 + -(2 * (m : ℝ) * ζ) by ring,
          Real.rpow_add hN0, ← Real.sqrt_eq_rpow]
        congr 1; ring

end Main

end NoiseEvent
end KuramotoLean
