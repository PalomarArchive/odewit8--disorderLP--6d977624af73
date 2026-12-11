module

public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Garsia–Rodemich–Rumsey (power case)
-/

@[expose] public section

open MeasureTheory Set Filter Topology ENNReal

noncomputable section

namespace KuramotoLean
namespace GRR

/-- Jensen/Hölder in the form `(∫ g)^p ≤ μ(univ)^(p-1) ∫ g^p`. -/
theorem lintegral_rpow_le {α : Type*} [MeasurableSpace α] (μ : Measure α) {g : α → ℝ≥0∞}
    (hg : AEMeasurable g μ) {p : ℝ} (hp : 1 < p) :
    (∫⁻ a, g a ∂μ) ^ p ≤ μ univ ^ (p - 1) * ∫⁻ a, g a ^ p ∂μ := by
  have hpq : p.HolderConjugate (p / (p - 1)) := by
    refine Real.holderConjugate_iff.mpr ⟨hp, ?_⟩
    field_simp
    ring
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq hg (aemeasurable_const (b := (1 : ℝ≥0∞)))
  have hq0 : 0 < p / (p - 1) := by
    have : 0 < p - 1 := by linarith
    positivity
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, one_mul] at h
  have h2 : (∫⁻ a, g a ∂μ) ^ p ≤ ((∫⁻ a, g a ^ p ∂μ) ^ (1 / p) * μ univ ^ (1 / (p / (p - 1)))) ^ p :=
    ENNReal.rpow_le_rpow h (by linarith)
  refine h2.trans (le_of_eq ?_)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
  have : 1 / p * p = 1 := by field_simp
  have h3 : 1 / (p / (p - 1)) * p = p - 1 := by field_simp
  rw [this, h3, ENNReal.rpow_one, mul_comm]


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Average of `f` over `[a, a + ℓ]`. -/
def avg (f : ℝ → E) (a ℓ : ℝ) : E := ℓ⁻¹ • ∫ y in Icc a (a + ℓ), f y

/-- The Gagliardo-type kernel `‖f x - f y‖^p / |x - y|^q` as an extended nonnegative real. -/
def kern (f : ℝ → E) (p q : ℝ) (x y : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (‖f x - f y‖ ^ p / |x - y| ^ q)

/-- The double integral `B` of the kernel over `[s,t]²`. -/
def Bint (f : ℝ → E) (p q s t : ℝ) : ℝ≥0∞ :=
  ∫⁻ y in Icc s t, ∫⁻ x in Icc s t, kern f p q x y

/-- Double-integral identity for averaging over two intervals. -/
theorem double_integral_eq {f : ℝ → E} (hf : Continuous f) {a ℓ a' ℓ' : ℝ} (hℓ : 0 ≤ ℓ)
    (hℓ' : 0 ≤ ℓ') :
    ∫ y in Icc a' (a' + ℓ'), ∫ x in Icc a (a + ℓ), (f x - f y)
      = ℓ' • (∫ x in Icc a (a + ℓ), f x) - ℓ • ∫ y in Icc a' (a' + ℓ'), f y := by
  have hc : ∀ (c : E) (u v : ℝ), IntegrableOn (fun _ => c) (Icc u v) volume := fun c u v =>
    integrableOn_const (by simp [Real.volume_Icc]) (by simp)
  have h1 : ∀ y, ∫ x in Icc a (a + ℓ), (f x - f y)
      = (∫ x in Icc a (a + ℓ), f x) - ℓ • f y := by
    intro y
    rw [integral_sub (hf.integrableOn_Icc) (hc (f y) _ _), setIntegral_const]
    simp [Real.volume_real_Icc, hℓ]
  simp_rw [h1]
  rw [integral_sub (hc (∫ x in Icc a (a + ℓ), f x) _ _) (show IntegrableOn (fun y => ℓ • f y) (Icc a' (a' + ℓ')) volume from (hf.integrableOn_Icc).smul ℓ), setIntegral_const,
    integral_smul]
  simp [Real.volume_real_Icc, hℓ']


/-- Pointwise bound for the kernel on a short interval. -/
theorem enorm_rpow_le_kern {f : ℝ → E} {p q ℓ x y : ℝ} (hq : 0 < q) (hp : 0 < p) (hℓ : 0 < ℓ)
    (hxy : |x - y| ≤ ℓ) :
    ‖f x - f y‖ₑ ^ p ≤ ENNReal.ofReal (ℓ ^ q) * kern f p q x y := by
  rw [kern, ← ENNReal.ofReal_mul (by positivity), ← ofReal_norm_eq_enorm,
    ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]
  apply ENNReal.ofReal_le_ofReal
  rcases eq_or_ne x y with rfl | hne
  · simp [Real.zero_rpow hp.ne']
  · have hd : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hne)
    have : |x - y| ^ q ≤ ℓ ^ q := Real.rpow_le_rpow hd.le hxy hq.le
    rw [← mul_div_assoc, le_div_iff₀ (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_right this (by positivity)

/-- The core one-step estimate, in `ℝ≥0∞`. -/
theorem step_enorm {f : ℝ → E} (hf : Continuous f) {p q : ℝ} (hp : 1 < p) (hq : 0 < q)
    {s t a ℓ a' : ℝ} (hℓ : 0 < ℓ) (hJ : Icc a (a + ℓ) ⊆ Icc s t)
    (hJ' : Icc a' (a' + ℓ / 2) ⊆ Icc a (a + ℓ)) :
    ‖(ℓ / 2) • (∫ x in Icc a (a + ℓ), f x) - ℓ • ∫ y in Icc a' (a' + ℓ / 2), f y‖ₑ ^ p ≤
      ENNReal.ofReal ((ℓ / 2) ^ (p - 1) * ℓ ^ (p - 1) * ℓ ^ q) * Bint f p q s t := by
  have hid := double_integral_eq hf hℓ.le (half_pos hℓ).le (a := a) (a' := a')
  have hp0 : 0 < p := by linarith
  have hGm : Measurable (fun z : ℝ × ℝ => ‖f z.2 - f z.1‖ₑ) :=
    (((hf.comp continuous_snd).sub (hf.comp continuous_fst)).eNorm).measurable
  -- the inner integral
  set k : ℝ → ℝ≥0∞ := fun y => ∫⁻ x in Icc a (a + ℓ), ‖f x - f y‖ₑ with hk
  have hkm : Measurable k := hGm.lintegral_prod_right'
  have hGpm : Measurable (fun z : ℝ × ℝ => ‖f z.2 - f z.1‖ₑ ^ p) := hGm.pow_const p
  have hkpm : Measurable (fun y => ∫⁻ x in Icc a (a + ℓ), ‖f x - f y‖ₑ ^ p) :=
    hGpm.lintegral_prod_right'
  have hvol : ∀ u v : ℝ, (volume.restrict (Icc u v)) univ = ENNReal.ofReal (v - u) := by
    intro u v; simp [Measure.restrict_apply_univ]
  have step1 : ‖(ℓ / 2) • (∫ x in Icc a (a + ℓ), f x) - ℓ • ∫ y in Icc a' (a' + ℓ / 2), f y‖ₑ ≤
      ∫⁻ y in Icc a' (a' + ℓ / 2), k y := by
    rw [← hid]
    exact (eNorm_integral_le_lintegral_eNorm _).trans
      (lintegral_mono fun y => eNorm_integral_le_lintegral_eNorm _)
  have step2 : (∫⁻ y in Icc a' (a' + ℓ / 2), k y) ^ p ≤
      ENNReal.ofReal (ℓ / 2) ^ (p - 1) * ∫⁻ y in Icc a' (a' + ℓ / 2), k y ^ p := by
    have := lintegral_rpow_le (volume.restrict (Icc a' (a' + ℓ / 2))) hkm.aemeasurable hp
    rwa [hvol, show a' + ℓ / 2 - a' = ℓ / 2 by ring] at this
  have step3 : ∀ y ∈ Icc a' (a' + ℓ / 2), k y ^ p ≤ ENNReal.ofReal ℓ ^ (p - 1) *
      (ENNReal.ofReal (ℓ ^ q) * ∫⁻ x in Icc a (a + ℓ), kern f p q x y) := by
    intro y hy
    have h := lintegral_rpow_le (volume.restrict (Icc a (a + ℓ)))
      (g := fun x => ‖f x - f y‖ₑ) (hf.sub continuous_const).eNorm.measurable.aemeasurable hp
    rw [hvol, show a + ℓ - a = ℓ by ring] at h
    refine h.trans (mul_le_mul_right ?_ _)
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_Icc fun x hx => ?_
    refine enorm_rpow_le_kern hq hp0 hℓ ?_
    have h1 := hJ' hy
    rw [mem_Icc] at hx h1
    rw [abs_le]
    constructor <;> linarith [hx.1, hx.2, h1.1, h1.2]
  have step4 : ∫⁻ y in Icc a' (a' + ℓ / 2), k y ^ p ≤ ENNReal.ofReal ℓ ^ (p - 1) *
      (ENNReal.ofReal (ℓ ^ q) * Bint f p q s t) := by
    calc ∫⁻ y in Icc a' (a' + ℓ / 2), k y ^ p
        ≤ ∫⁻ y in Icc a' (a' + ℓ / 2), ENNReal.ofReal ℓ ^ (p - 1) *
          (ENNReal.ofReal (ℓ ^ q) * ∫⁻ x in Icc a (a + ℓ), kern f p q x y) :=
          setLIntegral_mono' measurableSet_Icc step3
      _ = ENNReal.ofReal ℓ ^ (p - 1) * (ENNReal.ofReal (ℓ ^ q) *
          ∫⁻ y in Icc a' (a' + ℓ / 2), ∫⁻ x in Icc a (a + ℓ), kern f p q x y) := by
          rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top),
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ _ := by
          gcongr
          calc ∫⁻ y in Icc a' (a' + ℓ / 2), ∫⁻ x in Icc a (a + ℓ), kern f p q x y
              ≤ ∫⁻ y in Icc a' (a' + ℓ / 2), ∫⁻ x in Icc s t, kern f p q x y :=
                lintegral_mono fun y => lintegral_mono_set hJ
            _ ≤ Bint f p q s t := lintegral_mono_set (hJ'.trans hJ)
  calc _ ≤ (∫⁻ y in Icc a' (a' + ℓ / 2), k y) ^ p := ENNReal.rpow_le_rpow step1 hp0.le
    _ ≤ _ := step2
    _ ≤ ENNReal.ofReal (ℓ / 2) ^ (p - 1) * (ENNReal.ofReal ℓ ^ (p - 1) *
          (ENNReal.ofReal (ℓ ^ q) * Bint f p q s t)) := by gcongr
    _ = _ := by
        have e : ENNReal.ofReal ((ℓ / 2) ^ (p - 1) * ℓ ^ (p - 1) * ℓ ^ q) =
            ENNReal.ofReal (ℓ / 2) ^ (p - 1) * ENNReal.ofReal ℓ ^ (p - 1) *
              ENNReal.ofReal (ℓ ^ q) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_rpow_of_nonneg (by positivity) (by linarith),
            ENNReal.ofReal_rpow_of_nonneg (by positivity) (by linarith)]
        rw [e, mul_assoc, mul_assoc]


/-- The one-step estimate for averages, in real form: if `Bint ≠ ∞` then
`‖avg a ℓ - avg a' (ℓ/2)‖^p ≤ 2 ℓ^(q-2) B`. -/
theorem step_real {f : ℝ → E} (hf : Continuous f) {p q : ℝ} (hp : 1 < p) (hq : 0 < q)
    {s t a ℓ a' : ℝ} (hℓ : 0 < ℓ) (hJ : Icc a (a + ℓ) ⊆ Icc s t)
    (hJ' : Icc a' (a' + ℓ / 2) ⊆ Icc a (a + ℓ)) (hB : Bint f p q s t ≠ ⊤) :
    ‖avg f a ℓ - avg f a' (ℓ / 2)‖ ^ p ≤ 2 * ℓ ^ (q - 2) * (Bint f p q s t).toReal := by
  have hp0 : 0 < p := by linarith
  set b := (Bint f p q s t).toReal with hb
  set v := (ℓ / 2) • (∫ x in Icc a (a + ℓ), f x) - ℓ • ∫ y in Icc a' (a' + ℓ / 2), f y with hv
  have h1 := step_enorm hf hp hq hℓ hJ hJ'
  rw [← ofReal_norm_eq_enorm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le,
    ← ENNReal.ofReal_toReal hB, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
  have hu : avg f a ℓ - avg f a' (ℓ / 2) = (ℓ * (ℓ / 2))⁻¹ • v := by
    rw [hv, avg, avg, smul_sub, smul_smul, smul_smul]
    congr 2 <;> field_simp
  have hm : 0 < ℓ * (ℓ / 2) := by positivity
  rw [hu, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hm),
    Real.mul_rpow (inv_nonneg.mpr hm.le) (norm_nonneg _), Real.inv_rpow hm.le]
  have hmp : (ℓ * (ℓ / 2)) ^ p = (ℓ * (ℓ / 2)) ^ (p - 1) * (ℓ * (ℓ / 2)) := by
    rw [← Real.rpow_add_one hm.ne']; ring_nf
  have h2 : (ℓ / 2) ^ (p - 1) * ℓ ^ (p - 1) = (ℓ * (ℓ / 2)) ^ (p - 1) := by
    rw [← Real.mul_rpow (by positivity) hℓ.le, mul_comm]
  rw [h2] at h1
  have hq2 : ℓ ^ (q - 2) = ℓ ^ q / ℓ ^ 2 := by
    rw [Real.rpow_sub hℓ, Real.rpow_two]
  calc ((ℓ * (ℓ / 2)) ^ p)⁻¹ * ‖v‖ ^ p
      ≤ ((ℓ * (ℓ / 2)) ^ p)⁻¹ * ((ℓ * (ℓ / 2)) ^ (p - 1) * ℓ ^ q * b) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 2 * ℓ ^ (q - 2) * b := by
        rw [hmp, hq2]
        have : (ℓ * (ℓ / 2)) ^ (p - 1) ≠ 0 := by positivity
        field_simp


/-- An average over a short interval containing `x` is close to `f x`. -/
theorem norm_avg_sub_le {f : ℝ → E} (hf : Continuous f) {a ℓ x ε : ℝ} (hℓ : 0 < ℓ)
    (h : ∀ y ∈ Icc a (a + ℓ), ‖f y - f x‖ ≤ ε) : ‖avg f a ℓ - f x‖ ≤ ε := by
  have hc : ∫ y in Icc a (a + ℓ), f x = ℓ • f x := by
    rw [setIntegral_const]; simp [Real.volume_real_Icc, hℓ.le]
  have : avg f a ℓ - f x = ℓ⁻¹ • ∫ y in Icc a (a + ℓ), (f y - f x) := by
    rw [integral_sub hf.integrableOn_Icc (integrableOn_const (C := f x) (by simp) (by simp)), hc,
      smul_sub, smul_smul, inv_mul_cancel₀ hℓ.ne', one_smul, avg]
  rw [this, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hℓ]
  have h2 := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Icc a (a + ℓ))
    (f := fun y => f y - f x) (C := ε) (by simp) h
  simp only [Real.volume_real_Icc, add_sub_cancel_left, max_eq_left hℓ.le] at h2
  calc ℓ⁻¹ * _ ≤ ℓ⁻¹ * (ε * ℓ) := by gcongr
    _ = ε := by field_simp

/-- Averages over shrinking intervals containing `x` converge to `f x`. -/
theorem tendsto_avg {f : ℝ → E} (hf : Continuous f) {L : ℝ} (hL : 0 < L) (a : ℕ → ℝ) (x : ℝ)
    (hx : ∀ n, x ∈ Icc (a n) (a n + L / 2 ^ n)) :
    Tendsto (fun n : ℕ => avg f (a n) (L / 2 ^ n)) atTop (𝓝 (f x)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousAt_iff.mp hf.continuousAt (ε / 2) (by positivity)
  have hlim : Tendsto (fun n : ℕ => L / 2 ^ n) atTop (𝓝 0) := by
    have := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    simpa [div_eq_mul_inv, one_div, inv_pow] using this.const_mul L
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim) δ hδ
  refine ⟨N, fun n hn => ?_⟩
  have hℓ : 0 < L / 2 ^ n := by positivity
  have hd := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_pos hℓ] at hd
  rw [dist_eq_norm]
  refine (norm_avg_sub_le hf hℓ (x := x) (ε := ε / 2) fun y hy => ?_).trans_lt (by linarith)
  have hxn := hx n
  rw [mem_Icc] at hy hxn
  have : dist y x < δ := by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2, hxn.1, hxn.2]
  have := (hδ' this).le
  rwa [dist_eq_norm] at this


/-- Chaining along a nested sequence of dyadically shrinking intervals. -/
theorem dist_avg_le {f : ℝ → E} (hf : Continuous f) {p ζ : ℝ} (hp : 1 < p) (hζ : 0 < ζ)
    {s t L : ℝ} (hL : 0 < L) (a : ℕ → ℝ) (x : ℝ)
    (hJ : ∀ n, Icc (a n) (a n + L / 2 ^ n) ⊆ Icc s t)
    (hnest : ∀ n, Icc (a (n + 1)) (a (n + 1) + L / 2 ^ (n + 1)) ⊆ Icc (a n) (a n + L / 2 ^ n))
    (hx : ∀ n, x ∈ Icc (a n) (a n + L / 2 ^ n)) (hB : Bint f p (2 + ζ) s t ≠ ⊤) :
    ‖avg f (a 0) L - f x‖ ≤ (2 * (Bint f p (2 + ζ) s t).toReal) ^ (1 / p) * L ^ (ζ / p) /
      (1 - ((2 : ℝ) ^ (ζ / p))⁻¹) := by
  have hp0 : 0 < p := by linarith
  set b := (Bint f p (2 + ζ) s t).toReal with hb
  have hb0 : 0 ≤ b := ENNReal.toReal_nonneg
  set r : ℝ := ((2 : ℝ) ^ (ζ / p))⁻¹ with hr
  have h2 : 1 < (2 : ℝ) ^ (ζ / p) := Real.one_lt_rpow (by norm_num) (by positivity)
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := inv_lt_one_of_one_lt₀ h2
  set K : ℝ := (2 * b) ^ (1 / p) * L ^ (ζ / p) with hK
  have hstep : ∀ n : ℕ, dist (avg f (a n) (L / 2 ^ n)) (avg f (a (n + 1)) (L / 2 ^ (n + 1)))
      ≤ K * r ^ n := by
    intro n
    have hℓ : 0 < L / 2 ^ n := by positivity
    have e : L / 2 ^ (n + 1) = L / 2 ^ n / 2 := by rw [pow_succ]; field_simp
    have hn := hnest n
    rw [e] at hn ⊢
    have h := step_real hf hp (by linarith : 0 < 2 + ζ) hℓ (hJ n) hn hB
    rw [add_sub_cancel_left] at h
    rw [dist_eq_norm]
    have h3 : ‖avg f (a n) (L / 2 ^ n) - avg f (a (n + 1)) (L / 2 ^ n / 2)‖ ≤
        (2 * (L / 2 ^ n) ^ ζ * b) ^ (1 / p) := by
      calc _ = (‖avg f (a n) (L / 2 ^ n) - avg f (a (n + 1)) (L / 2 ^ n / 2)‖ ^ p) ^ (1 / p) := by
            rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one]
        _ ≤ _ := Real.rpow_le_rpow (by positivity) h (by positivity)
    refine h3.trans_eq ?_
    have h4 : ((L / 2 ^ n) ^ ζ) ^ (1 / p) = L ^ (ζ / p) * r ^ n := by
      rw [← Real.rpow_mul hℓ.le, mul_one_div, Real.div_rpow hL.le (by positivity), hr,
        inv_pow, div_eq_mul_inv]
      congr 2
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm, Real.rpow_mul (by norm_num),
        Real.rpow_natCast]
    rw [show 2 * (L / 2 ^ n) ^ ζ * b = (2 * b) * (L / 2 ^ n) ^ ζ by ring,
      Real.mul_rpow (by positivity) (by positivity), h4, hK]
    ring
  have hlim := tendsto_avg hf hL a x hx
  have hbound : ∀ N : ℕ, dist (avg f (a 0) (L / 2 ^ 0)) (avg f (a N) (L / 2 ^ N)) ≤
      K / (1 - r) := by
    intro N
    refine (dist_le_range_sum_dist (fun n => avg f (a n) (L / 2 ^ n)) N).trans ?_
    calc ∑ i ∈ Finset.range N, dist (avg f (a i) (L / 2 ^ i)) (avg f (a (i + 1)) (L / 2 ^ (i + 1)))
        ≤ ∑ i ∈ Finset.range N, K * r ^ i := Finset.sum_le_sum fun i _ => hstep i
      _ = K * ∑ i ∈ Finset.range N, r ^ i := by rw [Finset.mul_sum]
      _ ≤ K * (1 - r)⁻¹ := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [← tsum_geometric_of_lt_one hr0.le hr1]
          exact (summable_geometric_of_lt_one hr0.le hr1).sum_le_tsum _ (fun _ _ => by positivity)
      _ = K / (1 - r) := by rw [div_eq_mul_inv]
  have hlim' : Tendsto (fun N : ℕ => dist (avg f (a 0) (L / 2 ^ 0)) (avg f (a N) (L / 2 ^ N)))
      atTop (𝓝 (dist (avg f (a 0) (L / 2 ^ 0)) (f x))) := tendsto_const_nhds.dist hlim
  have := le_of_tendsto hlim' (Eventually.of_forall hbound)
  rw [dist_eq_norm] at this
  simpa using this


/-- The GRR constant `C(p, ζ)`. -/
def grrConst (p ζ : ℝ) : ℝ := 2 * (2 / (1 - ((2 : ℝ) ^ (ζ / p))⁻¹)) ^ p

theorem grrConst_pos {p ζ : ℝ} (hp : 1 < p) (hζ : 0 < ζ) : 0 < grrConst p ζ := by
  have h2 : 1 < (2 : ℝ) ^ (ζ / p) := Real.one_lt_rpow (by norm_num) (by
    have : 0 < p := by linarith
    positivity)
  have : ((2 : ℝ) ^ (ζ / p))⁻¹ < 1 := inv_lt_one_of_one_lt₀ h2
  have h3 : 0 < 1 - ((2 : ℝ) ^ (ζ / p))⁻¹ := by linarith
  unfold grrConst
  positivity

/-- Real-valued GRR for a continuous function on `ℝ`, with finite `B`. -/
theorem grr_real {f : ℝ → E} (hf : Continuous f) {p ζ : ℝ} (hp : 1 < p) (hζ : 0 < ζ)
    {s t : ℝ} (hst : s ≤ t) (hB : Bint f p (2 + ζ) s t ≠ ⊤) :
    ‖f t - f s‖ ^ p ≤ grrConst p ζ * (t - s) ^ ζ * (Bint f p (2 + ζ) s t).toReal := by
  have hp0 : 0 < p := by linarith
  rcases hst.eq_or_lt with rfl | hlt
  · simp [Real.zero_rpow hp0.ne', Real.zero_rpow hζ.ne']
  set L := t - s with hLdef
  have hL : 0 < L := by linarith
  set b := (Bint f p (2 + ζ) s t).toReal with hb
  have hb0 : 0 ≤ b := ENNReal.toReal_nonneg
  have hle : ∀ n : ℕ, L / 2 ^ (n + 1) ≤ L / 2 ^ n := fun n =>
    div_le_div_of_nonneg_left hL.le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  have hle0 : ∀ n : ℕ, L / 2 ^ n ≤ L := fun n => by
    have := hle; calc L / 2 ^ n ≤ L / 2 ^ 0 :=
      div_le_div_of_nonneg_left hL.le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
      _ = L := by simp
  have h1 := dist_avg_le hf hp hζ hL (fun _ => s) s (s := s) (t := t)
    (fun n => by
      intro y hy; rw [mem_Icc] at hy ⊢; have := hle0 n; constructor <;> linarith [hy.1, hy.2])
    (fun n => by
      intro y hy; rw [mem_Icc] at hy ⊢; have := hle n; constructor <;> linarith [hy.1, hy.2])
    (fun n => by rw [mem_Icc]; have : 0 < L / 2 ^ n := by positivity
                 constructor <;> linarith)
    hB
  have h2 := dist_avg_le hf hp hζ hL (fun n => t - L / 2 ^ n) t (s := s) (t := t)
    (fun n => by
      intro y hy; rw [mem_Icc] at hy ⊢; have := hle0 n; constructor <;> linarith [hy.1, hy.2])
    (fun n => by
      intro y hy; rw [mem_Icc] at hy ⊢; have := hle n; constructor <;> linarith [hy.1, hy.2])
    (fun n => by rw [mem_Icc]; have : 0 < L / 2 ^ n := by positivity
                 constructor <;> linarith)
    hB
  simp only [pow_zero, div_one, _root_.sub_sub_cancel] at h2
  have hs : t - L = s := by rw [hLdef]; ring
  rw [hs] at h2
  set K := (2 * b) ^ (1 / p) * L ^ (ζ / p) / (1 - ((2 : ℝ) ^ (ζ / p))⁻¹) with hK
  have h3 : ‖f t - f s‖ ≤ 2 * K := by
    calc ‖f t - f s‖ = ‖(avg f s L - f s) - (avg f s L - f t)‖ := by congr 1; abel
      _ ≤ ‖avg f s L - f s‖ + ‖avg f s L - f t‖ := norm_sub_le _ _
      _ ≤ K + K := add_le_add h1 h2
      _ = 2 * K := by ring
  have hr : 0 < 1 - ((2 : ℝ) ^ (ζ / p))⁻¹ := by
    have h2 : 1 < (2 : ℝ) ^ (ζ / p) := Real.one_lt_rpow (by norm_num) (by positivity)
    have : ((2 : ℝ) ^ (ζ / p))⁻¹ < 1 := inv_lt_one_of_one_lt₀ h2
    linarith
  calc ‖f t - f s‖ ^ p ≤ (2 * K) ^ p := Real.rpow_le_rpow (norm_nonneg _) h3 hp0.le
    _ = grrConst p ζ * L ^ ζ * b := by
      have : 2 * K = (2 / (1 - ((2 : ℝ) ^ (ζ / p))⁻¹)) * ((2 * b) ^ (1 / p) * L ^ (ζ / p)) := by
        rw [hK]; ring
      have hX : ((2 * b) ^ (1 / p)) ^ p = 2 * b := by
        rw [← Real.rpow_mul (by positivity), one_div, inv_mul_cancel₀ hp0.ne', Real.rpow_one]
      have hY : (L ^ (ζ / p)) ^ p = L ^ ζ := by
        rw [← Real.rpow_mul hL.le, div_mul_cancel₀ _ hp0.ne']
      rw [this, Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity), hX, hY, grrConst]
      ring


end GRR

/-- **Garsia–Rodemich–Rumsey inequality, power case** (Stroock–Varadhan, Thm 2.1.3, with
`Ψ(u) = u^p`, `χ(u) = u^((2+ζ)/p)`).  If `φ` is continuous on `[0,T]` and
`B = ∫₀ᵀ∫₀ᵀ ‖φ t - φ s‖^p / |t - s|^(2+ζ) ds dt` then for `0 ≤ s ≤ t ≤ T`,
`‖φ t - φ s‖^p ≤ C(p,ζ) (t - s)^ζ B`, with `C(p,ζ) = GRR.grrConst p ζ`.  The statement is in
`ℝ≥0∞`, so no integrability hypotheses are needed. -/
theorem grr_power {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {φ : ℝ → E} {T p ζ : ℝ} (hp : 1 < p) (hζ : 0 < ζ) (hφ : ContinuousOn φ (Icc 0 T))
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    ENNReal.ofReal (‖φ t - φ s‖ ^ p) ≤ ENNReal.ofReal (GRR.grrConst p ζ * (t - s) ^ ζ) *
      ∫⁻ u in Icc 0 T, ∫⁻ v in Icc 0 T,
        ENNReal.ofReal (‖φ v - φ u‖ ^ p / |v - u| ^ (2 + ζ)) := by
  have hp0 : 0 < p := by linarith
  have hT : 0 ≤ T := hs.trans (hst.trans ht)
  rcases hst.eq_or_lt with rfl | hlt
  · simp [Real.zero_rpow hp0.ne']
  set pr : ℝ → ℝ := fun x => max 0 (min x T) with hpr
  have hprc : Continuous pr := by fun_prop
  have hprm : ∀ x, pr x ∈ Icc (0 : ℝ) T := fun x =>
    ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩
  have hpri : ∀ x ∈ Icc (0 : ℝ) T, pr x = x := fun x hx => by
    simp only [hpr]; rw [min_eq_left hx.2, max_eq_right hx.1]
  set f : ℝ → E := φ ∘ pr with hfdef
  have hf : Continuous f := hφ.comp_continuous hprc hprm
  have hfe : ∀ x ∈ Icc (0 : ℝ) T, f x = φ x := fun x hx => by simp [hfdef, hpri x hx]
  have hBle : GRR.Bint f p (2 + ζ) s t ≤
      ∫⁻ u in Icc 0 T, ∫⁻ v in Icc 0 T, ENNReal.ofReal (‖φ v - φ u‖ ^ p / |v - u| ^ (2 + ζ)) := by
    have hsub : Icc s t ⊆ Icc 0 T := Icc_subset_Icc hs ht
    calc GRR.Bint f p (2 + ζ) s t
        ≤ ∫⁻ y in Icc 0 T, ∫⁻ x in Icc 0 T, GRR.kern f p (2 + ζ) x y := by
          unfold GRR.Bint
          calc _ ≤ ∫⁻ y in Icc s t, ∫⁻ x in Icc 0 T, GRR.kern f p (2 + ζ) x y :=
                lintegral_mono fun y => lintegral_mono_set hsub
            _ ≤ _ := lintegral_mono_set hsub
      _ = _ := by
          refine setLIntegral_congr_fun measurableSet_Icc fun y hy => ?_
          refine setLIntegral_congr_fun measurableSet_Icc fun x hx => ?_
          simp only [GRR.kern, hfe x hx, hfe y hy]
  have hL : 0 < t - s := by linarith
  have hts : t ∈ Icc (0 : ℝ) T := ⟨hs.trans hst, ht⟩
  have hss : s ∈ Icc (0 : ℝ) T := ⟨hs, hst.trans ht⟩
  by_cases hB : GRR.Bint f p (2 + ζ) s t = ⊤
  · have htop : ∫⁻ u in Icc 0 T, ∫⁻ v in Icc 0 T,
        ENNReal.ofReal (‖φ v - φ u‖ ^ p / |v - u| ^ (2 + ζ)) = ⊤ := top_unique (hB ▸ hBle)
    rw [htop, ENNReal.mul_top]
    · exact le_top
    · have := GRR.grrConst_pos hp hζ
      simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]
      positivity
  · have h := GRR.grr_real hf hp hζ hst hB
    rw [hfe t hts, hfe s hss] at h
    calc ENNReal.ofReal (‖φ t - φ s‖ ^ p)
        ≤ ENNReal.ofReal (GRR.grrConst p ζ * (t - s) ^ ζ * (GRR.Bint f p (2 + ζ) s t).toReal) :=
          ENNReal.ofReal_le_ofReal h
      _ = ENNReal.ofReal (GRR.grrConst p ζ * (t - s) ^ ζ) * GRR.Bint f p (2 + ζ) s t := by
          rw [ENNReal.ofReal_mul (by have := GRR.grrConst_pos hp hζ; positivity),
            ENNReal.ofReal_toReal hB]
      _ ≤ _ := by gcongr

end KuramotoLean
