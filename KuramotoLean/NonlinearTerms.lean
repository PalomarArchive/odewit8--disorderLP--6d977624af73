module

public import KuramotoLean.Empirical
public import KuramotoLean.FunEmbed
public import KuramotoLean.LinearLink
public import KuramotoLean.StationaryBranch
public import KuramotoLean.WeakForm

/-!
# The terms `D_N` and `R_N` of the mild equation (block A4)

Luçon–Poquet, arXiv:1505.00497, §2.2 (`eq:nut`, `eq:D`, `eq:R`) and §5 (`eq:bound_D`,
`eq:bound_R_psi_n`).
-/

@[expose] public section

noncomputable section

open Real MeasureTheory intervalIntegral
open scoped ComplexConjugate

namespace Kuramoto

namespace Nonlin

/-! ## Shifts on `ℓ²` -/

/-- Backward shift `(S a)_0 = 0`, `(S a)_{n+1} = a_n`: the mode `m ↦ m + 1`. -/
def shB (a : L2) : L2 :=
  ofMem (fun n => if n = 0 then 0 else a (n - 1)) (by
    refine memℓp_gen ?_
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    refine (summable_nat_add_iff 1).mp ?_
    simpa using summable_norm_sq a)

lemma shB_apply (a : L2) (n : ℕ) : shB a n = if n = 0 then 0 else a (n - 1) := rfl

/-- Forward shift `(S a)_n = a_{n+1}`: the mode `m ↦ m - 1`. -/
def shF (a : L2) : L2 :=
  ofMem (fun n => a (n + 1)) (by
    refine memℓp_gen ?_
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    exact (summable_nat_add_iff 1).mpr (summable_norm_sq a))

lemma shF_apply (a : L2) (n : ℕ) : shF a n = a (n + 1) := rfl

lemma shB_add (a b : L2) : shB (a + b) = shB a + shB b := by
  ext n; by_cases h : n = 0 <;> simp [shB_apply, h]

lemma shB_smul (c : ℂ) (a : L2) : shB (c • a) = c • shB a := by
  ext n; by_cases h : n = 0 <;> simp [shB_apply, h]

lemma shF_add (a b : L2) : shF (a + b) = shF a + shF b := by
  ext n; simp [shF_apply]

lemma shF_smul (c : ℂ) (a : L2) : shF (c • a) = c • shF a := by
  ext n; simp [shF_apply]

lemma norm_shB_le (a : L2) : ‖shB a‖ ≤ ‖a‖ := by
  refine lp.norm_le_of_tsum_le (p := 2) (by norm_num) (norm_nonneg _) ?_
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  have hs : Summable fun n => ‖shB a n‖ ^ 2 := summable_norm_sq _
  rw [hs.tsum_eq_zero_add, norm_sq_eq_tsum a]
  simp [shB_apply]

lemma norm_shF_le (a : L2) : ‖shF a‖ ≤ ‖a‖ := by
  refine lp.norm_le_of_tsum_le (p := 2) (by norm_num) (norm_nonneg _) ?_
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  have hs : Summable fun n => ‖a n‖ ^ 2 := summable_norm_sq _
  rw [norm_sq_eq_tsum a, hs.tsum_eq_zero_add]
  simp only [shF_apply]
  have := sq_nonneg ‖a 0‖
  linarith

/-- Backward shift as a continuous linear map. -/
def shBL : L2 →L[ℂ] L2 :=
  LinearMap.mkContinuous
    { toFun := shB, map_add' := shB_add, map_smul' := shB_smul } 1
    (fun a => by simpa using norm_shB_le a)

/-- Forward shift as a continuous linear map. -/
def shFL : L2 →L[ℂ] L2 :=
  LinearMap.mkContinuous
    { toFun := shF, map_add' := shF_add, map_smul' := shF_smul } 1
    (fun a => by simpa using norm_shF_le a)

@[simp] lemma shBL_apply (a : L2) : shBL a = shB a := rfl
@[simp] lemma shFL_apply (a : L2) : shFL a = shF a := rfl

/-! ## Multiplication by `a cos θ + b sin θ` -/

lemma rpow_le_two_pow {t : ℝ} (ht : 0 < t) (h1 : t ≤ 2) (h2 : t⁻¹ ≤ 2) (s : ℝ) :
    t ^ s ≤ (2 : ℝ) ^ |s| := by
  rcases le_total 0 s with hs | hs
  · calc t ^ s ≤ (2 : ℝ) ^ s := Real.rpow_le_rpow ht.le h1 hs
      _ ≤ (2 : ℝ) ^ |s| :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_abs_self s)
  · have : t ^ s = (t⁻¹) ^ (-s) := by rw [Real.inv_rpow ht.le, Real.rpow_neg ht.le, inv_inv]
    rw [this]
    calc (t⁻¹) ^ (-s) ≤ (2 : ℝ) ^ (-s) := Real.rpow_le_rpow (by positivity) h2 (by linarith)
      _ ≤ (2 : ℝ) ^ |s| :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_abs s)

/-- The weight `((n+1)/n)^s` (and `1` for `n = 0`) turning level-`s` coefficients of the mode
`n` into those of the mode `n + 1`. -/
def wB (s : ℝ) (n : ℕ) : ℝ := (freq n / freq (n - 1)) ^ s

/-- The weight `((n+1)/(n+2))^s`, for the mode `n + 2 → n + 1`. -/
def wF (s : ℝ) (n : ℕ) : ℝ := (freq n / freq (n + 1)) ^ s

lemma wB_bound (s : ℝ) (n : ℕ) : ‖((wB s n : ℝ) : ℂ)‖ ≤ (2 : ℝ) ^ |s| := by
  have h0 := freq_pos n
  have h1 := freq_pos (n - 1)
  have hle : freq n ≤ 2 * freq (n - 1) := by
    unfold freq; rcases n with _ | n <;> simp <;> push_cast <;> linarith
  have hle' : freq (n - 1) ≤ 2 * freq n := by
    unfold freq; rcases n with _ | n <;> simp <;> push_cast <;> linarith
  rw [Complex.norm_real, Real.norm_eq_abs, wB, abs_of_nonneg (by positivity)]
  refine rpow_le_two_pow (by positivity) ?_ ?_ s
  · rw [div_le_iff₀ h1]; linarith
  · rw [inv_div, div_le_iff₀ h0]; linarith

lemma wF_bound (s : ℝ) (n : ℕ) : ‖((wF s n : ℝ) : ℂ)‖ ≤ (2 : ℝ) ^ |s| := by
  have h0 := freq_pos n
  have h1 := freq_pos (n + 1)
  have hle : freq n ≤ 2 * freq (n + 1) := by unfold freq; push_cast; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  have hle' : freq (n + 1) ≤ 2 * freq n := by
    unfold freq; push_cast; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  rw [Complex.norm_real, Real.norm_eq_abs, wF, abs_of_nonneg (by positivity)]
  refine rpow_le_two_pow (by positivity) ?_ ?_ s
  · rw [div_le_iff₀ h1]; linarith
  · rw [inv_div, div_le_iff₀ h0]; linarith

/-- The complex coefficient `c = (a - i b)/2` of `e^{iθ}` in `a cos θ + b sin θ`. -/
def cTrig (a b : ℝ) : ℂ := ⟨a / 2, -b / 2⟩

lemma norm_cTrig_le (a b : ℝ) : ‖cTrig a b‖ ≤ (|a| + |b|) / 2 := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [cTrig, abs_div, abs_neg, abs_two]
  linarith

/-- **Multiplication of a mean-zero real distribution (read at level `s`) by
`a cos θ + b sin θ`, with `c = cTrig a b`**: `a cos θ + b sin θ = c e^{iθ} + c̄ e^{-iθ}`, so the
mode `m` of the product is `c û_{m-1} + c̄ û_{m+1}`, where `û_0 = 0` (mean zero). The mode `0`
of the product is dropped (it is killed by `∂_θ`). On normalised level-`s` coefficients
the two shifts get the bounded weights `wB`, `wF` (`≤ 2^{|s|}`). -/
def mulTrig (s : ℝ) (c : ℂ) : L2 →L[ℂ] L2 :=
  c • (mult (fun n => ((wB s n : ℝ) : ℂ)) _ (wB_bound s)).comp shBL
  + (conj c) • (mult (fun n => ((wF s n : ℝ) : ℂ)) _ (wF_bound s)).comp shFL

lemma mulTrig_apply (s : ℝ) (c : ℂ) (a : L2) (n : ℕ) :
    mulTrig s c a n = c * (((wB s n : ℝ) : ℂ) * (if n = 0 then 0 else a (n - 1)))
      + conj c * (((wF s n : ℝ) : ℂ) * a (n + 1)) := by
  simp only [mulTrig, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, shBL_apply, shFL_apply, lp.coeFn_add, lp.coeFn_smul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, mult_apply, shB_apply, shF_apply]

/-- **Coefficient formula.** In terms of Fourier coefficients (`û_m = coeff s a (m-1)`):
`(c e^{iθ} + c̄ e^{-iθ}) u` has `m`-th coefficient `c û_{m-1} + c̄ û_{m+1}`, with `û_0 = 0`. -/
lemma coeff_mulTrig (s : ℝ) (c : ℂ) (a : L2) (n : ℕ) :
    coeff s (mulTrig s c a) n =
      c * (if n = 0 then 0 else coeff s a (n - 1)) + conj c * coeff s a (n + 1) := by
  have hn := freq_pos n
  have h1 := freq_pos (n - 1)
  have h2 := freq_pos (n + 1)
  have e1 : freq n ^ (-s) * wB s n = freq (n - 1) ^ (-s) := by
    rw [wB, Real.div_rpow hn.le h1.le, Real.rpow_neg hn.le, Real.rpow_neg h1.le]
    field_simp
  have e2 : freq n ^ (-s) * wF s n = freq (n + 1) ^ (-s) := by
    rw [wF, Real.div_rpow hn.le h2.le, Real.rpow_neg hn.le, Real.rpow_neg h2.le]
    field_simp
  rw [coeff, mulTrig_apply]
  by_cases h : n = 0
  · simp only [h, if_true, mul_zero, zero_add]
    have := e2
    simp only [h] at this ⊢
    simp only [coeff]
    rw [← this]; push_cast; ring
  · simp only [h, if_false]
    simp only [coeff]
    rw [← e1, ← e2]; push_cast; ring

lemma norm_mulTrig_le (s : ℝ) (c : ℂ) (a : L2) :
    ‖mulTrig s c a‖ ≤ (2 * ‖c‖ * (2 : ℝ) ^ |s|) * ‖a‖ := by
  have hR : (0 : ℝ) ≤ (2 : ℝ) ^ |s| := by positivity
  have hB : ‖((mult (fun n => ((wB s n : ℝ) : ℂ)) _ (wB_bound s)).comp shBL) a‖
      ≤ (2 : ℝ) ^ |s| * ‖a‖ :=
    (norm_mult_le _ _ (wB_bound s) _).trans (mul_le_mul_of_nonneg_left (norm_shB_le a) hR)
  have hF : ‖((mult (fun n => ((wF s n : ℝ) : ℂ)) _ (wF_bound s)).comp shFL) a‖
      ≤ (2 : ℝ) ^ |s| * ‖a‖ :=
    (norm_mult_le _ _ (wF_bound s) _).trans (mul_le_mul_of_nonneg_left (norm_shF_le a) hR)
  have hc : ‖conj c‖ = ‖c‖ := Complex.norm_conj c
  simp only [mulTrig, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, hc]
  nlinarith [norm_nonneg c, norm_nonneg a, mul_le_mul_of_nonneg_left hB (norm_nonneg c),
    mul_le_mul_of_nonneg_left hF (norm_nonneg c)]

/-! ## Mode-one moments and `J∗` at the coefficient level -/

variable (P : Params)

lemma norm_mapH_le (A : L2 →L[ℂ] L2) (C : ℝ) (hC : 0 ≤ C) (h : ∀ a, ‖A a‖ ≤ C * ‖a‖)
    (u : Hd P) : ‖mapH P A u‖ ≤ C * ‖u‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ => by
    rw [mapH_apply, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (h _) 2

/-- Multiplication by the real trigonometric polynomial `a cos θ + b sin θ` on `Hd P`
(componentwise `mulTrig`), for mean-zero data read at level `s`. -/
def mulTrigH (s a b : ℝ) : Hd P →L[ℂ] Hd P := mapH P (mulTrig s (cTrig a b))

/-- **Bound for the product with `a cos + b sin`:**
`‖(a cos + b sin) u‖_s ≤ 2^{|s|} (|a| + |b|) ‖u‖_s`. -/
lemma norm_mulTrigH_le (s a b : ℝ) (u : Hd P) :
    ‖mulTrigH P s a b u‖ ≤ ((2 : ℝ) ^ |s| * (|a| + |b|)) * ‖u‖ := by
  refine norm_mapH_le P _ _ (by positivity) (fun x => ?_) u
  refine (norm_mulTrig_le s _ x).trans ?_
  have := norm_cTrig_le a b
  have hR : (0 : ℝ) ≤ (2 : ℝ) ^ |s| := by positivity
  have : 2 * ‖cTrig a b‖ * (2 : ℝ) ^ |s| ≤ (2 : ℝ) ^ |s| * (|a| + |b|) := by nlinarith
  exact mul_le_mul_of_nonneg_right this (norm_nonneg _)

/-- The cosine moment `∑ₖ wₖ ∫ cos θ uᵏ` of an element of `Hd P`, from its mode-one coefficients
`û^k_1 = (ofLp u k) 0 / √λᵏ` (level-independent): `∫ cos θ μ = 2π Re μ̂_1`. -/
def momCH (w : Idx P.d → ℝ) (u : Hd P) : ℝ :=
  2 * π * ∑ k, w k / Real.sqrt (P.lam k) * ((WithLp.ofLp u k) 0).re

/-- The sine moment `∑ₖ wₖ ∫ sin θ uᵏ = -2π ∑ wₖ Im û^k_1`. -/
def momSH (w : Idx P.d → ℝ) (u : Hd P) : ℝ :=
  -(2 * π) * ∑ k, w k / Real.sqrt (P.lam k) * ((WithLp.ofLp u k) 0).im

/-- Coefficient of `cos θ` in `J∗u` [LP, (2.13)], by `Jstar_eq`:
`J∗u = -K (sin θ momC - cos θ momS) = K momS cos θ - K momC sin θ`. Here `w` are the weights
of the sum over classes (`λ` for `Jstar`; `λ_N - λ` or `λ_N` in [LP, (2.7)]). -/
def JA (w : Idx P.d → ℝ) (u : Hd P) : ℝ := P.K * momSH P w u

/-- Coefficient of `sin θ` in `J∗u`. -/
def JB (w : Idx P.d → ℝ) (u : Hd P) : ℝ := -P.K * momCH P w u

/-- The weighted convolution `Jw θ = ∑ₖ wₖ (J ∗ vᵏ)(θ)` for functions; `Jw P P.lam = Jstar P`. -/
def Jw (w : Idx P.d → ℝ) (v : Idx P.d → ℝ → ℝ) (θ : ℝ) : ℝ := ∑ k, w k * Jc P.K (v k) θ

lemma Jstar_eq_Jw (v : Idx P.d → ℝ → ℝ) : Jstar P v = Jw P P.lam v := rfl

/-- The constant `|K| · 2π · ∑ₖ (√λᵏ)⁻¹`. -/
def CJ : ℝ := |P.K| * (2 * π) * ∑ k, (Real.sqrt (P.lam k))⁻¹

lemma CJ_nonneg : 0 ≤ CJ P := by
  unfold CJ
  have : ∀ k, 0 ≤ (Real.sqrt (P.lam k))⁻¹ := fun k => by positivity
  positivity

lemma abs_sum_mode_le {w : Idx P.d → ℝ} {M : ℝ} (hw : ∀ k, |w k| ≤ M) (u : Hd P)
    (f : ℂ → ℝ) (hf : ∀ z, |f z| ≤ ‖z‖) :
    |∑ k, w k / Real.sqrt (P.lam k) * f ((WithLp.ofLp u k) 0)| ≤
      M * (∑ k, (Real.sqrt (P.lam k))⁻¹) * ‖u‖ := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ => ?_
  have hl : 0 < Real.sqrt (P.lam k) := Real.sqrt_pos.mpr (P.lam_pos k)
  have h0 : ‖(WithLp.ofLp u k) 0‖ ≤ ‖u‖ :=
    (lp.norm_apply_le_norm (by norm_num) _ _).trans (PiLp.norm_apply_le u k)
  rw [abs_mul, abs_div, abs_of_pos hl]
  have hM : 0 ≤ M := (abs_nonneg _).trans (hw k)
  calc |w k| / Real.sqrt (P.lam k) * |f ((WithLp.ofLp u k) 0)|
      ≤ M / Real.sqrt (P.lam k) * ‖u‖ := by
        gcongr
        · exact hw k
        · exact (hf _).trans h0
    _ = M * (Real.sqrt (P.lam k))⁻¹ * ‖u‖ := by rw [div_eq_mul_inv]

/-- **Bound for `J∗`** (cosine coefficient): `|JA w u| ≤ C_J · M · ‖u‖` for any level, if
`|wₖ| ≤ M`. Only the modes `±1` are involved. -/
lemma abs_JA_le {w : Idx P.d → ℝ} {M : ℝ} (hw : ∀ k, |w k| ≤ M) (u : Hd P) :
    |JA P w u| ≤ CJ P * M * ‖u‖ := by
  have h := abs_sum_mode_le P hw u Complex.im Complex.abs_im_le_norm
  unfold JA momSH CJ
  rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * π)]
  calc |P.K| * (2 * π * |∑ k, w k / Real.sqrt (P.lam k) * ((WithLp.ofLp u k) 0).im|)
      ≤ |P.K| * (2 * π * (M * (∑ k, (Real.sqrt (P.lam k))⁻¹) * ‖u‖)) := by gcongr
    _ = _ := by ring

/-- **Bound for `J∗`** (sine coefficient). -/
lemma abs_JB_le {w : Idx P.d → ℝ} {M : ℝ} (hw : ∀ k, |w k| ≤ M) (u : Hd P) :
    |JB P w u| ≤ CJ P * M * ‖u‖ := by
  have h := abs_sum_mode_le P hw u Complex.re Complex.abs_re_le_norm
  unfold JB momCH CJ
  rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * π)]
  calc |P.K| * (2 * π * |∑ k, w k / Real.sqrt (P.lam k) * ((WithLp.ofLp u k) 0).re|)
      ≤ |P.K| * (2 * π * (M * (∑ k, (Real.sqrt (P.lam k))⁻¹) * ‖u‖)) := by gcongr
    _ = _ := by ring

/-! ## Consistency with the function-level `Jstar` -/

lemma eN_one (θ : ℝ) : eN 1 θ = (cos θ : ℂ) - (sin θ : ℂ) * Complex.I := by
  unfold eN
  rw [show -((1 : ℤ) : ℂ) * Complex.I * (θ : ℂ) = (-(θ : ℂ)) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin]
  ring

lemma fc_one {f : ℝ → ℝ} (hf : Continuous f) :
    fc f 1 = (((2 * π)⁻¹ : ℝ) : ℂ) *
      (((∫ θ in (0 : ℝ)..(2 * π), cos θ * f θ : ℝ) : ℂ) -
        ((∫ θ in (0 : ℝ)..(2 * π), sin θ * f θ : ℝ) : ℂ) * Complex.I) := by
  unfold fc
  congr 1
  have e : ∀ θ : ℝ, (f θ : ℂ) * eN 1 θ =
      ((cos θ * f θ : ℝ) : ℂ) - ((sin θ * f θ : ℝ) : ℂ) * Complex.I := fun θ => by
    rw [eN_one]; push_cast; ring
  simp_rw [e]
  rw [intervalIntegral.integral_sub, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal]
  · exact (Complex.continuous_ofReal.comp (by fun_prop)).intervalIntegrable _ _
  · exact ((Complex.continuous_ofReal.comp (by fun_prop)).mul continuous_const).intervalIntegrable _ _

lemma fc_one_re {f : ℝ → ℝ} (hf : Continuous f) :
    (fc f 1).re = (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), cos θ * f θ := by
  rw [fc_one hf, Complex.re_ofReal_mul]
  simp

lemma fc_one_im {f : ℝ → ℝ} (hf : Continuous f) :
    (fc f 1).im = -((2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), sin θ * f θ) := by
  rw [fc_one hf, Complex.im_ofReal_mul]
  simp

lemma mode_zero_funH {v : Idx P.d → ℝ → ℝ} (hv : SmoothPer P v) (s : ℝ) (k : Idx P.d) :
    (WithLp.ofLp (funH P s v hv) k) 0 = ((Real.sqrt (P.lam k) : ℝ) : ℂ) * fc (v k) 1 := by
  rw [funH_apply hv]
  simp [freq]

/-- **`J∗` at the coefficient level is `J∗` of the function** (`Jstar_eq`): for a smooth vector
`v` and any level `s`, `Jw w v = JA w (funH s v) cos + JB w (funH s v) sin`. -/
theorem Jw_eq_coef (w : Idx P.d → ℝ) {v : Idx P.d → ℝ → ℝ} (hv : SmoothPer P v) (s θ : ℝ) :
    Jw P w v θ = JA P w (funH P s v hv) * cos θ + JB P w (funH P s v hv) * sin θ := by
  have hl : ∀ k, Real.sqrt (P.lam k) ≠ 0 := fun k => (Real.sqrt_pos.mpr (P.lam_pos k)).ne'
  have hre : ∀ k, w k / Real.sqrt (P.lam k) * ((WithLp.ofLp (funH P s v hv) k) 0).re =
      w k * ((2 * π)⁻¹ * ∫ t in (0 : ℝ)..(2 * π), cos t * v k t) := fun k => by
    rw [mode_zero_funH P hv, Complex.re_ofReal_mul, fc_one_re (hv k).cont]
    field_simp [hl k]
  have him : ∀ k, w k / Real.sqrt (P.lam k) * ((WithLp.ofLp (funH P s v hv) k) 0).im =
      -(w k * ((2 * π)⁻¹ * ∫ t in (0 : ℝ)..(2 * π), sin t * v k t)) := fun k => by
    rw [mode_zero_funH P hv, Complex.im_ofReal_mul, fc_one_im (hv k).cont]
    field_simp [hl k]
  unfold Jw JA JB momSH momCH
  simp_rw [hre, him, Jc_eq P.K (hv _).cont]
  have hπ : (2 * π) ≠ 0 := by positivity
  simp only [Finset.mul_sum, Finset.sum_mul, Finset.sum_neg_distrib, mul_neg, neg_mul, neg_neg]
  rw [← sub_eq_add_neg, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  field_simp
  ring

/-! ## The profile times a trigonometric polynomial -/

lemma sper_mul_trig {f : ℝ → ℝ} (hf : SPer f) (a b : ℝ) :
    SPer (fun θ => f θ * (a * cos θ + b * sin θ)) :=
  ⟨fun n => (hf.cd n).mul ((contDiff_const.mul Real.contDiff_cos).add
      (contDiff_const.mul Real.contDiff_sin)),
    fun x => by simp [hf.per x, cos_add_two_pi, sin_add_two_pi]⟩

/-- `q · (a cos θ + b sin θ)` as an element of `Hd` at level `s` (`q` smooth, so `funH`). -/
def qprod (s : ℝ) (qv : Idx P.d → ℝ → ℝ) (hq : SmoothPer P qv) (a b : ℝ) : Hd P :=
  funH P s (fun j θ => qv j θ * (a * cos θ + b * sin θ)) (fun j => sper_mul_trig (hq j) a b)

lemma smoothPer_mul_cos {qv : Idx P.d → ℝ → ℝ} (hq : SmoothPer P qv) :
    SmoothPer P (fun j θ => qv j θ * cos θ) := fun j => by
  simpa using sper_mul_trig (hq j) 1 0

lemma smoothPer_mul_sin {qv : Idx P.d → ℝ → ℝ} (hq : SmoothPer P qv) :
    SmoothPer P (fun j θ => qv j θ * sin θ) := fun j => by
  simpa using sper_mul_trig (hq j) 0 1

/-- The two basic norms controlling `qprod`. -/
def CQ (s : ℝ) (qv : Idx P.d → ℝ → ℝ) (hq : SmoothPer P qv) : ℝ :=
  ‖funH P s (fun j θ => qv j θ * cos θ) (smoothPer_mul_cos P hq)‖ +
    ‖funH P s (fun j θ => qv j θ * sin θ) (smoothPer_mul_sin P hq)‖

lemma qprod_eq {qv : Idx P.d → ℝ → ℝ} (hq : SmoothPer P qv) (s a b : ℝ) :
    qprod P s qv hq a b = (a : ℂ) • funH P s (fun j θ => qv j θ * cos θ) (smoothPer_mul_cos P hq)
      + (b : ℂ) • funH P s (fun j θ => qv j θ * sin θ) (smoothPer_mul_sin P hq) := by
  have h1 := smoothPer_mul_cos P hq
  have h2 := smoothPer_mul_sin P hq
  rw [← funH_smul h1, ← funH_smul h2, ← funH_add (fun j => (h1 j).const_mul a)
    (fun j => (h2 j).const_mul b)]
  unfold qprod
  congr 1; funext j θ; ring

lemma norm_qprod_le {qv : Idx P.d → ℝ → ℝ} (hq : SmoothPer P qv) (s a b : ℝ) :
    ‖qprod P s qv hq a b‖ ≤ (|a| + |b|) * CQ P s qv hq := by
  rw [qprod_eq P hq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs]
  unfold CQ
  have h1 := norm_nonneg (funH P s (fun j θ => qv j θ * cos θ) (smoothPer_mul_cos P hq))
  have h2 := norm_nonneg (funH P s (fun j θ => qv j θ * sin θ) (smoothPer_mul_sin P hq))
  nlinarith [abs_nonneg a, abs_nonneg b]

/-- **Rotation covariance of `qprod`.** -/
lemma qprod_rot {qv : Idx P.d → ℝ → ℝ} (hq : SmoothPer P qv) (s ψ a b : ℝ) :
    qprod P s (rotv P ψ qv) (hq.rot_vec ψ) a b =
      rotH P ψ (qprod P s qv hq (a * cos ψ + b * sin ψ) (b * cos ψ - a * sin ψ)) := by
  unfold qprod
  rw [← funH_rot (fun j => sper_mul_trig (hq j) _ _)]
  congr 1; funext j θ
  simp only [rotv]
  have h1 : cos (θ - ψ) = cos θ * cos ψ + sin θ * sin ψ := cos_sub _ _
  have h2 : sin (θ - ψ) = sin θ * cos ψ - cos θ * sin ψ := sin_sub _ _
  rw [h1, h2]
  have := sin_sq_add_cos_sq ψ
  congr 1
  linear_combination (-(a * cos θ + b * sin θ)) * this

/-! ## The terms `D_N`, `R_N` -/

/-- Weights `λ_Nᵏ - λᵏ`. -/
def epsW (w : ℕ → Idx P.d) (N : ℕ) : Idx P.d → ℝ := fun k => propN P w N k - P.lam k

/-- **`D_N`** [LP, `eq:D`] for a profile vector `qv`, with weights `ε = λ_N - λ`:
`-∂_θ (qᵏ ∑ₗ εₗ J∗qˡ)`. Here `∑ₗ εₗ J∗qˡ = JA ε q cos + JB ε q sin` (coefficient level),
`q·(…)` is smooth, embedded at level `0`, and `∂_θ` maps it to level `-1`. -/
def DNof (qv : Idx P.d → ℝ → ℝ) (hq : SmoothPer P qv) (ε : Idx P.d → ℝ) : Hd P :=
  -(mapH P Kuramoto.deriv
    (qprod P 0 qv hq (JA P ε (funH P (-1) qv hq)) (JB P ε (funH P (-1) qv hq))))

/-- **`R_N`** [LP, `eq:R`] at level `-1`, for a profile `qv`, weights `ε = λ_N - λ`, `μw = λ_N`:
`(∑ εₖ J∗qᵏ) ν + q ∑ εₖ J∗νᵏ + (∑ λ_Nᵏ J∗νᵏ) ν`. The `ν`-products use `mulTrigH` (mean-zero `ν`),
the `q`-product uses `qprod`. -/
def RNof (qv : Idx P.d → ℝ → ℝ) (hq : SmoothPer P qv) (ε μw : Idx P.d → ℝ) (ν : Hd P) : Hd P :=
  mulTrigH P (-1) (JA P ε (funH P (-1) qv hq)) (JB P ε (funH P (-1) qv hq)) ν
  + qprod P (-1) qv hq (JA P ε ν) (JB P ε ν)
  + mulTrigH P (-1) (JA P μw ν) (JB P μw ν) ν

/-- The paper's `D_{N,ψ,δ}` for the profile `q_{ψ,δ}^k = q δ ω^k x (· - ψ)`. -/
def DN (w : ℕ → Idx P.d) (N : ℕ) (δ x ψ : ℝ) : Hd P :=
  DNof P (rotv P ψ (qvec P δ x)) ((smoothPer_qvec δ x).rot_vec ψ) (epsW P w N)

/-- The paper's `R_{N,ψ,δ}(ν)`. -/
def RN (w : ℕ → Idx P.d) (N : ℕ) (δ x ψ : ℝ) (ν : Hd P) : Hd P :=
  RNof P (rotv P ψ (qvec P δ x)) ((smoothPer_qvec δ x).rot_vec ψ) (epsW P w N) (propN P w N) ν

lemma norm_funH_rotv {u : Idx P.d → ℝ → ℝ} (hu : SmoothPer P u) (s ψ : ℝ) :
    ‖funH P s (rotv P ψ u) (hu.rot_vec ψ)‖ = ‖funH P s u hu‖ := by
  rw [funH_rot hu, norm_rotH]

/-- **Bound on `D_N`** [LP, `eq:bound_D`]: `‖D_N‖_{-1} ≤ C max_k |λ_N^k - λ^k|`, with `C`
independent of `ψ`, `N`, `w`. -/
theorem norm_DNof_rot_le {q0 : Idx P.d → ℝ → ℝ} (hq : SmoothPer P q0) (ψ : ℝ)
    {ε : Idx P.d → ℝ} {M : ℝ} (hε : ∀ k, |ε k| ≤ M) :
    ‖DNof P (rotv P ψ q0) (hq.rot_vec ψ) ε‖ ≤
      (4 * CJ P * ‖funH P (-1) q0 hq‖ * CQ P 0 q0 hq) * M := by
  have hr : SmoothPer P (rotv P ψ q0) := fun k => (hq k).rot ψ
  unfold DNof
  rw [norm_neg]
  refine (norm_mapH_le P _ 1 zero_le_one (fun a => by rw [norm_deriv, one_mul]) _).trans ?_
  rw [one_mul, qprod_rot P hq, norm_rotH]
  set u := funH P (-1) (rotv P ψ q0) hr
  have hu : ‖u‖ = ‖funH P (-1) q0 hq‖ := norm_funH_rotv P hq _ _
  have hA := abs_JA_le P hε u
  have hB := abs_JB_le P hε u
  set a := JA P ε u
  set b := JB P ε u
  refine (norm_qprod_le P hq _ _ _).trans ?_
  have hAB : |a * cos ψ + b * sin ψ| + |b * cos ψ - a * sin ψ| ≤ 2 * (|a| + |b|) := by
    have c1 := abs_cos_le_one ψ
    have s1 := abs_sin_le_one ψ
    have e1 : |a * cos ψ + b * sin ψ| ≤ |a| + |b| := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      nlinarith [abs_nonneg a, abs_nonneg b]
    have e2 : |b * cos ψ - a * sin ψ| ≤ |a| + |b| := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul]
      nlinarith [abs_nonneg a, abs_nonneg b]
    linarith
  have hCQ : 0 ≤ CQ P 0 q0 hq := by unfold CQ; positivity
  rw [hu] at hA hB
  calc _ ≤ (2 * (|a| + |b|)) * CQ P 0 q0 hq := mul_le_mul_of_nonneg_right hAB hCQ
    _ ≤ (2 * (2 * (CJ P * M * ‖funH P (-1) q0 hq‖))) * CQ P 0 q0 hq := by gcongr; linarith
    _ = _ := by ring

lemma rotAB_le (a b ψ : ℝ) :
    |a * cos ψ + b * sin ψ| + |b * cos ψ - a * sin ψ| ≤ 2 * (|a| + |b|) := by
  have c1 := abs_cos_le_one ψ
  have s1 := abs_sin_le_one ψ
  have e1 : |a * cos ψ + b * sin ψ| ≤ |a| + |b| := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    nlinarith [abs_nonneg a, abs_nonneg b]
  have e2 : |b * cos ψ - a * sin ψ| ≤ |a| + |b| := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    nlinarith [abs_nonneg a, abs_nonneg b]
  linarith

/-- `‖qprod s (q(· - ψ)) a b‖ ≤ 2 (|a| + |b|) CQ s q`, uniformly in `ψ`. -/
lemma norm_qprod_rot_le {q0 : Idx P.d → ℝ → ℝ} (hq : SmoothPer P q0) (s ψ a b : ℝ) :
    ‖qprod P s (rotv P ψ q0) (hq.rot_vec ψ) a b‖ ≤ (2 * (|a| + |b|)) * CQ P s q0 hq := by
  have hCQ : 0 ≤ CQ P s q0 hq := by unfold CQ; positivity
  rw [qprod_rot P hq, norm_rotH]
  exact (norm_qprod_le P hq _ _ _).trans (mul_le_mul_of_nonneg_right (rotAB_le a b ψ) hCQ)

/-- **Bound on `R_N`** [LP, `eq:bound_R_psi_n`], for `λ_N`-weights `|μwₖ| ≤ 1` and
`|εₖ| ≤ M`: `‖R_N ν‖_{-1} ≤ C (‖ν‖² + M ‖ν‖)`, `C` independent of `ψ, N, w, ν`. -/
theorem norm_RNof_rot_le {q0 : Idx P.d → ℝ → ℝ} (hq : SmoothPer P q0) (ψ : ℝ)
    {ε μw : Idx P.d → ℝ} {M : ℝ} (hε : ∀ k, |ε k| ≤ M) (hμ : ∀ k, |μw k| ≤ 1) (ν : Hd P) :
    ‖RNof P (rotv P ψ q0) (hq.rot_vec ψ) ε μw ν‖ ≤
      (4 * CJ P * (‖funH P (-1) q0 hq‖ + CQ P (-1) q0 hq + 1)) * (‖ν‖ ^ 2 + M * ‖ν‖) := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hε ⟨0, by simp⟩)
  have hCJ := CJ_nonneg P
  have hCQ : 0 ≤ CQ P (-1) q0 hq := by unfold CQ; positivity
  have hn := norm_nonneg ν
  have hq0 := norm_nonneg (funH P (-1) q0 hq)
  set qH := funH P (-1) (rotv P ψ q0) (hq.rot_vec ψ)
  have hqH : ‖qH‖ = ‖funH P (-1) q0 hq‖ := norm_funH_rotv P hq _ _
  have hA1 := abs_JA_le P hε qH
  have hB1 := abs_JB_le P hε qH
  have hA2 := abs_JA_le P hε ν
  have hB2 := abs_JB_le P hε ν
  have hA3 := abs_JA_le P hμ ν
  have hB3 := abs_JB_le P hμ ν
  rw [hqH] at hA1 hB1
  have t1 := norm_mulTrigH_le P (-1) (JA P ε qH) (JB P ε qH) ν
  have t2 := norm_qprod_rot_le P hq (-1) ψ (JA P ε ν) (JB P ε ν)
  have t3 := norm_mulTrigH_le P (-1) (JA P μw ν) (JB P μw ν) ν
  have h2 : (2 : ℝ) ^ |(-1 : ℝ)| = 2 := by simp
  rw [h2] at t1 t3
  unfold RNof
  refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
  have u1 : ‖mulTrigH P (-1) (JA P ε qH) (JB P ε qH) ν‖ ≤
      4 * CJ P * ‖funH P (-1) q0 hq‖ * (M * ‖ν‖) := by
    refine t1.trans ?_
    have : 2 * (|JA P ε qH| + |JB P ε qH|) ≤ 2 * (2 * (CJ P * M * ‖funH P (-1) q0 hq‖)) := by
      linarith
    calc _ ≤ (2 * (2 * (CJ P * M * ‖funH P (-1) q0 hq‖))) * ‖ν‖ :=
          mul_le_mul_of_nonneg_right this hn
      _ = _ := by ring
  have u2 : ‖qprod P (-1) (rotv P ψ q0) (hq.rot_vec ψ) (JA P ε ν) (JB P ε ν)‖ ≤
      4 * CJ P * CQ P (-1) q0 hq * (M * ‖ν‖) := by
    refine t2.trans ?_
    have : 2 * (|JA P ε ν| + |JB P ε ν|) ≤ 2 * (2 * (CJ P * M * ‖ν‖)) := by linarith
    calc _ ≤ (2 * (2 * (CJ P * M * ‖ν‖))) * CQ P (-1) q0 hq :=
          mul_le_mul_of_nonneg_right this hCQ
      _ = _ := by ring
  have u3 : ‖mulTrigH P (-1) (JA P μw ν) (JB P μw ν) ν‖ ≤ 4 * CJ P * ‖ν‖ ^ 2 := by
    refine t3.trans ?_
    have : 2 * (|JA P μw ν| + |JB P μw ν|) ≤ 2 * (2 * (CJ P * 1 * ‖ν‖)) := by linarith
    calc _ ≤ (2 * (2 * (CJ P * 1 * ‖ν‖))) * ‖ν‖ := mul_le_mul_of_nonneg_right this hn
      _ = _ := by ring
  have hMν : 0 ≤ M * ‖ν‖ := by positivity
  nlinarith [mul_nonneg (mul_nonneg hCJ hq0) hMν, mul_nonneg (mul_nonneg hCJ hCQ) hMν,
    mul_nonneg hCJ hMν, sq_nonneg ‖ν‖, mul_nonneg hCJ (sq_nonneg ‖ν‖)]

lemma propN_abs_le_one (w : ℕ → Idx P.d) (N : ℕ) (k : Idx P.d) : |propN P w N k| ≤ 1 := by
  unfold propN
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have h : classCount P w N k ≤ N := by
    unfold classCount
    exact (Finset.card_filter_le _ _).trans (by simp)
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [abs_of_nonneg (by positivity), div_le_one hN']
  exact_mod_cast h

/-- **`eq:bound_D`** for the paper's `D_{N,ψ,δ}`: `‖D_N‖_{-1} ≤ C max_k |λ_N^k - λ^k|`
(`C` depends on `P, δ, x = 2Kr` only). -/
theorem norm_DN_le (w : ℕ → Idx P.d) (N : ℕ) (δ x ψ : ℝ) {M : ℝ}
    (hM : ∀ k, |propN P w N k - P.lam k| ≤ M) :
    ‖DN P w N δ x ψ‖ ≤
      (4 * CJ P * ‖funH P (-1) (qvec P δ x) (smoothPer_qvec δ x)‖ *
        CQ P 0 (qvec P δ x) (smoothPer_qvec δ x)) * M :=
  norm_DNof_rot_le P (smoothPer_qvec δ x) ψ hM

/-- **`eq:bound_D`, in terms of `ξ_N = √N (λ_N - λ)`**: `‖D_N‖_{-1} ≤ C N^{-1/2} max |ξ_N^k|`. -/
theorem norm_DN_le_xi (w : ℕ → Idx P.d) (N : ℕ) (hN : 0 < N) (δ x ψ : ℝ) {M : ℝ}
    (hM : ∀ k, |xi P w N k| ≤ M) :
    ‖DN P w N δ x ψ‖ ≤
      (4 * CJ P * ‖funH P (-1) (qvec P δ x) (smoothPer_qvec δ x)‖ *
        CQ P 0 (qvec P δ x) (smoothPer_qvec δ x)) * ((N : ℝ) ^ (-(1 / 2 : ℝ)) * M) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hs : Real.sqrt N ≠ 0 := (Real.sqrt_pos.mpr hN').ne'
  have hrp : (N : ℝ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt N)⁻¹ := by
    rw [Real.sqrt_eq_rpow, Real.rpow_neg hN'.le]
  have h := norm_DN_le P w N δ x ψ (M := (Real.sqrt N)⁻¹ * M) (fun k => by
    have e : propN P w N k - P.lam k = xi P w N k / Real.sqrt N := by
      unfold xi; field_simp
    rw [e, abs_div, abs_of_pos (Real.sqrt_pos.mpr hN'), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (hM k) (by positivity))
  rwa [hrp]

/-- **`eq:bound_R_psi_n`** for the paper's `R_{N,ψ,δ}`:
`‖R_N ν‖_{-1} ≤ C (‖ν‖² + max_k |λ_N^k - λ^k| ‖ν‖)`. -/
theorem norm_RN_le (w : ℕ → Idx P.d) (N : ℕ) (δ x ψ : ℝ) {M : ℝ}
    (hM : ∀ k, |propN P w N k - P.lam k| ≤ M) (ν : Hd P) :
    ‖RN P w N δ x ψ ν‖ ≤
      (4 * CJ P * (‖funH P (-1) (qvec P δ x) (smoothPer_qvec δ x)‖ +
        CQ P (-1) (qvec P δ x) (smoothPer_qvec δ x) + 1)) *
        (‖ν‖ ^ 2 + M * ‖ν‖) :=
  norm_RNof_rot_le P (smoothPer_qvec δ x) ψ hM (propN_abs_le_one P w N) ν

/-! ## The fluctuation process `ν_{N,t}` -/

/-- **`ν_{N}`** [LP, `eq:nut`] at level `-1`: `μ_N - q_{ψ,δ}`, where `μ_N` is the empirical vector
of the configuration `y` (`ProbVec.toHd`, level `-1`) and `q_{ψ,δ}` the profile
`funH (-1) (q(· - ψ))`. -/
def nuH {w : ℕ → Idx P.d} {N : ℕ} (y : Fin N → ℝ) (hc : ∀ k, 0 < classCount P w N k)
    (δ x ψ : ℝ) : Hd P :=
  (empiricalVec y hc).toHd P neg_one_lt - funH P (-1) (rotv P ψ (qvec P δ x)) ((smoothPer_qvec δ x).rot_vec ψ)

/-! ## Convention check: a density as a measure versus as a function -/

section Density

variable {f : ℝ → ℝ}

/-- The density of `f dθ` with respect to the normalised Haar measure of the circle. -/
def densNN (hf : SPer f) (t : Circ) : NNReal := Real.toNNReal (2 * π * circFun hf t)

lemma measurable_densNN (hf : SPer f) : Measurable (densNN hf) :=
  (((continuous_circFun hf).const_smul (2 * π)).measurable).real_toNNReal

/-- The measure `f(θ) dθ` on the circle (a probability measure if `f ≥ 0`, `∫ f = 1`). -/
def densMeasure (hf : SPer f) : Measure Circ :=
  (AddCircle.haarAddCircle : Measure Circ).withDensity (fun t => (densNN hf t : ENNReal))

lemma integral_densMeasure (hf : SPer f) (h0 : ∀ θ, 0 ≤ f θ) (g : Circ → ℂ) :
    ∫ x, g x ∂(densMeasure hf) =
      ∫ x, (((2 * π * circFun hf x : ℝ)) : ℂ) * g x ∂(AddCircle.haarAddCircle : Measure Circ) := by
  unfold densMeasure
  rw [integral_withDensity_eq_integral_smul (measurable_densNN hf)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have : 0 ≤ circFun hf x := by
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
    rw [circFun_coe]; exact h0 y
  simp only [densNN, NNReal.smul_def, Complex.real_smul]
  rw [Real.coe_toNNReal _ (by positivity)]

/-- `∫ e^{-imθ} f(θ) dθ` via the density measure: `∫ fourier(-m) d(f dθ) = 2π f̂_m`. -/
lemma integral_fourier_densMeasure (hf : SPer f) (h0 : ∀ θ, 0 ≤ f θ) (m : ℤ) :
    ∫ x, fourier (-m) x ∂(densMeasure hf) = ((2 * π : ℝ) : ℂ) * fc f m := by
  rw [integral_densMeasure hf h0, ← fourierCoeff_circC hf m, fourierCoeff]
  rw [← MeasureTheory.integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [circC, ContinuousMap.coe_mk, smul_eq_mul]
  push_cast; ring

lemma isProbabilityMeasure_densMeasure (hf : SPer f) (h0 : ∀ θ, 0 ≤ f θ)
    (h1 : ∫ θ in (0 : ℝ)..(2 * π), f θ = 1) : IsProbabilityMeasure (densMeasure hf) := by
  refine ⟨?_⟩
  have h := integral_fourier_densMeasure hf h0 0
  simp only [neg_zero, fourier_zero, MeasureTheory.integral_const] at h
  have hfc : fc f 0 = (((2 * π)⁻¹ : ℝ) : ℂ) := by
    unfold fc
    have : ∫ θ in (0 : ℝ)..(2 * π), (f θ : ℂ) * eN 0 θ = ((∫ θ in (0 : ℝ)..(2 * π), f θ : ℝ) : ℂ) := by
      have e : (fun θ => (f θ : ℂ) * eN 0 θ) = fun θ => ((f θ : ℝ) : ℂ) := by
        funext θ; simp [eN]
      rw [e, intervalIntegral.integral_ofReal]
    rw [this, h1]; simp
  rw [hfc, ← Complex.ofReal_mul, mul_inv_cancel₀ (by positivity)] at h
  have h' : (densMeasure hf).real Set.univ = 1 := by
    have := congrArg Complex.re h
    simpa using this
  exact (ENNReal.toReal_eq_one_iff _).mp h'

/-- `μ̂_{m}` of `f dθ` is `f̂_m` (same `(2π)⁻¹` normalisation in `measCoeff` and `fc`). -/
lemma measCoeff_densMeasure (hf : SPer f) (h0 : ∀ θ, 0 ≤ f θ) (n : ℕ) :
    measCoeff (densMeasure hf) n = fc f ((n : ℤ) + 1) := by
  unfold measCoeff
  rw [integral_fourier_densMeasure hf h0, ← mul_assoc, ← Complex.ofReal_mul,
    inv_mul_cancel₀ (by positivity), Complex.ofReal_one, one_mul]

/-- The vector of probability measures `(vᵏ(θ) dθ)ₖ`. -/
def densProbVec (v : Idx P.d → ℝ → ℝ) (hv : SmoothPer P v) (h0 : ∀ k θ, 0 ≤ v k θ)
    (h1 : ∀ k, ∫ θ in (0 : ℝ)..(2 * π), v k θ = 1) : ProbVec P where
  μ k := densMeasure (hv k)
  isProb k := isProbabilityMeasure_densMeasure (hv k) (h0 k) (h1 k)

/-- **Convention check** (`ν_N = μ_N - q`): for smooth probability densities `vᵏ`,
the measure `(vᵏ dθ)ₖ` embedded by `ProbVec.toHd` (level `s < -1/2`) is exactly the function
embedding `funH s v` (the mode `0` is not stored on either side, and both use the normalisation
`(2π)⁻¹` of the Fourier coefficients; the factor `4π` only appears in the pairing,
`funH_pairing`). -/
theorem toHd_densProbVec (v : Idx P.d → ℝ → ℝ) (hv : SmoothPer P v) (h0 : ∀ k θ, 0 ≤ v k θ)
    (h1 : ∀ k, ∫ θ in (0 : ℝ)..(2 * π), v k θ = 1) {s : ℝ} (hs : s < -1 / 2) :
    (densProbVec P v hv h0 h1).toHd P hs = funH P s v hv := by
  ext k n
  rw [funH_apply hv]
  simp only [ProbVec.toHd, PiLp.toLp_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    ofMeasure, ofMem_apply]
  have := measCoeff_densMeasure (hv k) (h0 k) n
  simp only [densProbVec] at *
  rw [this]

/-- The profile `qvec` is a vector of probability densities (`∫ q = 1`, `q > 0`), so by
`toHd_densProbVec` the process `ν_N = μ_N - q_{ψ,δ}` is a difference of two measure-embeddings in
`H^{-1}_d`. -/
theorem qvec_isProbDensity (δ x : ℝ) : ∀ k, ∫ θ in (0 : ℝ)..(2 * π), qvec P δ x k θ = 1 :=
  fun k => q_integral δ (P.ω k) x

end Density


/-! ## Continuity of `R_N` -/

section ContRN

variable {P : Params}

lemma mulTrig_eq (s a b : ℝ) (x : L2) :
    mulTrig s (cTrig a b) x = (a : ℂ) • mulTrig s (cTrig 1 0) x + (b : ℂ) • mulTrig s (cTrig 0 1) x := by
  ext n
  simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    mulTrig_apply, cTrig]
  split_ifs <;> apply Complex.ext <;> simp <;> ring

lemma mulTrigH_eq (s a b : ℝ) (u : Hd P) :
    mulTrigH P s a b u = (a : ℂ) • mulTrigH P s 1 0 u + (b : ℂ) • mulTrigH P s 0 1 u := by
  ext k : 1
  simp only [mulTrigH, mapH_apply, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply,
    Pi.smul_apply]
  exact mulTrig_eq s a b _

lemma continuous_momCH (w : Idx P.d → ℝ) : Continuous (momCH P w) := by
  unfold momCH
  refine continuous_const.mul (continuous_finsetSum _ fun k _ => continuous_const.mul ?_)
  exact Complex.continuous_re.comp
    ((lp.evalCLM ℂ (fun _ : ℕ => ℂ) 2 0).continuous.comp ((continuous_apply k).comp
      (PiLp.continuous_ofLp 2 _)))

lemma continuous_momSH (w : Idx P.d → ℝ) : Continuous (momSH P w) := by
  unfold momSH
  refine continuous_const.mul (continuous_finsetSum _ fun k _ => continuous_const.mul ?_)
  exact Complex.continuous_im.comp
    ((lp.evalCLM ℂ (fun _ : ℕ => ℂ) 2 0).continuous.comp ((continuous_apply k).comp
      (PiLp.continuous_ofLp 2 _)))

lemma continuous_JA (w : Idx P.d → ℝ) : Continuous (JA P w) :=
  continuous_const.mul (continuous_momSH w)

lemma continuous_JB (w : Idx P.d → ℝ) : Continuous (JB P w) :=
  continuous_const.mul (continuous_momCH w)

lemma continuous_mulTrigH_comp {s : ℝ} {a b : Hd P → ℝ} {g : Hd P → Hd P} (ha : Continuous a)
    (hb : Continuous b) (hg : Continuous g) :
    Continuous fun ν => mulTrigH P s (a ν) (b ν) (g ν) := by
  rw [show (fun ν => mulTrigH P s (a ν) (b ν) (g ν)) = fun ν => ((a ν : ℝ) : ℂ) • mulTrigH P s 1 0 (g ν) + ((b ν : ℝ) : ℂ) • mulTrigH P s 0 1 (g ν) from funext fun ν => mulTrigH_eq _ _ _ _]
  exact ((Complex.continuous_ofReal.comp ha).smul ((mulTrigH P s 1 0).continuous.comp hg)).add
    ((Complex.continuous_ofReal.comp hb).smul ((mulTrigH P s 0 1).continuous.comp hg))

lemma continuous_qprod_comp {s : ℝ} {qv : Idx P.d → ℝ → ℝ} {hq : SmoothPer P qv}
    {a b : Hd P → ℝ} (ha : Continuous a) (hb : Continuous b) :
    Continuous fun ν => qprod P s qv hq (a ν) (b ν) := by
  simp_rw [qprod_eq P hq]
  exact ((Complex.continuous_ofReal.comp ha).smul continuous_const).add
    ((Complex.continuous_ofReal.comp hb).smul continuous_const)

lemma continuous_RNof (qv : Idx P.d → ℝ → ℝ) (hq : SmoothPer P qv) (ε μw : Idx P.d → ℝ) :
    Continuous (RNof P qv hq ε μw) := by
  unfold RNof
  refine ((continuous_mulTrigH_comp continuous_const continuous_const continuous_id).add
    (continuous_qprod_comp (continuous_JA ε) (continuous_JB ε))).add
    (continuous_mulTrigH_comp (continuous_JA μw) (continuous_JB μw) continuous_id)

lemma continuous_RN (w : ℕ → Idx P.d) (N : ℕ) (δ x ψ : ℝ) : Continuous (RN P w N δ x ψ) :=
  continuous_RNof _ _ _ _

end ContRN


/-! ## The weak form of `D_N` -/

section weakD

/-- `4π ⟨D_N, funH f⟩ = ∑ₖ λᵏ ∫ qᵏ (∑ₗ εₗ J∗qˡ) ∂_θ fᵏ` (integration by parts). -/
theorem inner_DNof (qv : Idx P.d → ℝ → ℝ) (hq : SmoothPer P qv) (ε : Idx P.d → ℝ)
    {f : Idx P.d → ℝ → ℝ} (hf : SmoothPer P f) :
    4 * π * inner ℝ (DNof P qv hq ε) (funH P 1 f hf) =
      ∑ k, P.lam k * ∫ θ in (0 : ℝ)..(2 * π),
        qv k θ * Jw P ε qv θ * _root_.deriv (f k) θ := by
  set A := JA P ε (funH P (-1) qv hq)
  set B := JB P ε (funH P (-1) qv hq)
  have hg : SmoothPer P (fun j θ => qv j θ * (A * cos θ + B * sin θ)) :=
    fun j => sper_mul_trig (hq j) A B
  have hg' : SmoothPer P (fun j θ => (-1 : ℝ) * _root_.deriv (fun θ => qv j θ * (A * cos θ + B * sin θ)) θ) :=
    fun j => (hg j).deriv.const_mul (-1)
  have hDN : DNof P qv hq ε = funH P (-1)
      (fun j θ => (-1 : ℝ) * _root_.deriv (fun θ => qv j θ * (A * cos θ + B * sin θ)) θ) hg' := by
    unfold DNof qprod
    have h1 := funH_deriv hg 0
    rw [zero_sub] at h1
    rw [← h1]
    have h2 := funH_smul (fun j => (hg j).deriv) (-1) (-1)
    rw [h2]
    simp
  rw [hDN, inner_funH_funH hg' hf (fun k => by
    simp only [intervalIntegral.integral_const_mul, (hg k).integral_deriv, mul_zero])]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  have := (hg k).integral_deriv_mul (hf k)
  simp only [neg_mul, one_mul, intervalIntegral.integral_neg] at this ⊢
  rw [this, neg_neg]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  simp only [Jw_eq_coef P ε hq (-1) θ]
  ring

end weakD


/-! ## The adjoint of multiplication by `a cos θ + b sin θ` -/

section adjoint

open scoped InnerProductSpace

lemma inner_real_L2 (u v : L2) : inner ℝ u v = (inner ℂ u v).re := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum,
    Complex.re_tsum (lp.summable_inner (𝕜 := ℂ) (G := fun _ : ℕ => ℂ) u v)]
  refine tsum_congr fun n => ?_
  simp [Complex.inner, RCLike.inner_apply]

lemma inner_shB (a b : L2) : inner ℂ (shB a) b = inner ℂ a (shF b) := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  have hs := lp.summable_inner (𝕜 := ℂ) (G := fun _ : ℕ => ℂ) (shB a) b
  rw [hs.tsum_eq_zero_add]
  simp only [shB_apply, shF_apply]
  simp

lemma inner_shF (a b : L2) : inner ℂ (shF a) b = inner ℂ a (shB b) := by
  calc inner ℂ (shF a) b = conj (inner ℂ b (shF a)) := (inner_conj_symm _ _).symm
    _ = conj (inner ℂ (shB b) a) := by rw [inner_shB]
    _ = _ := inner_conj_symm _ _

lemma inner_mult_real (m : ℕ → ℝ) (C : ℝ) (hm : ∀ n, ‖((m n : ℝ) : ℂ)‖ ≤ C) (a b : L2) :
    inner ℂ (mult (fun n => ((m n : ℝ) : ℂ)) C hm a) b =
      inner ℂ a (mult (fun n => ((m n : ℝ) : ℂ)) C hm b) := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun n => ?_
  simp only [mult_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring


lemma trig_eN (a b : ℝ) (m : ℤ) (g θ : ℝ) :
    (((a * cos θ + b * sin θ) * g : ℝ) : ℂ) * eN m θ =
      cTrig a b * ((g : ℂ) * eN (m - 1) θ) + conj (cTrig a b) * ((g : ℂ) * eN (m + 1) θ) := by
  have e1 : eN (m - 1) θ = eN m θ * Complex.exp (θ * Complex.I) := by
    unfold eN; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have e2 : eN (m + 1) θ = eN m θ * Complex.exp (-(θ * Complex.I)) := by
    unfold eN; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hE : Complex.exp (θ * Complex.I) = (cos θ : ℂ) + (sin θ : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hF : Complex.exp (-(θ * Complex.I)) = (cos θ : ℂ) - (sin θ : ℂ) * Complex.I := by
    rw [← neg_mul, Complex.exp_mul_I]
    simp [Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    ring
  have hc : cTrig a b = ((a : ℂ) - (b : ℂ) * Complex.I) / 2 := by
    apply Complex.ext <;> simp [cTrig]
  rw [e1, e2, hE, hF, hc]
  simp only [map_div₀, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  push_cast
  linear_combination ((b : ℂ) * Complex.sin θ * (g : ℂ) * eN m θ) * Complex.I_sq

lemma fc_trig_mul {g : ℝ → ℝ} (hg : Continuous g) (a b : ℝ) (m : ℤ) :
    fc (fun θ => g θ * (a * cos θ + b * sin θ)) m =
      cTrig a b * fc g (m - 1) + conj (cTrig a b) * fc g (m + 1) := by
  unfold fc
  have key : ∀ θ : ℝ, (((g θ * (a * cos θ + b * sin θ) : ℝ) : ℂ)) * eN m θ =
      cTrig a b * ((g θ : ℂ) * eN (m - 1) θ) + conj (cTrig a b) * ((g θ : ℂ) * eN (m + 1) θ) :=
    fun θ => by rw [mul_comm (g θ)]; exact trig_eN a b m (g θ) θ
  simp_rw [key]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  · ring
  · exact (continuous_const.mul (continuous_ofReal_mul_eN hg _)).intervalIntegrable _ _
  · exact (continuous_const.mul (continuous_ofReal_mul_eN hg _)).intervalIntegrable _ _

lemma funL2_apply {f : ℝ → ℝ} (hf : SPer f) (s : ℝ) (n : ℕ) :
    funL2 s hf n = ((freq n ^ s : ℝ) : ℂ) * fc f ((n : ℤ) + 1) := rfl

/-- the adjoint of `mulTrig (-1)` applied to a level-`1` smooth vector, as a level-`1` smooth vector -/
lemma adj_mulTrig_funL2 (a b : ℝ) {g : ℝ → ℝ} (hg : SPer g) (hm : ∫ θ in (0 : ℝ)..(2 * π), g θ = 0)
    (x : L2) :
    inner ℂ (mulTrig (-1) (cTrig a b) x) (funL2 1 hg) =
      inner ℂ x (funL2 1 (sper_mul_trig hg a b)) := by
  have hB := inner_mult_real (fun n => wB (-1) n) _ (wB_bound (-1))
  have hF := inner_mult_real (fun n => wF (-1) n) _ (wF_bound (-1))
  have e : inner ℂ (mulTrig (-1) (cTrig a b) x) (funL2 1 hg) =
      inner ℂ x (conj (cTrig a b) • shF (mult (fun n => ((wB (-1) n : ℝ) : ℂ)) _ (wB_bound (-1))
        (funL2 1 hg)) + cTrig a b • shB (mult (fun n => ((wF (-1) n : ℝ) : ℂ)) _ (wF_bound (-1))
        (funL2 1 hg))) := by
    unfold mulTrig
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.comp_apply, shBL_apply, shFL_apply]
    rw [inner_add_left, inner_smul_left, inner_smul_left, inner_add_right, inner_smul_right,
      inner_smul_right]
    rw [hB, hF, inner_shB, inner_shF]
    simp only [Complex.conj_conj]
  rw [e]
  congr 1
  ext n
  simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, shF_apply,
    shB_apply, mult_apply, funL2_apply]
  rw [fc_trig_mul hg.cont]
  have wb : ∀ n : ℕ, ((wB (-1) (n + 1) : ℝ) : ℂ) * ((freq (n + 1) ^ (1 : ℝ) : ℝ) : ℂ) =
      ((freq n ^ (1 : ℝ) : ℝ) : ℂ) := fun n => by
    rw [← Complex.ofReal_mul]; congr 1
    have := freq_pos n
    have := freq_pos (n + 1)
    simp only [wB, Nat.add_sub_cancel, Real.rpow_neg_one, Real.rpow_one, inv_div]
    field_simp
  have wf : ∀ n : ℕ, ((wF (-1) n : ℝ) : ℂ) * ((freq n ^ (1 : ℝ) : ℝ) : ℂ) =
      ((freq (n + 1) ^ (1 : ℝ) : ℝ) : ℂ) := fun n => by
    rw [← Complex.ofReal_mul]; congr 1
    have := freq_pos n
    have := freq_pos (n + 1)
    simp only [wF, Real.rpow_neg_one, Real.rpow_one, inv_div]
    field_simp
  have f0 : fc g 0 = 0 := fc_zero_mode hm
  rcases n with _ | m
  · have e0 : fc g (((0 : ℕ) : ℤ) + 1 - 1) = 0 := by simpa using f0
    have := wb 0
    simp only [if_true]
    rw [e0]
    simp only [zero_add] at this ⊢
    push_cast at this ⊢
    linear_combination (conj (cTrig a b) * fc g 2) * this
  · have h1 : ((m : ℤ) + 1) = (((m + 1 - 1 : ℕ) : ℤ) + 1) := by push_cast; simp
    have h2 : (((m + 1 : ℕ) : ℤ) + 1 - 1) = (m : ℤ) + 1 := by push_cast; ring
    have h3 : (((m + 1 : ℕ) : ℤ) + 1 + 1) = (((m + 1 : ℕ) : ℤ) + 1 + 1) := rfl
    have hw1 := wb (m + 1)
    have hw2 := wf m
    have h4 : (((m + 1 + 1 : ℕ) : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) + 1 + 1 := by push_cast; ring
    simp only [Nat.add_sub_cancel, Nat.succ_ne_zero, if_false, h2]
    rw [h4]
    linear_combination (conj (cTrig a b) * fc g (((m + 1 : ℕ) : ℤ) + 1 + 1)) * hw1 + (cTrig a b * fc g ((m : ℤ) + 1)) * hw2

/-- **Adjoint of the multiplication by `a cos θ + b sin θ`** against a level-`1` smooth vector
of mean zero: `⟨(a cos + b sin) ν, funH 1 g⟩ = ⟨ν, funH 1 ((a cos + b sin) g)⟩`. -/
theorem inner_mulTrigH_funH (a b : ℝ) (ν : Hd P) {g : Idx P.d → ℝ → ℝ} (hg : SmoothPer P g)
    (hm : ∀ k, ∫ θ in (0 : ℝ)..(2 * π), g k θ = 0) :
    inner ℝ (mulTrigH P (-1) a b ν) (funH P 1 g hg) =
      inner ℝ ν (funH P 1 (fun k θ => g k θ * (a * cos θ + b * sin θ))
        (fun k => sper_mul_trig (hg k) a b)) := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [inner_real_L2, inner_real_L2]
  have h1 : (funH P 1 g hg : Hd P) k = ((Real.sqrt (P.lam k) : ℝ) : ℂ) • funL2 1 (hg k) := rfl
  have h2 : (funH P 1 (fun k θ => g k θ * (a * cos θ + b * sin θ))
        (fun k => sper_mul_trig (hg k) a b) : Hd P) k =
      ((Real.sqrt (P.lam k) : ℝ) : ℂ) • funL2 1 (sper_mul_trig (hg k) a b) := rfl
  have h3 : (mulTrigH P (-1) a b ν) k = mulTrig (-1) (cTrig a b) (ν k) := rfl
  rw [h1, h2, h3, inner_smul_right, inner_smul_right, adj_mulTrig_funL2 a b (hg k) (hm k)]

end adjoint

/-! ## Mode zero of the fluctuation `ν` from its weak form -/

section modeZero

lemma fc_const_one (m : ℤ) : fc (fun _ => (1 : ℝ)) m = if m = 0 then 1 else 0 := by
  split_ifs with h
  · subst h
    simp only [fc, eN, Int.cast_zero, neg_zero, zero_mul, Complex.exp_zero, mul_one,
      Complex.ofReal_one, intervalIntegral.integral_const, sub_zero, Complex.real_smul]
    rw [← Complex.ofReal_mul]
    simp only [Complex.ofReal_mul, Complex.ofReal_inv]
    have : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
    push_cast
    field_simp
  · have := fc_deriv (SPer.const 1) m
    have hd : _root_.deriv (fun _ : ℝ => (1 : ℝ)) = fun _ => 0 := by funext x; simp
    rw [hd, fc_zero] at this
    have hm : (m : ℂ) ≠ 0 := by exact_mod_cast h
    have := this.symm
    simpa [Complex.I_ne_zero, hm] using this


/-- the test vector `e_k (a cos θ + b sin θ)` -/
def ekTrig (k : Idx P.d) (a b : ℝ) : Idx P.d → ℝ → ℝ :=
  fun j θ => (if j = k then (1 : ℝ) else 0) * (a * cos θ + b * sin θ)

lemma smoothPer_ekTrig (k : Idx P.d) (a b : ℝ) : SmoothPer P (ekTrig P k a b) :=
  fun j => sper_mul_trig (SPer.const _) a b

lemma fc_ekTrig_self (k : Idx P.d) (a b : ℝ) (n : ℕ) :
    fc (ekTrig P k a b k) ((n : ℤ) + 1) =
      cTrig a b * (if (n : ℤ) = 0 then 1 else 0) + conj (cTrig a b) * (if (n : ℤ) + 2 = 0 then 1 else 0) := by
  have := fc_trig_mul (g := fun _ => (1 : ℝ)) continuous_const a b ((n : ℤ) + 1)
  have e : ekTrig P k a b k = fun θ => (fun _ : ℝ => (1 : ℝ)) θ * (a * cos θ + b * sin θ) := by
    funext θ; simp [ekTrig]
  rw [e, this, fc_const_one, fc_const_one]
  have e1 : (n : ℤ) + 1 - 1 = n := by ring
  have e2 : (n : ℤ) + 1 + 1 = (n : ℤ) + 2 := by ring
  rw [e1, e2]

lemma inner_funH_ekTrig (ν : Hd P) (k : Idx P.d) (a b : ℝ) :
    inner ℝ ν (funH P 1 (ekTrig P k a b) (smoothPer_ekTrig P k a b)) =
      ((Real.sqrt (P.lam k) : ℂ) * (cTrig a b * conj (WithLp.ofLp ν k 0))).re := by
  rw [PiLp.inner_apply, Finset.sum_eq_single k]
  · rw [inner_real_L2]
    have h1 : (funH P 1 (ekTrig P k a b) (smoothPer_ekTrig P k a b) : Hd P) k =
        ((Real.sqrt (P.lam k) : ℝ) : ℂ) • funL2 1 (smoothPer_ekTrig P k a b k) := rfl
    rw [h1, inner_smul_right, lp.inner_eq_tsum, tsum_eq_single 0]
    · simp only [funL2_apply, fc_ekTrig_self]
      simp [RCLike.inner_apply, freq]
    · intro n hn
      simp only [funL2_apply, fc_ekTrig_self]
      have h2 : (n : ℤ) ≠ 0 := by exact_mod_cast hn
      have h3 : (n : ℤ) + 2 ≠ 0 := by omega
      simp [h2, h3, hn]
  · intro j _ hj
    have h1 : (funH P 1 (ekTrig P k a b) (smoothPer_ekTrig P k a b) : Hd P) j = 0 := by
      ext n
      simp only [funH_apply]
      have : ekTrig P k a b j = fun _ => 0 := by funext θ; simp [ekTrig, hj]
      rw [this]
      have := fc_zero ((n : ℤ) + 1)
      simp [this]
    rw [h1]; simp
  · simp


section nuJ

variable {w : ℕ → Idx P.d} {N : ℕ} {y : Fin N → ℝ} {qv : Idx P.d → ℝ → ℝ} {ν : Hd P}

/-- The pairing of `ν` with the test vectors `e_k trig`: `4π ⟨ν, funH 1 (e_k trig)⟩ = λₖ ν_k(trig)`. -/
lemma nuPair_ekTrig (k : Idx P.d) (a b : ℝ) :
    Weak.nuPair P w N y qv (ekTrig P k a b) =
      P.lam k * Weak.nuK P w N y qv k (fun θ => a * cos θ + b * sin θ) := by
  unfold Weak.nuPair
  rw [Finset.sum_eq_single k]
  · have : ekTrig P k a b k = fun θ => a * cos θ + b * sin θ := by funext θ; simp [ekTrig]
    rw [this]
  · intro j _ hj
    have : ekTrig P k a b j = fun _ => 0 := by funext θ; simp [ekTrig, hj]
    rw [this]
    simp [Weak.nuK, Weak.muK, Weak.qK]
  · simp

variable (hν : ∀ (h : Idx P.d → ℝ → ℝ) (hh : SmoothPer P h),
    4 * π * inner ℝ ν (funH P 1 h hh) = Weak.nuPair P w N y qv h)
include hν

lemma re_mode_zero (k : Idx P.d) :
    2 * π * Real.sqrt (P.lam k) * (WithLp.ofLp ν k 0).re =
      P.lam k * Weak.nuK P w N y qv k (fun θ => cos θ) := by
  have := hν (ekTrig P k 1 0) (smoothPer_ekTrig P k 1 0)
  rw [inner_funH_ekTrig, nuPair_ekTrig] at this
  have e : (cTrig 1 0 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by apply Complex.ext <;> simp [cTrig]
  rw [e] at this
  simp only [one_mul, zero_mul, add_zero] at this
  have h2 : (((Real.sqrt (P.lam k) : ℂ)) * (((1 / 2 : ℝ) : ℂ) * conj (WithLp.ofLp ν k 0))).re =
      Real.sqrt (P.lam k) * (1 / 2) * (WithLp.ofLp ν k 0).re := by
    rw [← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul]; simp
  rw [h2] at this
  linarith

lemma im_mode_zero (k : Idx P.d) :
    -(2 * π * Real.sqrt (P.lam k) * (WithLp.ofLp ν k 0).im) =
      P.lam k * Weak.nuK P w N y qv k (fun θ => sin θ) := by
  have := hν (ekTrig P k 0 1) (smoothPer_ekTrig P k 0 1)
  rw [inner_funH_ekTrig, nuPair_ekTrig] at this
  have e : (cTrig 0 1 : ℂ) = ⟨0, -(1 / 2)⟩ := by apply Complex.ext <;> simp [cTrig] <;> norm_num
  rw [e] at this
  simp only [zero_mul, zero_add, one_mul] at this
  have h2 : (((Real.sqrt (P.lam k) : ℂ)) * ((⟨0, -(1 / 2)⟩ : ℂ) * conj (WithLp.ofLp ν k 0))).re =
      -(Real.sqrt (P.lam k) * (1 / 2) * (WithLp.ofLp ν k 0).im) := by
    rw [← mul_assoc, show ((Real.sqrt (P.lam k) : ℂ)) * (⟨0, -(1 / 2)⟩ : ℂ) =
      ⟨0, -(Real.sqrt (P.lam k) * (1 / 2))⟩ from by apply Complex.ext <;> simp]
    simp
  rw [h2] at this
  linarith

lemma momCH_eq (w' : Idx P.d → ℝ) :
    momCH P w' ν = ∑ k, w' k * Weak.nuK P w N y qv k (fun θ => cos θ) := by
  unfold momCH
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hl : Real.sqrt (P.lam k) ≠ 0 := (Real.sqrt_pos.mpr (P.lam_pos k)).ne'
  have h := re_mode_zero P hν k
  have hs : Real.sqrt (P.lam k) ^ 2 = P.lam k := Real.sq_sqrt (P.lam_pos k).le
  have hπ : (π : ℝ) ≠ 0 := pi_ne_zero
  have key : Real.sqrt (P.lam k) * ((WithLp.ofLp ν k 0).re * (2 * π)) =
      Real.sqrt (P.lam k) * (Real.sqrt (P.lam k) * Weak.nuK P w N y qv k (fun θ => cos θ)) := by
    linear_combination h - Weak.nuK P w N y qv k (fun θ => cos θ) * hs
  have : (WithLp.ofLp ν k 0).re = Real.sqrt (P.lam k) * Weak.nuK P w N y qv k (fun θ => cos θ) / (2 * π) :=
    eq_div_of_mul_eq (by positivity) (mul_left_cancel₀ hl key)
  rw [this]
  field_simp

lemma momSH_eq (w' : Idx P.d → ℝ) :
    momSH P w' ν = ∑ k, w' k * Weak.nuK P w N y qv k (fun θ => sin θ) := by
  unfold momSH
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hl : Real.sqrt (P.lam k) ≠ 0 := (Real.sqrt_pos.mpr (P.lam_pos k)).ne'
  have h := im_mode_zero P hν k
  have hs : Real.sqrt (P.lam k) ^ 2 = P.lam k := Real.sq_sqrt (P.lam_pos k).le
  have hπ : (π : ℝ) ≠ 0 := pi_ne_zero
  have key : Real.sqrt (P.lam k) * ((WithLp.ofLp ν k 0).im * (2 * π)) =
      Real.sqrt (P.lam k) * (-(Real.sqrt (P.lam k) * Weak.nuK P w N y qv k (fun θ => sin θ))) := by
    linear_combination -h + Weak.nuK P w N y qv k (fun θ => sin θ) * hs
  have : (WithLp.ofLp ν k 0).im = -(Real.sqrt (P.lam k) * Weak.nuK P w N y qv k (fun θ => sin θ)) / (2 * π) :=
    eq_div_of_mul_eq (by positivity) (mul_left_cancel₀ hl key)
  rw [this]
  field_simp


omit hν in
lemma Jnu_eq (hq : ∀ l, Continuous (qv l)) (l : Idx P.d) (θ : ℝ) :
    Weak.Jnu P w N y qv l θ = -P.K * (sin θ * Weak.nuK P w N y qv l (fun t => cos t)
      - cos θ * Weak.nuK P w N y qv l (fun t => sin t)) := by
  unfold Weak.Jnu
  rw [Jc_eq P.K (hq l)]
  have e1 : Weak.qK P qv l (fun t => cos t) = ∫ t in (0 : ℝ)..(2 * π), cos t * qv l t := by
    unfold Weak.qK; congr 1; funext t; ring
  have e2 : Weak.qK P qv l (fun t => sin t) = ∫ t in (0 : ℝ)..(2 * π), sin t * qv l t := by
    unfold Weak.qK; congr 1; funext t; ring
  have e3 : Weak.Jmu P w N y l θ = -P.K * (sin θ * Weak.muK P w N y l (fun t => cos t)
      - cos θ * Weak.muK P w N y l (fun t => sin t)) := by
    unfold Weak.Jmu Weak.muK Jker
    simp only [Real.sin_sub, mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring_nf
  unfold Weak.nuK
  rw [e3, e1, e2]
  ring

lemma Jnu_sum (hq : ∀ l, Continuous (qv l)) (w' : Idx P.d → ℝ) (θ : ℝ) :
    ∑ l, w' l * Weak.Jnu P w N y qv l θ = JA P w' ν * cos θ + JB P w' ν * sin θ := by
  simp_rw [Jnu_eq P hq]
  unfold JA JB
  rw [momSH_eq P hν, momCH_eq P hν]
  calc _ = ∑ l, (P.K * (w' l * Weak.nuK P w N y qv l (fun θ => sin θ)) * cos θ +
        (-P.K * (w' l * Weak.nuK P w N y qv l (fun θ => cos θ))) * sin θ) :=
        Finset.sum_congr rfl fun l _ => by ring
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum,
        ← Finset.mul_sum]


/-- `4π ⟨R_N(ν), funH f'⟩` in weak form, for `ν` represented by `y`. -/
theorem inner_RNof (hq : SmoothPer P qv) (ε μw : Idx P.d → ℝ) {f : Idx P.d → ℝ → ℝ}
    (hf : SmoothPer P f) :
    4 * π * inner ℝ (RNof P qv hq ε μw ν)
        (funH P 1 (fun k => _root_.deriv (f k)) (fun k => (hf k).deriv)) =
      ∑ k, P.lam k *
        (Weak.nuK P w N y qv k (fun θ => Jw P ε qv θ * _root_.deriv (f k) θ)
        + Weak.qK P qv k (fun θ => (JA P ε ν * cos θ + JB P ε ν * sin θ) * _root_.deriv (f k) θ)
        + Weak.nuK P w N y qv k
          (fun θ => (JA P μw ν * cos θ + JB P μw ν * sin θ) * _root_.deriv (f k) θ)) := by
  have hm : ∀ k, ∫ θ in (0 : ℝ)..(2 * π), _root_.deriv (f k) θ = 0 := fun k => (hf k).integral_deriv
  set hd : SmoothPer P (fun k => _root_.deriv (f k)) := fun k => (hf k).deriv
  have hqp : ∀ a b : ℝ, SmoothPer P (fun k θ => _root_.deriv (f k) θ * (a * cos θ + b * sin θ)) :=
    fun a b k => sper_mul_trig (hf k).deriv a b
  have T : ∀ a b : ℝ, 4 * π * inner ℝ (mulTrigH P (-1) a b ν) (funH P 1 (fun k => _root_.deriv (f k)) hd) =
      ∑ k, P.lam k * Weak.nuK P w N y qv k (fun θ => (a * cos θ + b * sin θ) * _root_.deriv (f k) θ) := by
    intro a b
    rw [inner_mulTrigH_funH P a b ν hd hm]
    refine (hν _ (hqp a b)).trans ?_
    unfold Weak.nuPair
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 2; funext θ; ring
  unfold RNof
  rw [inner_add_left, inner_add_left, mul_add, mul_add, T, T]
  have hT2 : 4 * π * inner ℝ (qprod P (-1) qv hq (JA P ε ν) (JB P ε ν))
      (funH P 1 (fun k => _root_.deriv (f k)) hd) =
      ∑ k, P.lam k * Weak.qK P qv k
        (fun θ => (JA P ε ν * cos θ + JB P ε ν * sin θ) * _root_.deriv (f k) θ) := by
    unfold qprod
    rw [inner_funH_funH' (fun j => sper_mul_trig (hq j) _ _) hd hm]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold Weak.qK
    congr 1
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp only; ring
  rw [hT2]
  have e1 : ∀ θ, JA P ε (funH P (-1) qv hq) * cos θ + JB P ε (funH P (-1) qv hq) * sin θ = Jw P ε qv θ :=
    fun θ => (Jw_eq_coef P ε hq (-1) θ).symm
  simp only [e1]
  simp only [mul_add, Finset.sum_add_distrib]

end nuJ

end modeZero


/-- **`hR`**: `4π ⟨R_N(ν), funH f'⟩ = ⟨R_N(ν), ∂_θ f⟩_d` (`Weak.Rpair`), for `ν` the Riesz
representative in `Hd` of the weak fluctuation `ν = μ - q`. -/
theorem RN_pair {w : ℕ → Idx P.d} {N : ℕ} {y : Fin N → ℝ} {ν : Hd P} (δ x : ℝ)
    (hν : ∀ (h : Idx P.d → ℝ → ℝ) (hh : SmoothPer P h),
      4 * π * inner ℝ ν (funH P 1 h hh) = Weak.nuPair P w N y (qvec P δ x) h)
    {f : Idx P.d → ℝ → ℝ} (hf : SmoothPer P f) :
    4 * π * inner ℝ (RN P w N δ x 0 ν)
        (funH P 1 (fun k => _root_.deriv (f k)) (fun k => (hf k).deriv)) =
      Weak.Rpair P w N y (qvec P δ x) f := by
  have e0 : rotv P 0 (qvec P δ x) = qvec P δ x := by funext k t; simp [rotv]
  have hν' : ∀ (h : Idx P.d → ℝ → ℝ) (hh : SmoothPer P h),
      4 * π * inner ℝ ν (funH P 1 h hh) = Weak.nuPair P w N y (rotv P 0 (qvec P δ x)) h := by
    rw [e0]; exact hν
  unfold RN
  rw [inner_RNof P hν' _ _ _ hf]
  simp only [e0]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hq : ∀ l, Continuous (qvec P δ x l) := fun l => (smoothPer_qvec (P := P) δ x l).cont
  have hH : ∀ θ, Weak.Hnu P w N y (qvec P δ x) θ =
      JA P (epsW P w N) ν * cos θ + JB P (epsW P w N) ν * sin θ := fun θ =>
    by unfold Weak.Hnu; exact Jnu_sum P hν hq (epsW P w N) θ
  have hG : ∀ θ, Weak.Gnu P w N y (qvec P δ x) θ =
      JA P (propN P w N) ν * cos θ + JB P (propN P w N) ν * sin θ := fun θ =>
    by unfold Weak.Gnu; exact Jnu_sum P hν hq (propN P w N) θ
  have hA : ∀ θ, Jw P (epsW P w N) (qvec P δ x) θ = Weak.Aq P w N (qvec P δ x) θ := fun θ => rfl
  simp only [hH, hG, hA, mul_comm (Weak.Aq P w N (qvec P δ x) _)]

end Nonlin
end Kuramoto
