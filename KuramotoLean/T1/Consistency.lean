module

public import KuramotoLean.T1.Fourier

/-!
# T1-1, part D: the operators agree with `Lop`, `Ladj` on smooth data

For a smooth profile `q` (`Prof.ofSmooth`) the Fourier coefficients of `Lop P δ q u`
(`Linear.lean`) are given by the explicit formula of `Operators.lean`:
`Lop_H δ σ (funH σ u) = funH (σ-2) (Lop u)` for smooth mean-zero `u`, and likewise for `Ladj`.
-/

@[expose] public section

noncomputable section

open Real MeasureTheory intervalIntegral
open scoped ComplexConjugate

namespace Kuramoto
namespace T1

variable {P : Params}

/-- The profile data of a smooth periodic vector `q`: `q̂ᵏ_l = fc (qᵏ) l`. -/
def Prof.ofSmooth {qv : Idx P.d → ℝ → ℝ} (hq : SmoothPer P qv) : Prof P where
  qc k l := fc (qv k) l
  decay j := by
    choose C hC0 hC using fun k => fc_poly_decay (hq k) j
    refine ⟨∑ k, C k, Finset.sum_nonneg fun k _ => hC0 k, fun k m => ?_⟩
    have hk : C k ≤ ∑ k, C k :=
      Finset.single_le_sum (f := C) (fun k _ => hC0 k) (Finset.mem_univ k)
    exact (hC k m).trans (by gcongr)

/-- `M_v = ∑ⱼ λⱼ v̂ʲ₁` for a smooth vector. -/
def Mv (v : Idx P.d → ℝ → ℝ) : ℂ := ∑ j, (P.lam j : ℂ) * fc (v j) 1

lemma momC_eq {v : Idx P.d → ℝ → ℝ} (hv : ∀ j, Continuous (v j)) :
    momC P v = 2 * π * (Mv v).re := by
  unfold momC Mv
  rw [Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_cos_eq (hv j), Complex.re_ofReal_mul]; ring

lemma momS_eq {v : Idx P.d → ℝ → ℝ} (hv : ∀ j, Continuous (v j)) :
    momS P v = -(2 * π * (Mv v).im) := by
  unfold momS Mv
  rw [Complex.im_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_sin_eq (hv j), Complex.im_ofReal_mul]; ring

/-- **Fourier coefficients of `a · J∗v`**: `iκ M_v â_{m-1} - iκ conj(M_v) â_{m+1}`. -/
theorem fc_mul_Jstar {a : ℝ → ℝ} (ha : Continuous a) {v : Idx P.d → ℝ → ℝ}
    (hv : ∀ j, Continuous (v j)) (m : ℤ) :
    fc (fun θ => a θ * Jstar P v θ) m =
      Complex.I * (Prof.κ P : ℂ) * Mv v * fc a (m - 1)
        - Complex.I * (Prof.κ P : ℂ) * conj (Mv v) * fc a (m + 1) := by
  have e : (fun θ => a θ * Jstar P v θ) = fun θ =>
      (-P.K * momC P v) * (a θ * Real.sin θ) + (P.K * momS P v) * (a θ * Real.cos θ) := by
    funext θ; rw [Jstar_eq P hv]; ring
  have hs : Continuous fun θ => a θ * Real.sin θ := ha.mul Real.continuous_sin
  have hc : Continuous fun θ => a θ * Real.cos θ := ha.mul Real.continuous_cos
  rw [e, fc_add (f := fun θ => (-P.K * momC P v) * (a θ * Real.sin θ))
    (g := fun θ => (P.K * momS P v) * (a θ * Real.cos θ)) (continuous_const.mul hs)
    (continuous_const.mul hc), fc_const_mul (-P.K * momC P v) (fun θ => a θ * Real.sin θ),
    fc_const_mul (P.K * momS P v) (fun θ => a θ * Real.cos θ),
    fc_mul_cos ha m, momC_eq hv, momS_eq hv]
  have hS := fc_mul_sin ha m
  have hMc : conj (Mv v) = ((Mv v).re : ℂ) - ((Mv v).im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  have hM : Mv v = ((Mv v).re : ℂ) + ((Mv v).im : ℂ) * Complex.I :=
    (Complex.re_add_im _).symm
  unfold Prof.κ
  have hS' : fc (fun θ => a θ * Real.sin θ) m = -Complex.I / 2 * (fc a (m - 1) - fc a (m + 1)) := by
    linear_combination (-Complex.I / 2) * hS + (fc (fun θ => a θ * Real.sin θ) m) * Complex.I_sq
  rw [hS']
  push_cast
  linear_combination
    (-(Complex.I * (π : ℂ) * (P.K : ℂ) * fc a (m - 1))) * hM
    + ((Complex.I * (π : ℂ) * (P.K : ℂ) * fc a (m + 1))) * hMc
    + (-((π : ℂ) * (P.K : ℂ) * ((Mv v).im : ℂ) * (fc a (m - 1) + fc a (m + 1)))) * Complex.I_sq

/-- **Fourier coefficients of `Lop`** (all `m ∈ ℤ`, no mean-zero hypothesis):
`(L u)^k_m = -(m²/2) û_m - i m [δωᵏ û_m + (iκ M_q) û_{m-1} - (iκ conj M_q) û_{m+1}
  + iκ M_u q̂ᵏ_{m-1} - iκ conj M_u q̂ᵏ_{m+1}]`. -/
theorem fc_Lop {qv u : Idx P.d → ℝ → ℝ} (hq : SmoothPer P qv) (hu : SmoothPer P u) (δ : ℝ)
    (k : Idx P.d) (m : ℤ) :
    fc (Lop P δ qv u k) m =
      -((m : ℂ) ^ 2 / 2) * fc (u k) m - Complex.I * (m : ℂ) *
        (((δ * P.ω k : ℝ) : ℂ) * fc (u k) m
          + (Complex.I * (Prof.κ P : ℂ) * Mv qv * fc (u k) (m - 1)
              - Complex.I * (Prof.κ P : ℂ) * conj (Mv qv) * fc (u k) (m + 1))
          + (Complex.I * (Prof.κ P : ℂ) * Mv u * fc (qv k) (m - 1)
              - Complex.I * (Prof.κ P : ℂ) * conj (Mv u) * fc (qv k) (m + 1))) := by
  have hqc : ∀ j, Continuous (qv j) := fun j => (hq j).cont
  have huc : ∀ j, Continuous (u j) := fun j => (hu j).cont
  have hF1 : SPer (fun t => u k t * (δ * P.ω k + Jstar P qv t)) :=
    (hu k).mul ((SPer.const _).add (SPer.jstar hq))
  have hF2 : SPer (fun t => qv k t * Jstar P u t) := (hq k).mul (SPer.jstar hu)
  have e : Lop P δ qv u k = fun θ =>
      (1 / 2 : ℝ) * _root_.deriv (_root_.deriv (u k)) θ
        - _root_.deriv (fun t => u k t * (δ * P.ω k + Jstar P qv t)) θ
        - _root_.deriv (fun t => qv k t * Jstar P u t) θ := rfl
  rw [e, fc_sub (((hu k).deriv.deriv.const_mul _).sub hF1.deriv).cont hF2.deriv.cont,
    fc_sub ((hu k).deriv.deriv.const_mul _).cont hF1.deriv.cont, fc_const_mul,
    fc_deriv (hu k).deriv, fc_deriv (hu k), fc_deriv hF1, fc_deriv hF2]
  have e1 : fc (fun t => u k t * (δ * P.ω k + Jstar P qv t)) m =
      ((δ * P.ω k : ℝ) : ℂ) * fc (u k) m + fc (fun θ => u k θ * Jstar P qv θ) m := by
    have : (fun t => u k t * (δ * P.ω k + Jstar P qv t)) =
        fun t => (δ * P.ω k) * u k t + u k t * Jstar P qv t := funext fun t => by ring
    rw [this, fc_add (f := fun t => (δ * P.ω k) * u k t) (g := fun t => u k t * Jstar P qv t)
      (continuous_const.mul (huc k)) ((huc k).mul (Jstar_contDiff P hqc).continuous),
      fc_const_mul (δ * P.ω k) (u k)]
  rw [e1, fc_mul_Jstar (huc k) hqc m, fc_mul_Jstar (hqc k) huc m]
  push_cast
  linear_combination ((1 / 2 : ℂ) * (m : ℂ) ^ 2 * fc (u k) m) * Complex.I_sq

/-! ## Coefficient calculus on `Hd P` -/

lemma Hd_ext_coeff {τ : ℝ} {x y : Hd P} (h : ∀ k n, Hd.coeff P τ x k n = Hd.coeff P τ y k n) :
    x = y := by
  ext k n
  rw [rep_eq τ x k n, rep_eq τ y k n, h k n]

lemma coeff_add (τ : ℝ) (x y : Hd P) (k : Idx P.d) (n : ℕ) :
    Hd.coeff P τ (x + y) k n = Hd.coeff P τ x k n + Hd.coeff P τ y k n := by
  rw [coeff_eq, coeff_eq, coeff_eq, hd_add_apply]; ring

lemma coeff_smulR (τ : ℝ) (r : ℝ) (x : Hd P) (k : Idx P.d) (n : ℕ) :
    Hd.coeff P τ (r • x) k n = (r : ℂ) * Hd.coeff P τ x k n := by
  rw [coeff_eq, coeff_eq, hd_smulR_apply]; ring

lemma coeff_inclH (s t : ℝ) (h : t ≤ s) (x : Hd P) (k : Idx P.d) (n : ℕ) :
    Hd.coeff P t (inclH P s t h x) k n = Hd.coeff P s x k n := by
  have := coeff_incl s t h (WithLp.ofLp x k) n
  simp only [Hd.coeff, inclH, mapH_apply, this]

lemma coeff_funH_shift {u : Idx P.d → ℝ → ℝ} (hu : SmoothPer P u) (s t : ℝ) (k : Idx P.d)
    (n : ℕ) :
    Hd.coeff P t (funH P s u hu) k n = ((freq n ^ (s - t) : ℝ) : ℂ) * fc (u k) ((n : ℤ) + 1) := by
  have hf := freq_pos n
  have h : ((freq n ^ (-t) : ℝ) : ℂ) * ((freq n ^ s : ℝ) : ℂ) = ((freq n ^ (s - t) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add hf]; ring_nf
  have hl : ((Real.sqrt (P.lam k) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (P.lam_pos k)).ne'
  rw [coeff_eq, funH_apply hu]
  rw [← h]; field_simp

lemma Mfun_funH {u : Idx P.d → ℝ → ℝ} (hu : SmoothPer P u) (σ : ℝ) :
    Mfun σ (funH P σ u hu) = Mv u := by
  unfold Mfun Mv
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coeff_funH hu]; simp

/-- **(i) `L_δ` on smooth data.** The Fourier-coefficient operator `Lop_H` is the linearisation
`Lop` of `Linear.lean` (the one in the `generator` field of `LinearInputsFor`):
`L_δ (funH σ u) = funH (σ-2) (Lop u)` for smooth mean-zero `u`. -/
theorem Lop_H_funH {qv u : Idx P.d → ℝ → ℝ} (hq : SmoothPer P qv) (hu : SmoothPer P u)
    (hmean : ∀ k, ∫ θ in (0 : ℝ)..(2 * π), u k θ = 0) (δ σ : ℝ) :
    (Prof.ofSmooth hq).Lop_H δ σ (funH P σ u hu) =
      funH P (σ - 2) (Lop P δ qv u) (SmoothPer.lop hq hu δ) := by
  refine Hd_ext_coeff (τ := σ - 2) fun k n => ?_
  rw [coeff_funH (SmoothPer.lop hq hu δ), fc_Lop hq hu δ k ((n : ℤ) + 1)]
  simp only [Prof.Lop_H, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.id_apply]
  rw [coeff_add, coeff_smulR, coeff_inclH, coeff_funH_shift hu σ (σ - 2),
    Prof.coeff_Bop, Mfun_funH hu]
  simp only [coeff_funH hu]
  have h0 : fc (u k) 0 = 0 := fc_zero_mode (hmean k)
  have hs : ((freq n ^ (σ - (σ - 2)) : ℝ) : ℂ) = (freq n : ℂ) ^ 2 := by
    rw [show σ - (σ - 2) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; push_cast; ring
  have hm : (((n : ℤ) + 1 : ℤ) : ℂ) = (freq n : ℂ) := by simpa using cast_idx_c n
  have e1 : ((n : ℤ) + 1 - 1 = (n : ℤ)) := by ring
  have e2 : (n : ℤ) + 1 + 1 = (((n + 1 : ℕ) : ℤ) + 1) := by push_cast; ring
  rw [e1, e2, hm, hs]
  have hsh : (if n = 0 then (0 : ℂ) else fc (u k) (((n - 1 : ℕ) : ℤ) + 1)) = fc (u k) (n : ℤ) := by
    by_cases hn : n = 0
    · subst hn; simp [h0]
    · rw [if_neg hn]; congr 1; omega
  rw [hsh]
  simp only [Prof.ofSmooth, Prof.g1, Prof.gm1, Prof.Mq, Mv]
  push_cast
  ring

/-! ## The adjoint -/

/-- The mean-field source of `L*`: `w = ∑ᵢ λᵢ qⁱ ∂vⁱ`. -/
def wsrc (qv v : Idx P.d → ℝ → ℝ) : ℝ → ℝ := fun t => ∑ i, P.lam i * (qv i t * _root_.deriv (v i) t)

lemma SPer.wsrc {qv v : Idx P.d → ℝ → ℝ} (hq : SmoothPer P qv) (hv : SmoothPer P v) :
    SPer (wsrc qv v) :=
  SPer.sum _ fun i _ => (SPer.const _).mul ((hq i).mul (hv i).deriv)

lemma fc_mul_sin_pos (c : ℝ) (n : ℕ) :
    fc (fun θ => c * Real.sin θ) ((n : ℤ) + 1) =
      if n = 0 then (c : ℂ) / (2 * Complex.I) else 0 := by
  have h := fc_mul_sin (f := fun _ => c) continuous_const ((n : ℤ) + 1)
  rw [fc_const, fc_const] at h
  have e : (fun θ : ℝ => c * Real.sin θ) = fun θ => (fun _ => c) θ * Real.sin θ := rfl
  rw [e]
  have hi : (2 * Complex.I) ≠ 0 := by simp
  by_cases hn : n = 0
  · subst hn
    rw [if_pos rfl]
    refine eq_div_of_mul_eq hi ?_
    simpa using h
  · have h1 : (n : ℤ) + 1 - 1 ≠ 0 := by omega
    have h2 : (n : ℤ) + 1 + 1 ≠ 0 := by omega
    simp only [if_neg h1, if_neg h2, sub_zero] at h
    rw [if_neg hn]
    exact (mul_eq_zero.mp h).resolve_right hi

lemma fc_mul_cos_pos (c : ℝ) (n : ℕ) :
    fc (fun θ => c * Real.cos θ) ((n : ℤ) + 1) = if n = 0 then (c : ℂ) / 2 else 0 := by
  have h := fc_mul_cos (f := fun _ => c) continuous_const ((n : ℤ) + 1)
  rw [fc_const, fc_const] at h
  have e : (fun θ : ℝ => c * Real.cos θ) = fun θ => (fun _ => c) θ * Real.cos θ := rfl
  rw [e, h]
  by_cases hn : n = 0
  · subst hn; simp
  · have h1 : (n : ℤ) + 1 - 1 ≠ 0 := by omega
    have h2 : (n : ℤ) + 1 + 1 ≠ 0 := by omega
    simp [if_neg h1, if_neg h2, hn]

/-- **Fourier coefficients of `Ladj`** at the modes `m = n + 1 ≥ 1`. -/
theorem fc_Ladj {qv v : Idx P.d → ℝ → ℝ} (hq : SmoothPer P qv) (hv : SmoothPer P v) (δ : ℝ)
    (k : Idx P.d) (n : ℕ) :
    fc (Ladj P δ qv v k) ((n : ℤ) + 1) =
      -((((n : ℤ) + 1 : ℤ) : ℂ) ^ 2 / 2) * fc (v k) ((n : ℤ) + 1)
        + Complex.I * (((n : ℤ) + 1 : ℤ) : ℂ) * ((δ * P.ω k : ℝ) : ℂ) * fc (v k) ((n : ℤ) + 1)
        + Complex.I * (Prof.κ P : ℂ) * Mv qv *
            (Complex.I * (((n : ℤ) + 1 - 1 : ℤ) : ℂ) * fc (v k) ((n : ℤ) + 1 - 1))
        - Complex.I * (Prof.κ P : ℂ) * conj (Mv qv) *
            (Complex.I * (((n : ℤ) + 1 + 1 : ℤ) : ℂ) * fc (v k) ((n : ℤ) + 1 + 1))
        - (if n = 0 then (P.K / 2 : ℝ) * (Complex.I *
            ((∫ t in (0 : ℝ)..(2 * π), Real.cos t * wsrc qv v t : ℝ) : ℂ) +
            ((∫ t in (0 : ℝ)..(2 * π), Real.sin t * wsrc qv v t : ℝ) : ℂ)) else 0) := by
  have hqc : ∀ j, Continuous (qv j) := fun j => (hq j).cont
  have hw : SPer (wsrc qv v) := SPer.wsrc hq hv
  have hF : SPer (fun t => (δ * P.ω k + Jstar P qv t) * _root_.deriv (v k) t) :=
    ((SPer.const _).add (SPer.jstar hq)).mul (hv k).deriv
  have hJ : SPer (Jc P.K (wsrc qv v)) := SPer.jc P.K hw.cont
  have e : Ladj P δ qv v k = fun θ =>
      ((1 / 2 : ℝ) * _root_.deriv (_root_.deriv (v k)) θ +
        (δ * P.ω k + Jstar P qv θ) * _root_.deriv (v k) θ) - Jc P.K (wsrc qv v) θ := rfl
  have eJ : Jc P.K (wsrc qv v) = fun θ =>
      (P.K * ∫ t in (0 : ℝ)..(2 * π), Real.sin t * wsrc qv v t) * Real.cos θ +
        (-P.K * ∫ t in (0 : ℝ)..(2 * π), Real.cos t * wsrc qv v t) * Real.sin θ := by
    funext θ; rw [Jc_eq P.K hw.cont]; ring
  have eF : (fun t => (δ * P.ω k + Jstar P qv t) * _root_.deriv (v k) t) = fun t =>
      (δ * P.ω k) * _root_.deriv (v k) t + _root_.deriv (v k) t * Jstar P qv t :=
    funext fun t => by ring
  have hdv : Continuous (_root_.deriv (v k)) := (hv k).deriv.cont
  rw [e, fc_sub (((hv k).deriv.deriv.const_mul _).add hF).cont hJ.cont,
    fc_add ((hv k).deriv.deriv.const_mul _).cont hF.cont, fc_const_mul, fc_deriv (hv k).deriv,
    fc_deriv (hv k)]
  rw [eF, fc_add (f := fun t => (δ * P.ω k) * _root_.deriv (v k) t)
    (g := fun t => _root_.deriv (v k) t * Jstar P qv t) (continuous_const.mul hdv)
    (hdv.mul (Jstar_contDiff P hqc).continuous), fc_const_mul (δ * P.ω k) (_root_.deriv (v k)),
    fc_mul_Jstar hdv hqc, fc_deriv (hv k), fc_deriv (hv k), fc_deriv (hv k)]
  rw [eJ, fc_add (f := fun θ => (P.K * ∫ t in (0 : ℝ)..(2 * π), Real.sin t * wsrc qv v t) * Real.cos θ)
    (g := fun θ => (-P.K * ∫ t in (0 : ℝ)..(2 * π), Real.cos t * wsrc qv v t) * Real.sin θ)
    (continuous_const.mul Real.continuous_cos) (continuous_const.mul Real.continuous_sin),
    fc_mul_cos_pos, fc_mul_sin_pos]
  by_cases hn : n = 0
  · subst hn
    simp only [if_true]
    push_cast
    simp only [div_eq_mul_inv, mul_inv, Complex.inv_I]
    linear_combination ((1 / 2 : ℂ) * fc (v k) 1) * Complex.I_sq
  · simp only [if_neg hn]
    push_cast
    linear_combination ((1 / 2 : ℂ) * ((n : ℂ) + 1) ^ 2 * fc (v k) ((n : ℤ) + 1)) * Complex.I_sq

/-- The smooth vector `-(qᵏ cos)'` (test function of the cosine moment). -/
def accos (qv : Idx P.d → ℝ → ℝ) : Idx P.d → ℝ → ℝ :=
  fun k θ => (-1 : ℝ) * _root_.deriv (fun t => qv k t * Real.cos t) θ

/-- The smooth vector `-(qᵏ sin)'`. -/
def acsin (qv : Idx P.d → ℝ → ℝ) : Idx P.d → ℝ → ℝ :=
  fun k θ => (-1 : ℝ) * _root_.deriv (fun t => qv k t * Real.sin t) θ

lemma SPer.qcos {qv : Idx P.d → ℝ → ℝ} (hq : SmoothPer P qv) (k : Idx P.d) :
    SPer (fun t => qv k t * Real.cos t) :=
  (hq k).mul ⟨fun n => Real.contDiff_cos, fun x => by simp [Real.cos_add_two_pi]⟩

lemma SPer.qsin {qv : Idx P.d → ℝ → ℝ} (hq : SmoothPer P qv) (k : Idx P.d) :
    SPer (fun t => qv k t * Real.sin t) :=
  (hq k).mul ⟨fun n => Real.contDiff_sin, fun x => by simp [Real.sin_add_two_pi]⟩

lemma smooth_accos {qv : Idx P.d → ℝ → ℝ} (hq : SmoothPer P qv) : SmoothPer P (accos qv) :=
  fun k => ((SPer.qcos hq k).deriv).const_mul (-1)

lemma smooth_acsin {qv : Idx P.d → ℝ → ℝ} (hq : SmoothPer P qv) : SmoothPer P (acsin qv) :=
  fun k => ((SPer.qsin hq k).deriv).const_mul (-1)

lemma rpow_mul_rpow_one_sub (n : ℕ) (σ : ℝ) :
    ((freq n ^ (-(-σ)) : ℝ) : ℂ) * ((freq n ^ (1 - σ) : ℝ) : ℂ) = (freq n : ℂ) := by
  have hf := freq_pos n
  rw [← Complex.ofReal_mul, ← Real.rpow_add hf, neg_neg, show σ + (1 - σ) = 1 by ring,
    Real.rpow_one]

lemma fc_accos {qv : Idx P.d → ℝ → ℝ} (hq : SmoothPer P qv) (k : Idx P.d) (m : ℤ) :
    fc (accos qv k) m = -(Complex.I * (m : ℂ)) * ((fc (qv k) (m - 1) + fc (qv k) (m + 1)) / 2) := by
  have : accos qv k = fun θ => (-1 : ℝ) * _root_.deriv (fun t => qv k t * Real.cos t) θ := rfl
  rw [this, fc_const_mul, fc_deriv (SPer.qcos hq k), fc_mul_cos (hq k).cont]
  push_cast; ring

lemma fc_acsin {qv : Idx P.d → ℝ → ℝ} (hq : SmoothPer P qv) (k : Idx P.d) (m : ℤ) :
    fc (acsin qv k) m = -((m : ℂ) / 2) * (fc (qv k) (m - 1) - fc (qv k) (m + 1)) := by
  have : acsin qv k = fun θ => (-1 : ℝ) * _root_.deriv (fun t => qv k t * Real.sin t) θ := rfl
  have hS := fc_mul_sin (hq k).cont m
  rw [this, fc_const_mul, fc_deriv (SPer.qsin hq k)]
  push_cast
  linear_combination (-(m : ℂ) / 2) * hS

lemma Yc_eq_funH {qv : Idx P.d → ℝ → ℝ} (hq : SmoothPer P qv) (σ : ℝ) :
    (Prof.ofSmooth hq).Yc σ = funH P (-σ) (accos qv) (smooth_accos hq) := by
  refine Hd_ext_coeff (τ := -σ) fun k n => ?_
  rw [coeff_funH, coeff_eq, Prof.Yc_apply, fc_accos hq]
  have hl : ((Real.sqrt (P.lam k) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (P.lam_pos k)).ne'
  have hm : (((n : ℤ) + 1 : ℤ) : ℂ) = (freq n : ℂ) := by simpa using cast_idx_c n
  have h1 := rpow_mul_rpow_one_sub n σ
  have e1 : (n : ℤ) + 1 + -1 = (n : ℤ) + 1 - 1 := by ring
  simp only [Prof.ofSmooth, e1, hm]
  rw [inv_mul_eq_iff_eq_mul₀ hl]
  linear_combination (-(1 : ℂ) / 2 * Complex.I * (fc (qv k) ((n : ℤ) + 1 - 1) + fc (qv k) ((n : ℤ) + 1 + 1))
    * (Real.sqrt (P.lam k) : ℂ)) * h1

lemma Ys_eq_funH {qv : Idx P.d → ℝ → ℝ} (hq : SmoothPer P qv) (σ : ℝ) :
    (Prof.ofSmooth hq).Ys σ = funH P (-σ) (acsin qv) (smooth_acsin hq) := by
  refine Hd_ext_coeff (τ := -σ) fun k n => ?_
  rw [coeff_funH, coeff_eq, Prof.Ys_apply, fc_acsin hq]
  have hl : ((Real.sqrt (P.lam k) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (P.lam_pos k)).ne'
  have hm : (((n : ℤ) + 1 : ℤ) : ℂ) = (freq n : ℂ) := by simpa using cast_idx_c n
  have h1 := rpow_mul_rpow_one_sub n σ
  have e1 : (n : ℤ) + 1 + -1 = (n : ℤ) + 1 - 1 := by ring
  simp only [Prof.ofSmooth, e1, hm]
  rw [inv_mul_eq_iff_eq_mul₀ hl]
  push_cast
  linear_combination (-(1 : ℂ) / 2 * (fc (qv k) ((n : ℤ) + 1 - 1) - fc (qv k) ((n : ℤ) + 1 + 1))
    * (Real.sqrt (P.lam k) : ℂ)) * h1

lemma integral_cosmom {qv v : Idx P.d → ℝ → ℝ} (hq : SmoothPer P qv) (hv : SmoothPer P v) :
    ∫ t in (0 : ℝ)..(2 * π), Real.cos t * wsrc qv v t =
      ∑ k, P.lam k * ∫ θ in (0 : ℝ)..(2 * π), accos qv k θ * v k θ := by
  have hc : ∀ i, Continuous fun t => P.lam i * ((qv i t * Real.cos t) * _root_.deriv (v i) t) :=
    fun i => continuous_const.mul (((hq i).cont.mul Real.continuous_cos).mul (hv i).deriv.cont)
  have e : (fun t => Real.cos t * wsrc qv v t) = fun t =>
      ∑ i, P.lam i * ((qv i t * Real.cos t) * _root_.deriv (v i) t) := by
    funext t; unfold wsrc; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e, intervalIntegral.integral_finsetSum fun i _ => (hc i).intervalIntegrable _ _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_const_mul]
  congr 1
  have := (SPer.qcos hq i).integral_deriv_mul (hv i)
  have e2 : ∫ θ in (0 : ℝ)..(2 * π), accos qv i θ * v i θ =
      -∫ θ in (0 : ℝ)..(2 * π), _root_.deriv (fun t => qv i t * Real.cos t) θ * v i θ := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun θ _ => by simp [accos]
  rw [e2, this]; ring

lemma integral_sinmom {qv v : Idx P.d → ℝ → ℝ} (hq : SmoothPer P qv) (hv : SmoothPer P v) :
    ∫ t in (0 : ℝ)..(2 * π), Real.sin t * wsrc qv v t =
      ∑ k, P.lam k * ∫ θ in (0 : ℝ)..(2 * π), acsin qv k θ * v k θ := by
  have hc : ∀ i, Continuous fun t => P.lam i * ((qv i t * Real.sin t) * _root_.deriv (v i) t) :=
    fun i => continuous_const.mul (((hq i).cont.mul Real.continuous_sin).mul (hv i).deriv.cont)
  have e : (fun t => Real.sin t * wsrc qv v t) = fun t =>
      ∑ i, P.lam i * ((qv i t * Real.sin t) * _root_.deriv (v i) t) := by
    funext t; unfold wsrc; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e, intervalIntegral.integral_finsetSum fun i _ => (hc i).intervalIntegrable _ _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_const_mul]
  congr 1
  have := (SPer.qsin hq i).integral_deriv_mul (hv i)
  have e2 : ∫ θ in (0 : ℝ)..(2 * π), acsin qv i θ * v i θ =
      -∫ θ in (0 : ℝ)..(2 * π), _root_.deriv (fun t => qv i t * Real.sin t) θ * v i θ := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun θ _ => by simp [acsin]
  rw [e2, this]; ring

lemma inner_Yc {qv v : Idx P.d → ℝ → ℝ} (hq : SmoothPer P qv) (hv : SmoothPer P v)
    (hmean : ∀ k, ∫ θ in (0 : ℝ)..(2 * π), v k θ = 0) (σ : ℝ) :
    4 * π * inner ℝ ((Prof.ofSmooth hq).Yc σ) (funH P σ v hv) =
      ∫ t in (0 : ℝ)..(2 * π), Real.cos t * wsrc qv v t := by
  rw [Yc_eq_funH, inner_funH_funH_lvl σ (smooth_accos hq) hv hmean, integral_cosmom hq hv]

lemma inner_Ys {qv v : Idx P.d → ℝ → ℝ} (hq : SmoothPer P qv) (hv : SmoothPer P v)
    (hmean : ∀ k, ∫ θ in (0 : ℝ)..(2 * π), v k θ = 0) (σ : ℝ) :
    4 * π * inner ℝ ((Prof.ofSmooth hq).Ys σ) (funH P σ v hv) =
      ∫ t in (0 : ℝ)..(2 * π), Real.sin t * wsrc qv v t := by
  rw [Ys_eq_funH, inner_funH_funH_lvl σ (smooth_acsin hq) hv hmean, integral_sinmom hq hv]

/-- **(i) `L*_δ` on smooth data**: `L*_δ (funH σ v) = funH (σ-2) (Ladj v)` for smooth mean-zero `v`
(`Ladj` of `Linear.lean`, the one in `generator_adj`). -/
theorem Ladj_H_funH {qv v : Idx P.d → ℝ → ℝ} (hq : SmoothPer P qv) (hv : SmoothPer P v)
    (hmean : ∀ k, ∫ θ in (0 : ℝ)..(2 * π), v k θ = 0) (δ σ : ℝ) :
    (Prof.ofSmooth hq).Ladj_H δ σ (funH P σ v hv) =
      funH P (σ - 2) (Ladj P δ qv v) (SmoothPer.ladj hq hv δ) := by
  refine Hd_ext_coeff (τ := σ - 2) fun k n => ?_
  rw [coeff_funH (SmoothPer.ladj hq hv δ), fc_Ladj hq hv δ k n]
  simp only [Prof.Ladj_H, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.id_apply]
  rw [coeff_add, coeff_smulR, coeff_inclH, coeff_funH_shift hv σ (σ - 2), Prof.coeff_Badj]
  have hY : (inner ℝ ((Prof.ofSmooth hq).Yc σ) (funH P σ v hv) : ℝ) =
      (∫ t in (0 : ℝ)..(2 * π), Real.cos t * wsrc qv v t) / (4 * π) := by
    rw [eq_div_iff (by positivity), mul_comm]; exact inner_Yc hq hv hmean σ
  have hS : (inner ℝ ((Prof.ofSmooth hq).Ys σ) (funH P σ v hv) : ℝ) =
      (∫ t in (0 : ℝ)..(2 * π), Real.sin t * wsrc qv v t) / (4 * π) := by
    rw [eq_div_iff (by positivity), mul_comm]; exact inner_Ys hq hv hmean σ
  simp only [coeff_funH hv]
  rw [hY, hS]
  have hs : ((freq n ^ (σ - (σ - 2)) : ℝ) : ℂ) = (freq n : ℂ) ^ 2 := by
    rw [show σ - (σ - 2) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; push_cast; ring
  have hm : (((n : ℤ) + 1 : ℤ) : ℂ) = (freq n : ℂ) := by simpa using cast_idx_c n
  have hm1 : (((n : ℤ) + 1 - 1 : ℤ) : ℂ) = (n : ℂ) := by push_cast; ring
  have hm2 : (((n : ℤ) + 1 + 1 : ℤ) : ℂ) = (freq (n + 1) : ℂ) := by
    simp [freq]
  have e1 : (n : ℤ) + 1 - 1 = (n : ℤ) := by ring
  have e2 : (n : ℤ) + 1 + 1 = (((n + 1 : ℕ) : ℤ) + 1) := by push_cast; ring
  have hsh : (if n = 0 then (0 : ℂ) else (n : ℂ) * fc (v k) (((n - 1 : ℕ) : ℤ) + 1)) =
      (n : ℂ) * fc (v k) (n : ℤ) := by
    by_cases hn : n = 0
    · subst hn; simp
    · rw [if_neg hn]; congr 2; omega
  rw [hsh, hs, hm, hm1, hm2, e1, e2]
  simp only [Prof.ofSmooth, Prof.g1, Prof.gm1, Prof.Mq, Mv]
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  by_cases hn : n = 0
  · subst hn
    simp only [if_true]
    unfold Prof.κ
    push_cast
    field_simp
    ring
  · simp only [if_neg hn]
    push_cast
    ring

/-! ## Duality on smooth data -/

lemma _root_.Kuramoto.SPer.smooth2 {f : ℝ → ℝ} (h : SPer f) : Smooth2 f := ⟨h.cd 2, h.per⟩

/-- **(iii) Duality `⟨L u, φ⟩ = ⟨u, L* φ⟩`** on smooth mean-zero data, for the real inner product
of `Hd P` (the `λ`-weighted `H^{-τ}`–`H^τ` pairing, `Pairing.lean`): `u` is read at level `σ`,
`φ` at level `2 - σ`, `L u` at level `σ - 2`, `L*φ` at level `-σ`. -/
theorem duality_smooth {qv u φ : Idx P.d → ℝ → ℝ} (hq : SmoothPer P qv) (hu : SmoothPer P u)
    (hφ : SmoothPer P φ) (hmu : ∀ k, ∫ θ in (0 : ℝ)..(2 * π), u k θ = 0)
    (hmφ : ∀ k, ∫ θ in (0 : ℝ)..(2 * π), φ k θ = 0) (δ σ : ℝ) :
    inner ℝ ((Prof.ofSmooth hq).Lop_H δ σ (funH P σ u hu)) (funH P (2 - σ) φ hφ) =
      inner ℝ (funH P σ u hu) ((Prof.ofSmooth hq).Ladj_H δ (2 - σ) (funH P (2 - σ) φ hφ)) := by
  rw [Lop_H_funH hq hu hmu, Ladj_H_funH hq hφ hmφ]
  have h1 := inner_funH_funH_lvl (P := P) (2 - σ) (SmoothPer.lop hq hu δ) hφ hmφ
  have h2 := inner_funH_funH_lvl (P := P) σ (SmoothPer.ladj hq hφ δ) hu hmu
  rw [show -(2 - σ) = σ - 2 by ring] at h1
  rw [show 2 - σ - 2 = -σ by ring]
  have h3 : wpair P (Lop P δ qv u) φ = wpair P u (Ladj P δ qv φ) :=
    Lop_adjoint P δ (fun k => (hq k).smooth2) (fun k => (hu k).smooth2) (fun k => (hφ k).smooth2)
  have h4 : ∑ k, P.lam k * ∫ θ in (0 : ℝ)..(2 * π), Lop P δ qv u k θ * φ k θ =
      ∑ k, P.lam k * ∫ θ in (0 : ℝ)..(2 * π), Ladj P δ qv φ k θ * u k θ := by
    have := h3
    unfold wpair at this
    rw [this]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1; congr 1; funext θ; ring
  have h5 : 4 * π * inner ℝ (funH P (σ - 2) (Lop P δ qv u) (SmoothPer.lop hq hu δ)) (funH P (2 - σ) φ hφ) =
      4 * π * inner ℝ (funH P (-σ) (Ladj P δ qv φ) (SmoothPer.ladj hq hφ δ)) (funH P σ u hu) := by
    rw [h1, h2]; exact h4
  have h6 := mul_left_cancel₀ (by positivity : (4 * π : ℝ) ≠ 0) h5
  exact h6.trans (real_inner_comm _ _)

/-! ## Matching the fields of `LinearInputsFor` (`generator`, `generator_adj`, `dual`) -/

/-- The profile data of the rotated stationary profile `q_ψ = rotv ψ q` used by `generator`. -/
def profRot (δ r ψ : ℝ) : Prof P :=
  Prof.ofSmooth ((smoothPer_qvec (P := P) δ (2 * P.K * r)).rot_vec ψ)

/-- **Shape of `generator`**: with data at level `s + 2` and result at level `s` the concrete `L_ψ`
is `funH s (Lop (rotv ψ q) u)`, exactly the right-hand side of the field `generator`. -/
theorem generator_form (δ r ψ s : ℝ) {u : Idx P.d → ℝ → ℝ} (hu : SmoothPer P u)
    (hmean : ∀ k, ∫ θ in (0 : ℝ)..(2 * π), u k θ = 0) :
    (profRot (P := P) δ r ψ).Lop_H δ (s + 2) (funH P (s + 2) u hu) =
      funH P s (Lop P δ (rotv P ψ (qvec P δ (2 * P.K * r))) u)
        (SmoothPer.lop ((smoothPer_qvec δ _).rot_vec ψ) hu δ) := by
  have h := Lop_H_funH ((smoothPer_qvec (P := P) δ (2 * P.K * r)).rot_vec ψ) hu hmean δ (s + 2)
  rw [add_sub_cancel_right] at h
  exact h

/-- **Shape of `generator_adj`**: data at level `s + 2`, result at level `s`. -/
theorem generator_adj_form (δ r ψ s : ℝ) {v : Idx P.d → ℝ → ℝ} (hv : SmoothPer P v)
    (hmean : ∀ k, ∫ θ in (0 : ℝ)..(2 * π), v k θ = 0) :
    (profRot (P := P) δ r ψ).Ladj_H δ (s + 2) (funH P (s + 2) v hv) =
      funH P s (Ladj P δ (rotv P ψ (qvec P δ (2 * P.K * r))) v)
        (SmoothPer.ladj ((smoothPer_qvec δ _).rot_vec ψ) hv δ) := by
  have h := Ladj_H_funH ((smoothPer_qvec (P := P) δ (2 * P.K * r)).rot_vec ψ) hv hmean δ (s + 2)
  rw [add_sub_cancel_right] at h
  exact h

end T1
end Kuramoto
