module

public import KuramotoLean.T1.PerturbBootstrap
public import KuramotoLean.T1.PerturbModes
public import KuramotoLean.T1.PerturbFourier
public import KuramotoLean.T1.SpectrumEnergyOrbit
public import Mathlib.Analysis.Calculus.SmoothSeries

/-! # T1-6: smooth representatives of adjoint kernel vectors

The second-order diagonal term and the order-one perturbation lift a kernel
vector by one Sobolev level. Iteration makes its Fourier series differentiable
term by term to every order.
-/

@[expose] public section

noncomputable section

open Real Set AddCircle MeasureTheory intervalIntegral
open scoped ComplexConjugate

namespace Kuramoto.T1

variable {P : Params}

private lemma kernel_summable (δ r : ℝ) (w : Hd P)
    (hw : (profRot (P := P) δ r 0).Ladj_H δ 3 w = 0)
    (k : Idx P.d) (p : ℕ) :
    Summable fun n : ℕ => freq n ^ p * ‖Hd.coeff P 3 w k n‖ := by
  obtain ⟨v, hv, -⟩ := adjoint_kernel_lift_nat δ r 0 w hw p
  let M := (Real.sqrt (P.lam k))⁻¹ * ‖v‖
  have hs : Summable fun n : ℕ => M * freq n ^ (-3 : ℝ) := by
    apply Summable.mul_left
    convert summable_freq_rpow (by norm_num : (-3/2 : ℝ) < -1/2) using 1
    norm_num
  apply Summable.of_nonneg_of_le (fun n => by positivity [freq_pos n]) _ hs
  intro n
  rw [← hv, coeff_inclH, coeff_eq, norm_mul, norm_mul, norm_inv, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    abs_of_nonneg (Real.rpow_nonneg (freq_pos n).le _)]
  have hn := (lp.norm_apply_le_norm (by norm_num) (WithLp.ofLp v k) n).trans (PiLp.norm_apply_le v k)
  calc
    _ ≤ freq n ^ p * ((Real.sqrt (P.lam k))⁻¹ * (freq n ^ (-(3 + (p : ℝ))) * ‖v‖)) := by gcongr <;> positivity [freq_pos n]
    _ = _ := by
      have hpow : (freq n ^ p : ℝ) * freq n ^ (-(3 + (p : ℝ))) = freq n ^ (-3 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add (freq_pos n)]; congr 1; ring
      dsimp [M]
      rw [← hpow]
      ring

/-- Complex Fourier synthesis on the universal cover of the circle. -/
private def series (a : ℤ → ℂ) (θ : ℝ) := ∑' m, a m * eN (-m) θ

private def diffMode (a : ℤ → ℂ) (m : ℤ) := a m * ((m : ℂ) * Complex.I)

private lemma norm_diffMode (a : ℤ → ℂ) (m : ℤ) :
    ‖diffMode a m‖ = |(m : ℝ)| * ‖a m‖ := by
  simp [diffMode, Complex.norm_intCast, mul_comm]

private def Rapid (a : ℤ → ℂ) := ∀ p : ℕ, Summable (fun m : ℤ => |(m:ℝ)| ^ p * ‖a m‖)

private lemma rapid_diff {a : ℤ → ℂ} (ha : Rapid a) : Rapid (diffMode a) := by
  intro p
  simpa only [norm_diffMode, pow_succ, mul_assoc] using ha (p+1)

private lemma deriv_series {a : ℤ → ℂ} (ha : Rapid a) (θ : ℝ) :
    HasDerivAt (series a) (series (diffMode a) θ) θ := by
  have hn : Summable (fun m => ‖a m‖) := by simpa using ha 0
  have hd : Summable (fun m => ‖diffMode a m‖) := by simpa using rapid_diff ha 0
  exact hasDerivAt_tsum (g := fun m θ => a m * eN (-m) θ)
    (g' := fun m θ => diffMode a m * eN (-m) θ) (y₀ := (0 : ℝ)) hd (by
    intro m y
    convert (eN_hasDerivAt (-m) y).const_mul (a m) using 1
    simp [diffMode, mul_assoc]) (by intro m y; simp [norm_eN]) (by
      apply Summable.of_norm
      simpa [norm_mul, norm_eN] using hn) θ

private lemma contDiff_series (n : ℕ) {a : ℤ → ℂ} (ha : Rapid a) :
    ContDiff ℝ n (series a) := by
  induction n generalizing a with
  | zero =>
    exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun θ => (deriv_series ha θ).continuousAt)
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨fun θ => (deriv_series ha θ).differentiableAt, by simp, ?_⟩
    rw [show _root_.deriv (series a) = series (diffMode a) from funext fun θ => (deriv_series ha θ).deriv]
    exact ih (rapid_diff ha)

private lemma series_real {a : ℤ → ℂ} (h : ∀ m, a (-m) = conj (a m)) (θ : ℝ) :
    ((series a θ).re : ℂ) = series a θ := by
  apply Complex.conj_eq_iff_re.mp
  unfold series
  rw [Complex.conj_tsum]
  calc
    _ = ∑' m : ℤ, a (-m) * eN (-(-m)) θ := by
      apply tsum_congr; intro m
      rw [map_mul, ← h, ← eN_neg]
    _ = _ := (Equiv.neg ℤ).tsum_eq (fun m => a m * eN (-m) θ)

private lemma smooth_series {a : ℤ → ℂ} (ha : Rapid a) :
    SPer (fun θ => (series a θ).re) := by
  refine ⟨fun n => Complex.reCLM.contDiff.comp (contDiff_series n ha), fun θ => ?_⟩
  simp [series, eN_periodic]

private lemma fc_series {a : ℤ → ℂ} (ha : Rapid a) (h : ∀ m, a (-m) = conj (a m)) (m : ℤ) :
    fc (fun θ => (series a θ).re) m = a m := by
  rw [← fourierCoeff_circC (smooth_series ha)]
  have he : ⇑(circC (smooth_series ha)) =
      (fun x : Circ => ∑' i : ℤ, fourier i x • a i) := by
    funext x
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
    change ((series a t).re : ℂ) = _
    rw [series_real h]
    apply tsum_congr
    intro i
    rw [← fourier_coe_eq_eN, neg_neg, smul_eq_mul, mul_comm]
  rw [he, fourierCoeff_tsum_fourier_smul (by simpa using ha 0)]

/-- Rapidly decreasing positive Fourier coefficients determine a smooth real
periodic representative with zero mean in each class. -/
theorem smooth_rep_of_rapid (P : Params) (s : ℝ) (w : Hd P)
    (hr : ∀ (k : Idx P.d) (p : ℕ),
      Summable (fun n : ℕ => freq n ^ p * ‖Hd.coeff P s w k n‖)) :
    ∃ (v : Idx P.d → ℝ → ℝ) (hv : SmoothPer P v),
      (∀ k, ∫ θ in (0 : ℝ)..(2 * π), v k θ = 0) ∧ funH P s v hv = w := by
  have he (k : Idx P.d) := extend_kernel_modes (Hd.coeff P s w k) (hr k)
  choose a ha hconj hrapid using he
  let f (k : Idx P.d) (θ : ℝ) := (series (a k) θ).re
  have hf : SmoothPer P f := fun k => smooth_series (hrapid k)
  have hemb : funH P s f hf = w := by
    apply Hd_ext_coeff (τ := s)
    intro k n
    rw [coeff_funH]
    exact (fc_series (hrapid k) (hconj k) _).trans (ha k n)
  have hv := meanZero_smooth hf
  have hvw := (funH_meanZero hf s).trans hemb
  exact ⟨meanZero f, hv, meanZero_integral hf, hvw⟩

/-- An adjoint kernel vector at level three has a real, smooth periodic
representative, whose adjoint image is constant in each frequency class. -/
theorem smooth_adjoint_kernel (P : Params) (δ r : ℝ) (w : Hd P)
    (hw : (profRot (P := P) δ r 0).Ladj_H δ 3 w = 0) :
    ∃ (v : Idx P.d → ℝ → ℝ) (hv : SmoothPer P v), funH P 3 v hv = w ∧
      ∃ c : Idx P.d → ℝ, ∀ k θ, Ladj P δ (qvec P δ (2*P.K*r)) v k θ = c k := by
  obtain ⟨v, hv, hmean, hvw⟩ := smooth_rep_of_rapid P 3 w (kernel_summable δ r w hw)
  refine ⟨v, hv, hvw, ?_⟩
  let hq := smoothPer_qvec (P := P) δ (2*P.K*r)
  apply funH_zero_constant P (3-2) (SmoothPer.ladj hq hv δ)
  rw [← Ladj_H_funH hq hv hmean, hvw, ← profRot_zero_phase]
  exact hw

end Kuramoto.T1
