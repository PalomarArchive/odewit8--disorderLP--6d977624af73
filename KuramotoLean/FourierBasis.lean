module

public import KuramotoLean.BlockNoise
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Fourier orthogonality and injectivity (block D4/D5)

Fourier test functions `cos(mθ) e_k`, `sin(mθ) e_k`; injectivity of `u ↦ (⟨u, funH h⟩)_h`.
(Split from `MildEquation` so that `Basis` can precede `MainTheorem`.)
-/

@[expose] public section

noncomputable section

namespace Kuramoto

open Set MeasureTheory Filter Topology Real
open scoped ComplexConjugate NNReal
open Weak

variable {P : Params}

/-! ## Fourier orthogonality -/

lemma integral_exp_int (k : ℤ) :
    ∫ θ in (0 : ℝ)..(2 * π), Complex.exp ((k : ℂ) * Complex.I * (θ : ℂ)) =
      if k = 0 then ((2 * π : ℝ) : ℂ) else 0 := by
  by_cases hk : k = 0
  · simp [hk]
  · have hc : (k : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast hk) Complex.I_ne_zero
    have := integral_exp_mul_complex (a := 0) (b := 2 * π) hc
    have e : Complex.exp ((k : ℂ) * Complex.I * (2 * (π : ℂ))) = 1 := by
      have : (k : ℂ) * Complex.I * (2 * (π : ℂ)) = (k : ℂ) * (2 * π * Complex.I) := by ring
      rw [this]; exact Complex.exp_int_mul_two_pi_mul_I k
    rw [if_neg hk]
    simpa [e] using this

lemma intInt_exp (k : ℤ) : IntervalIntegrable (fun θ : ℝ => Complex.exp ((k : ℂ) * Complex.I * (θ : ℂ)))
    volume 0 (2 * π) := (by fun_prop : Continuous fun θ : ℝ => Complex.exp ((k : ℂ) * Complex.I * (θ : ℂ))).intervalIntegrable _ _

lemma fc_cos_aux (n₀ n : ℕ) :
    ∫ θ in (0 : ℝ)..(2 * π), ((Real.cos (freq n₀ * θ) : ℝ) : ℂ) * eN ((n : ℤ) + 1) θ =
      (1 / 2 : ℂ) * ((if (n₀ : ℤ) - n = 0 then ((2 * π : ℝ) : ℂ) else 0) +
        (if -((n₀ : ℤ) + n + 2) = 0 then ((2 * π : ℝ) : ℂ) else 0)) := by
  have h : ∀ θ : ℝ, ((Real.cos (freq n₀ * θ) : ℝ) : ℂ) * eN ((n : ℤ) + 1) θ =
      (1 / 2 : ℂ) * (Complex.exp ((((n₀ : ℤ) - n : ℤ) : ℂ) * Complex.I * (θ : ℂ)) +
        Complex.exp (((-((n₀ : ℤ) + n + 2) : ℤ) : ℂ) * Complex.I * (θ : ℂ))) := by
    intro θ
    rw [Complex.ofReal_cos]
    have h2 := Complex.two_cos (((freq n₀ * θ : ℝ)) : ℂ)
    unfold eN
    have : Complex.cos (((freq n₀ * θ : ℝ)) : ℂ) = (1 / 2 : ℂ) * (2 * Complex.cos (((freq n₀ * θ : ℝ)) : ℂ)) := by ring
    rw [this, h2, mul_assoc, add_mul, ← Complex.exp_add, ← Complex.exp_add]
    congr 2 <;> (congr 1 <;> (push_cast; simp only [freq]; push_cast; ring))
  simp_rw [h]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (intInt_exp _) (intInt_exp _),
    integral_exp_int, integral_exp_int]

lemma fc_cos (n₀ n : ℕ) :
    fc (fun θ => Real.cos (freq n₀ * θ)) ((n : ℤ) + 1) = if n = n₀ then (1 / 2 : ℂ) else 0 := by
  unfold fc
  rw [fc_cos_aux]
  have h1 : ((n₀ : ℤ) - n = 0) ↔ n = n₀ := by omega
  have h2 : ¬ (-((n₀ : ℤ) + n + 2) = 0) := by omega
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  simp only [h1, h2, if_false, add_zero]
  by_cases hn : n = n₀
  · simp only [hn, if_true]
    push_cast; field_simp
  · simp [hn]

lemma fc_sin_aux (n₀ n : ℕ) :
    ∫ θ in (0 : ℝ)..(2 * π), ((Real.sin (freq n₀ * θ) : ℝ) : ℂ) * eN ((n : ℤ) + 1) θ =
      (-Complex.I / 2 : ℂ) * ((if (n₀ : ℤ) - n = 0 then ((2 * π : ℝ) : ℂ) else 0) -
        (if -((n₀ : ℤ) + n + 2) = 0 then ((2 * π : ℝ) : ℂ) else 0)) := by
  have h : ∀ θ : ℝ, ((Real.sin (freq n₀ * θ) : ℝ) : ℂ) * eN ((n : ℤ) + 1) θ =
      (-Complex.I / 2 : ℂ) * (Complex.exp ((((n₀ : ℤ) - n : ℤ) : ℂ) * Complex.I * (θ : ℂ)) -
        Complex.exp (((-((n₀ : ℤ) + n + 2) : ℤ) : ℂ) * Complex.I * (θ : ℂ))) := by
    intro θ
    rw [Complex.ofReal_sin]
    have h2 := Complex.two_sin (((freq n₀ * θ : ℝ)) : ℂ)
    unfold eN
    have : Complex.sin (((freq n₀ * θ : ℝ)) : ℂ) = (Complex.I / 2 : ℂ) *
        (Complex.exp (-(((freq n₀ * θ : ℝ)) : ℂ) * Complex.I) -
          Complex.exp ((((freq n₀ * θ : ℝ)) : ℂ) * Complex.I)) := by
      have : Complex.sin (((freq n₀ * θ : ℝ)) : ℂ) = (1 / 2 : ℂ) * (2 * Complex.sin (((freq n₀ * θ : ℝ)) : ℂ)) := by ring
      rw [this, h2]; ring
    rw [this, mul_assoc, sub_mul, ← Complex.exp_add, ← Complex.exp_add]
    have e1 : (-(((freq n₀ * θ : ℝ)) : ℂ) * Complex.I + -(((n : ℤ) + 1 : ℤ) : ℂ) * Complex.I * (θ : ℂ)) =
        (((-((n₀ : ℤ) + n + 2) : ℤ) : ℂ) * Complex.I * (θ : ℂ)) := by
      push_cast; simp only [freq]; push_cast; ring
    have e2 : ((((freq n₀ * θ : ℝ)) : ℂ) * Complex.I + -(((n : ℤ) + 1 : ℤ) : ℂ) * Complex.I * (θ : ℂ)) =
        ((((n₀ : ℤ) - n : ℤ) : ℂ) * Complex.I * (θ : ℂ)) := by
      push_cast; simp only [freq]; push_cast; ring
    rw [e1, e2]; ring
  simp_rw [h]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (intInt_exp _) (intInt_exp _),
    integral_exp_int, integral_exp_int]

lemma fc_sin (n₀ n : ℕ) :
    fc (fun θ => Real.sin (freq n₀ * θ)) ((n : ℤ) + 1) = if n = n₀ then (-Complex.I / 2) else 0 := by
  unfold fc
  rw [fc_sin_aux]
  have h1 : ((n₀ : ℤ) - n = 0) ↔ n = n₀ := by omega
  have h2 : ¬ (-((n₀ : ℤ) + n + 2) = 0) := by omega
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  simp only [h1, h2, if_false, sub_zero]
  by_cases hn : n = n₀
  · simp only [hn, if_true]
    push_cast; field_simp
  · simp [hn]

lemma sper_cos (n₀ : ℕ) : SPer (fun θ => Real.cos (freq n₀ * θ)) :=
  ⟨fun n => (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)), fun θ => by
    have : freq n₀ * (θ + 2 * π) = freq n₀ * θ + ((n₀ + 1 : ℕ) : ℝ) * (2 * π) := by
      simp only [freq]; push_cast; ring
    rw [this, Real.cos_add_nat_mul_two_pi]⟩

lemma sper_sin (n₀ : ℕ) : SPer (fun θ => Real.sin (freq n₀ * θ)) :=
  ⟨fun n => (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)), fun θ => by
    have : freq n₀ * (θ + 2 * π) = freq n₀ * θ + ((n₀ + 1 : ℕ) : ℝ) * (2 * π) := by
      simp only [freq]; push_cast; ring
    rw [this, Real.sin_add_nat_mul_two_pi]⟩

lemma smoothPer_tC (k₀ : Idx P.d) (n₀ : ℕ) : SmoothPer P (tC k₀ n₀) := fun k => by
  unfold tC; by_cases h : k = k₀
  · simpa [h] using sper_cos n₀
  · simpa [h] using SPer.zero

lemma smoothPer_tS (k₀ : Idx P.d) (n₀ : ℕ) : SmoothPer P (tS k₀ n₀) := fun k => by
  unfold tS; by_cases h : k = k₀
  · simpa [h] using sper_sin n₀
  · simpa [h] using SPer.zero

/-- The real inner product against `funH 1 h` through the level `-1` coefficients. -/
lemma inner_funH (u : Hd P) {h : Idx P.d → ℝ → ℝ} (hh : SmoothPer P h) :
    inner ℝ u (funH P 1 h hh) = ∑ k, P.lam k *
      ∑' n, (conj (Hd.coeff P (-1) u k n) * fc (h k) ((n : ℤ) + 1)).re := by
  rw [inner_Hd_eq_pairing P 1 u]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  refine tsum_congr fun n => ?_
  rw [coeff_funH hh]

lemma inner_funH_tC (u : Hd P) (k₀ : Idx P.d) (n₀ : ℕ) :
    inner ℝ u (funH P 1 (tC k₀ n₀) (smoothPer_tC k₀ n₀)) = P.lam k₀ / 2 * (Hd.coeff P (-1) u k₀ n₀).re := by
  rw [inner_funH u (smoothPer_tC k₀ n₀), Finset.sum_eq_single k₀]
  · have : ∀ n, (conj (Hd.coeff P (-1) u k₀ n) * fc (tC k₀ n₀ k₀) ((n : ℤ) + 1)).re =
        if n = n₀ then (Hd.coeff P (-1) u k₀ n).re / 2 else 0 := by
      intro n
      rw [show tC k₀ n₀ k₀ = fun θ => Real.cos (freq n₀ * θ) from by funext θ; simp [tC], fc_cos]
      by_cases hn : n = n₀
      · simp [hn]; ring
      · simp [hn]
    simp_rw [this]
    rw [tsum_ite_eq]
    ring
  · intro k _ hk
    have : ∀ n, (conj (Hd.coeff P (-1) u k n) * fc (tC k₀ n₀ k) ((n : ℤ) + 1)).re = 0 := by
      intro n; simp [tC, hk, fc]
    simp [this]
  · simp

lemma inner_funH_tS (u : Hd P) (k₀ : Idx P.d) (n₀ : ℕ) :
    inner ℝ u (funH P 1 (tS k₀ n₀) (smoothPer_tS k₀ n₀)) = -(P.lam k₀ / 2 * (Hd.coeff P (-1) u k₀ n₀).im) := by
  rw [inner_funH u (smoothPer_tS k₀ n₀), Finset.sum_eq_single k₀]
  · have : ∀ n, (conj (Hd.coeff P (-1) u k₀ n) * fc (tS k₀ n₀ k₀) ((n : ℤ) + 1)).re =
        if n = n₀ then -((Hd.coeff P (-1) u k₀ n).im / 2) else 0 := by
      intro n
      rw [show tS k₀ n₀ k₀ = fun θ => Real.sin (freq n₀ * θ) from by funext θ; simp [tS], fc_sin]
      by_cases hn : n = n₀
      · simp [hn]; ring
      · simp [hn]
    simp_rw [this]
    rw [tsum_ite_eq]
    ring
  · intro k _ hk
    have : ∀ n, (conj (Hd.coeff P (-1) u k n) * fc (tS k₀ n₀ k) ((n : ℤ) + 1)).re = 0 := by
      intro n; simp [tS, hk, fc]
    simp [this]
  · simp


lemma coeff_zero_of_inner {u : Hd P} (hC : ∀ k n, inner ℝ u (funH P 1 (tC k n) (smoothPer_tC k n)) = 0)
    (hS : ∀ k n, inner ℝ u (funH P 1 (tS k n) (smoothPer_tS k n)) = 0) (k : Idx P.d) (n : ℕ) :
    Hd.coeff P (-1) u k n = 0 := by
  have hl := P.lam_pos k
  have h1 := hC k n
  have h2 := hS k n
  rw [inner_funH_tC] at h1
  rw [inner_funH_tS] at h2
  apply Complex.ext
  · simpa [hl.ne'] using h1
  · simpa [hl.ne'] using h2

/-- **Injectivity (density of smooth test functions).** An element of `Hd` orthogonal to all
`funH 1 (cos(mθ) e_k)`, `funH 1 (sin(mθ) e_k)` vanishes. -/
theorem eq_zero_of_inner_funH {u : Hd P} (hC : ∀ k n, inner ℝ u (funH P 1 (tC k n) (smoothPer_tC k n)) = 0)
    (hS : ∀ k n, inner ℝ u (funH P 1 (tS k n) (smoothPer_tS k n)) = 0) : u = 0 := by
  ext k n
  have h := coeff_zero_of_inner hC hS k n
  unfold Hd.coeff Kuramoto.coeff at h
  have hl : ((Real.sqrt (P.lam k))⁻¹ : ℝ) ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr (P.lam_pos k)).ne'
  have hf : ((freq n ^ (-(-1 : ℝ)) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.rpow_pos_of_pos (freq_pos n) _).ne'
  rcases mul_eq_zero.1 h with h | h
  · exact absurd h (Complex.ofReal_ne_zero.2 hl)
  rcases mul_eq_zero.1 h with h | h
  · exact absurd h hf
  · simpa using h

lemma inner_Hd_real_eq (a b : Hd P) : inner ℝ a b = (inner ℂ a b).re := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum, Complex.re_tsum (lp.summable_inner _ _)]
  refine tsum_congr fun n => ?_
  simp [Complex.inner]
