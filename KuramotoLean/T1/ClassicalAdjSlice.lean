module

public import KuramotoLean.T1.ClassicalAdjOrbit

/-! # T1-6. Smooth mean-zero time slices of the adjoint semigroup -/

@[expose] public section

noncomputable section

open Real Set MeasureTheory

namespace Kuramoto.T1

variable {P : Params}

/-- The adjoint orbit of a smooth test profile, at any real Sobolev level. -/
def adjOrbit (δ r ψ : ℝ) {h : Idx P.d → ℝ → ℝ} (hh : SmoothPer P h)
    (t s : ℝ) : Hd P := Taq δ r ψ s t (funH P s h hh)

lemma incl_adjOrbit (δ r ψ : ℝ) {h : Idx P.d → ℝ → ℝ} (hh : SmoothPer P h)
    (t : ℝ) {a b : ℝ} (hab : b ≤ a) :
    inclH P a b hab (adjOrbit δ r ψ hh t a) = adjOrbit δ r ψ hh t b := by
  have H := DFunLike.congr_fun (Taq_incl (P := P) δ r ψ hab t) (funH P a h hh)
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    funH_incl, adjOrbit] using H

lemma coeff_adjOrbit (δ r ψ : ℝ) {h : Idx P.d → ℝ → ℝ} (hh : SmoothPer P h)
    (t a b : ℝ) (k : Idx P.d) (n : ℕ) :
    Hd.coeff P a (adjOrbit δ r ψ hh t a) k n = Hd.coeff P b (adjOrbit δ r ψ hh t b) k n := by
  wlog hab : b ≤ a generalizing a b
  · exact (this b a (le_of_not_ge hab)).symm
  rw [← incl_adjOrbit δ r ψ hh t hab, coeff_inclH]

private lemma coeff_adjOrbit_rapid (δ r ψ : ℝ) {h : Idx P.d → ℝ → ℝ} (hh : SmoothPer P h)
    (t : ℝ) (k : Idx P.d) (p : ℕ) :
    Summable fun n : ℕ => freq n ^ p * ‖Hd.coeff P 0 (adjOrbit δ r ψ hh t 0) k n‖ := by
  let v := adjOrbit δ r ψ hh t (3 + p)
  let M := (Real.sqrt (P.lam k))⁻¹ * ‖v‖
  have hs : Summable fun n : ℕ => M * freq n ^ (-3 : ℝ) := by
    apply Summable.mul_left
    convert summable_freq_rpow (by norm_num : (-3/2 : ℝ) < -1/2) using 1
    norm_num
  apply Summable.of_nonneg_of_le (fun n => by positivity [freq_pos n]) _ hs
  intro n
  rw [coeff_adjOrbit δ r ψ hh t 0 (3 + p), coeff_eq, norm_mul, norm_mul, norm_inv,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.rpow_nonneg (freq_pos n).le _)]
  have hn := (lp.norm_apply_le_norm (by norm_num) (WithLp.ofLp v k) n).trans (PiLp.norm_apply_le v k)
  calc
    _ ≤ freq n ^ p * ((Real.sqrt (P.lam k))⁻¹ * (freq n ^ (-(3 + (p : ℝ))) * ‖v‖)) := by
      gcongr <;> positivity [freq_pos n]
    _ = _ := by
      have hpow : (freq n ^ p : ℝ) * freq n ^ (-(3 + (p : ℝ))) = freq n ^ (-3 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add (freq_pos n)]; congr 1; ring
      dsimp [M]
      rw [← hpow]
      ring

/-- All the Sobolev embeddings of a smooth adjoint time slice agree with the
corresponding semigroup vectors, including its initial value at time zero. -/
theorem exists_adjOrbit_slice (δ r ψ : ℝ) {h : Idx P.d → ℝ → ℝ} (hh : SmoothPer P h)
    (t : ℝ) : ∃ (g : Idx P.d → ℝ → ℝ) (hg : SmoothPer P g),
      (∀ k, ∫ θ in (0 : ℝ)..(2 * π), g k θ = 0) ∧
      ∀ s, funH P s g hg = adjOrbit δ r ψ hh t s := by
  obtain ⟨g, hg, hm, hz⟩ := smooth_rep_of_rapid P 0 _ (coeff_adjOrbit_rapid δ r ψ hh t)
  refine ⟨g, hg, hm, fun s => ?_⟩
  apply Hd_ext_coeff (τ := s)
  intro k n
  rw [coeff_funH, coeff_adjOrbit δ r ψ hh t s 0, ← hz, coeff_funH]

end Kuramoto.T1
