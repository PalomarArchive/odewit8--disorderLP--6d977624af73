module

public import KuramotoLean.T1.SpectrumEnergy

/-!
# Nonnegativity of the vector Dirichlet form at zero disorder

The coupling term depends only on the class average. Jensen's inequality for the kinetic
term therefore transfers the scalar BGP Dirichlet bound to vector data.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real intervalIntegral

namespace Kuramoto.SpecEnergy

variable (P : Params) {u : Idx P.d → ℝ → ℝ}

/-- The class average with respect to the disorder distribution. -/
def classAverage (u : Idx P.d → ℝ → ℝ) (θ : ℝ) : ℝ := ∑ k, P.lam k * u k θ

lemma continuous_classAverage (hu : ∀ k, Continuous (u k)) : Continuous (classAverage P u) :=
  continuous_finsetSum _ fun k _ => continuous_const.mul (hu k)

lemma integral_mul_classAverage {f : ℝ → ℝ} (hf : Continuous f) (hu : ∀ k, Continuous (u k)) :
    ∫ θ in (0 : ℝ)..(2 * π), f θ * classAverage P u θ =
      ∑ k, P.lam k * ∫ θ in (0 : ℝ)..(2 * π), f θ * u k θ := by
  have he θ : f θ * classAverage P u θ = ∑ k, P.lam k * (f θ * u k θ) := by
    unfold classAverage
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  simp_rw [he]
  rw [intervalIntegral.integral_finsetSum (f := fun k θ => P.lam k * (f θ * u k θ)) (fun k _ =>
    (continuous_const.mul (hf.mul (hu k))).intervalIntegrable _ _)]
  simp_rw [intervalIntegral.integral_const_mul]

/-- Jensen's inequality compares the scalar Dirichlet form of the class average with
the vector form, with equality of the two coupling terms. -/
theorem dirichlet_classAverage_le (r : ℝ) (hu : ∀ k, Continuous (u k)) :
    1 / 2 * (∫ θ in (0 : ℝ)..(2 * π), classAverage P u θ ^ 2 / q0LP P.K r θ) -
      P.K * ((∫ θ in (0 : ℝ)..(2 * π), cos θ * classAverage P u θ) ^ 2 +
        (∫ θ in (0 : ℝ)..(2 * π), sin θ * classAverage P u θ) ^ 2) ≤ Dfun P r u := by
  have hq := continuous_q0LP P.K r
  have hp := q0LP_pos P.K r
  have hterm (k) : Continuous (fun θ => u k θ ^ 2 / q0LP P.K r θ) :=
    ((hu k).pow 2).div hq fun θ => (hp θ).ne'
  have hav := continuous_classAverage P hu
  have hpoint (θ) : classAverage P u θ ^ 2 ≤ ∑ k, P.lam k * u k θ ^ 2 := by
    have := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
      (r := fun k => P.lam k * u k θ) (f := P.lam) (g := fun k => P.lam k * u k θ ^ 2)
      (fun k _ => (P.lam_pos k).le) (fun k _ => mul_nonneg (P.lam_pos k).le (sq_nonneg _))
      (fun k _ => by ring_nf; exact le_rfl)
    rwa [P.sum_lam, one_mul] at this
  have hE : (∫ θ in (0 : ℝ)..(2 * π), classAverage P u θ ^ 2 / q0LP P.K r θ) ≤
      ∫ θ in (0 : ℝ)..(2 * π), ∑ k, P.lam k * (u k θ ^ 2 / q0LP P.K r θ) := by
    apply intervalIntegral.integral_mono_on
      (f := fun θ => classAverage P u θ ^ 2 / q0LP P.K r θ)
      (g := fun θ => ∑ k, P.lam k * (u k θ ^ 2 / q0LP P.K r θ)) (by positivity)
      (((hav.pow 2).div hq fun θ => (hp θ).ne').intervalIntegrable _ _)
      ((continuous_finsetSum _ fun k _ => continuous_const.mul (hterm k)).intervalIntegrable _ _)
    intro θ _
    simpa only [Finset.sum_div, mul_div_assoc] using div_le_div_of_nonneg_right (hpoint θ) (hp θ).le
  rw [intervalIntegral.integral_finsetSum (f := fun k θ => P.lam k * (u k θ ^ 2 / q0LP P.K r θ)) (fun k _ =>
    (continuous_const.mul (hterm k)).intervalIntegrable _ _)] at hE
  simp_rw [intervalIntegral.integral_const_mul] at hE
  rw [integral_mul_classAverage P continuous_cos hu, integral_mul_classAverage P continuous_sin hu]
  unfold Dfun momC momS
  apply sub_le_sub_right
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  simpa only [Wf, div_eq_mul_inv, one_mul, pow_two] using hE

/-- On the positive synchronized branch, the vector Dirichlet form is nonnegative. -/
theorem Dfun_nonneg {r : ℝ} (hK : 0 < P.K) (hr : 0 < r) (hfix : r = Ψ (2 * P.K * r))
    (hu : ∀ k, Continuous (u k)) (hmean : ∀ k, ∫ θ in (0 : ℝ)..(2 * π), u k θ = 0) :
    0 ≤ Dfun P r u := by
  have hav := continuous_classAverage P hu
  have hav0 : ∫ θ in (0 : ℝ)..(2 * π), classAverage P u θ = 0 := by
    simpa [hmean] using integral_mul_classAverage P (f := fun _ => 1) continuous_const hu
  let b := ∫ θ in (0 : ℝ)..(2 * π), sin θ * classAverage P u θ
  have hg := SpecKer.gram_test hK hr hfix hav hav0 0 0 (2 * P.K * b)
  have he : (2 * P.K * b) ^ 2 * (1 / (2 * P.K)) = 2 * P.K * b ^ 2 := by
    field_simp
  change 0 ≤ _ - 2 * (0 * _ + (2 * P.K * b) * b) + _ at hg
  rw [he] at hg
  have horth : 0 ≤ (∫ θ in (0 : ℝ)..(2 * π), classAverage P u θ ^ 2 / q0LP P.K r θ) -
      2 * P.K * b ^ 2 := by linarith only [hg]
  exact (mul_nonneg (sub_nonneg.mpr (SpecKer.K_one_sub_lt hK hr hfix).le) horth).trans
    ((SpecKer.dirichlet_stable hK hr hfix hav hav0).trans (dirichlet_classAverage_le P r hu))

theorem Dfun_nonneg_stBranch (hK : 1 < P.K) (hu : SmoothPer P u)
    (hmean : ∀ k, ∫ θ in (0 : ℝ)..(2 * π), u k θ = 0) :
    0 ≤ Dfun P (stBranch P hK).r₀ u := by
  obtain ⟨-, hr, hfix, -, -, -⟩ := stBranch_spec P hK
  exact Dfun_nonneg P (by linarith) hr hfix (fun k => (hu k).cont) hmean

end Kuramoto.SpecEnergy
