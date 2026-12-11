module

public import KuramotoLean.T1.SemigroupFields

/-! # T1-5: interpolation of Sobolev levels and short-time increments -/

@[expose] public section

noncomputable section

open Real Set

namespace Kuramoto.T1

lemma inclH_trans (P : Params) {s m a : ℝ} (hm : m ≤ s) (ha : a ≤ m) (x : Hd P) :
    inclH P m a ha (inclH P s m hm x) = inclH P s a (ha.trans hm) x := by
  ext k n
  rw [inclH_apply, inclH_apply, inclH_apply, ← mul_assoc, ← Complex.ofReal_mul,
    ← Real.rpow_add (freq_pos n), show a - m + (m - s) = a - s by ring]

lemma norm_inclH_le (P : Params) {s a : ℝ} (ha : a ≤ s) (x : Hd P) :
    ‖inclH P s a ha x‖ ≤ ‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_le_sum fun k _ => pow_le_pow_left₀ (norm_nonneg _) (norm_incl_le s a ha (x k)) 2

private lemma norm_sq_le_add (P : Params) (x y z : Hd P)
    (h : ∀ k n, ‖WithLp.ofLp x k n‖ ^ 2 ≤ ‖WithLp.ofLp y k n‖ ^ 2 + ‖WithLp.ofLp z k n‖ ^ 2) :
    ‖x‖ ^ 2 ≤ ‖y‖ ^ 2 + ‖z‖ ^ 2 := by
  simp only [Heat.norm_sq_eq_sum_tsum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro k _
  rw [← Summable.tsum_add (summable_norm_sq (y k)) (summable_norm_sq (z k))]
  exact (summable_norm_sq (x k)).tsum_le_tsum (h k)
    ((summable_norm_sq (y k)).add (summable_norm_sq (z k)))

/-- Split the Fourier modes according as their inverse squared frequency is above
or below the time scale. The bound also holds at both endpoint exponents. -/
theorem norm_incl_interpolate (P : Params) (s β t : ℝ) (hβ : 0 ≤ β) (hβ1 : β ≤ 1) (ht : 0 < t)
    (x : Hd P) :
    ‖inclH P s (s - 2*β) (by linarith) x‖ ≤
      t^β * ‖x‖ + t^(β-1) * ‖inclH P s (s-2) (by linarith) x‖ := by
  let J := inclH P s (s-2) (by linarith)
  let I := inclH P s (s-2*β) (by linarith)
  have h := norm_sq_le_add P (I x) (t^β • x) (t^(β-1) • J x) (fun k n => by
    let a := freq n ^ (-(2 : ℝ))
    have ha : 0 < a := Real.rpow_pos_of_pos (freq_pos n) _
    have hw : freq n ^ (s-2*β-s) = a^β := by
      dsimp [a]; rw [← Real.rpow_mul (freq_pos n).le]; congr 1; ring
    simp only [I, J, inclH_apply, hd_smulR_apply, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (freq_pos n) _),
      abs_of_pos (Real.rpow_pos_of_pos ht _), hw, show s-2-s = -(2:ℝ) by ring]
    rw [abs_of_pos (Real.rpow_pos_of_pos ha _)]
    by_cases h : a ≤ t
    · have h₁ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ha.le h hβ)
          (norm_nonneg (WithLp.ofLp x k n))
      exact (pow_le_pow_left₀ (by positivity) h₁ 2).trans (le_add_of_nonneg_right (sq_nonneg _))
    · have h₂ := Real.rpow_le_rpow_of_nonpos ht (le_of_not_ge h) (sub_nonpos.mpr hβ1)
      have he : a^β = a^(β-1) * a := by rw [← Real.rpow_add_one ha.ne']; ring_nf
      have hh : a^β * ‖WithLp.ofLp x k n‖ ≤ t^(β-1) * (a * ‖WithLp.ofLp x k n‖) := by
        rw [he, mul_assoc]
        exact mul_le_mul_of_nonneg_right h₂ (by positivity)
      exact (pow_le_pow_left₀ (by positivity) hh 2).trans (le_add_of_nonneg_left (sq_nonneg _)))
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos ht _)] at h
  change ‖I x‖ ≤ _ + _ * ‖J x‖
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  have hp : 0 ≤ (t^β * ‖x‖) * (t^(β-1) * ‖J x‖) := by positivity
  exact h.trans (by nlinarith)

end Kuramoto.T1
