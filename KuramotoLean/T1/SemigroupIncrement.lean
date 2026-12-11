module

public import KuramotoLean.T1.SemigroupInterpolation

/-! # T1-5: fractional short-time increments for the forward and adjoint semigroups -/

@[expose] public section

noncomputable section

open Real Set

namespace Kuramoto.T1

variable {P : Params}

private theorem semi_increment_unit (B : Hd P →L[ℝ] Hd P) (s β : ℝ) (hβ : 0 ≤ β) (hβ1 : β ≤ 1) :
    ∃ C > (0:ℝ), ∀ t, 0 < t → t ≤ 1 → ∀ x : Hd P,
      ‖inclH P s (s-2*β) (by linarith) ((semi P B).Tmap t x - x)‖ ≤ C * t^β * ‖x‖ := by
  let D := semi P B
  let J := (inclH P s (s-2) (by linarith)).restrictScalars ℝ
  let J₁ := (inclH P (s-1) (s-2) (by linarith)).restrictScalars ℝ
  let A := (-(1/2:ℝ)) • ContinuousLinearMap.id ℝ (Hd P) + J₁.comp B
  let K := 2 * exp D.lam
  have hK : 0 < K := by dsimp [K]; positivity
  have hbound (v : Hd P) {t : ℝ} (ht : 0 ≤ t) (h1 : t ≤ 1) : ‖D.Tmap t v‖ ≤ K * ‖v‖ := by
    refine ((D.Tmap t).le_opNorm v).trans (mul_le_mul_of_nonneg_right ((D.Tmap_norm ht).trans ?_) (norm_nonneg _))
    dsimp [K]
    gcongr
    simpa using mul_le_mul_of_nonneg_left h1 D.lam_pos.le
  refine ⟨K+1+‖A‖*K, by positivity, fun t ht h1 x => ?_⟩
  let z := D.Tmap t x - x
  have hz : ‖z‖ ≤ (K+1)*‖x‖ :=
    (norm_sub_le _ _).trans (by linarith only [hbound x ht.le h1])
  have hd (t₀ : ℝ) (h₀ : 0 ≤ t₀) :
      HasDerivWithinAt (fun t => J (D.Tmap t x)) (A (D.Tmap t₀ x)) (Ici t₀) t₀ := by
    let x₀ := D.Tmap t₀ x
    have d : HasDerivWithinAt (fun u => J (D.Tmap u x₀)) (A x₀) (Ici 0) 0 :=
      semi_generator B s x₀
    have hs : HasDerivWithinAt (fun u : ℝ => u-t₀) 1 (Ici t₀) t₀ :=
      ((hasDerivAt_id t₀).sub_const t₀).hasDerivWithinAt
    have h := HasDerivWithinAt.scomp_of_eq t₀ d hs (fun u hu => sub_nonneg.mpr hu) (by simp)
    rw [one_smul] at h
    have he (u : ℝ) (hu : t₀ ≤ u) : J (D.Tmap u x) = J (D.Tmap (u-t₀) x₀) := by
      have hh := D.Tmap_add (sub_nonneg.mpr hu) h₀
      rw [sub_add_cancel] at hh
      exact congrArg J (DFunLike.congr_fun hh x)
    exact h.congr (fun u hu => he u hu) (he t₀ le_rfl)
  have hc : ContinuousOn (fun u => J (D.Tmap u x)) (Icc 0 t) :=
    J.continuous.comp_continuousOn ((D.Tmap_cont x).mono fun _ hu => hu.1)
  have hlow : ‖J z‖ ≤ (‖A‖*K*‖x‖)*t := by
    have hm := norm_image_sub_le_of_norm_deriv_right_le_segment (C := ‖A‖*K*‖x‖) hc (fun u hu => hd u hu.1)
      (fun u hu => ((A.le_opNorm _).trans (by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hbound x hu.1 (hu.2.le.trans h1)) (norm_nonneg A))))
      t ⟨ht.le, le_rfl⟩
    simpa only [z, map_sub, D.Tmap_zero, ContinuousLinearMap.id_apply, sub_zero] using hm
  have h := norm_incl_interpolate P s β t hβ hβ1 ht z
  have hpow : t^(β-1)*t = t^β := by rw [← Real.rpow_add_one ht.ne']; ring_nf
  refine h.trans ((add_le_add (mul_le_mul_of_nonneg_left hz (Real.rpow_nonneg ht.le _))
    (mul_le_mul_of_nonneg_left hlow (Real.rpow_nonneg ht.le _))).trans_eq ?_)
  linear_combination (‖A‖ * K * ‖x‖) * hpow

theorem Tq_increment_unit (P : Params) (δ r ψ s β : ℝ) (hβ : 0 ≤ β) (hβ1 : β ≤ 1) :
    ∃ C > (0:ℝ), ∀ t, 0 < t → t ≤ 1 → ∀ x : Hd P,
      ‖inclH P s (s-2*β) (by linarith) (Tq δ r ψ s t x - x)‖ ≤ C * t^β * ‖x‖ :=
  semi_increment_unit _ s β hβ hβ1

theorem Taq_increment_unit (P : Params) (δ r ψ s β : ℝ) (hβ : 0 ≤ β) (hβ1 : β ≤ 1) :
    ∃ C > (0:ℝ), ∀ t, 0 < t → t ≤ 1 → ∀ x : Hd P,
      ‖inclH P s (s-2*β) (by linarith) (Taq δ r ψ s t x - x)‖ ≤ C * t^β * ‖x‖ :=
  semi_increment_unit _ s β hβ hβ1

end Kuramoto.T1
