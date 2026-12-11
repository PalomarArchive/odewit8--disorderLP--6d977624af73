module

public import KuramotoLean.T1.SemigroupGen

/-!
# `LinearInputsFor` fields for `Tq`, `Taq` (T1-3): generators
-/

@[expose] public section

noncomputable section

namespace Kuramoto
namespace T1

open Real Set Filter Topology MeasureTheory intervalIntegral

variable {P : Params}

lemma inclH_congr_target {s t t' : ℝ} (e : t = t') (h : t ≤ s) (h' : t' ≤ s) (u : Hd P) :
    inclH P s t h u = inclH P s t' h' u := by
  subst e; rfl

theorem semi_generator' (B : Hd P →L[ℝ] Hd P) {a σ : ℝ} (ha : a = σ - 2) (w : Hd P) :
    HasDerivWithinAt (fun t => ((inclH P σ a (by linarith)).restrictScalars ℝ) ((semi P B).Tmap t w))
      ((-(1 / 2 : ℝ)) • w + ((inclH P (σ - 1) a (by linarith)).restrictScalars ℝ) (B w))
      (Ici 0) 0 := by
  subst ha; exact semi_generator B σ w

/-- **`generator`** of `LinearInputsFor`: `d/dt|_{0^+} e^{tL_ψ} u = L_ψ u` for smooth mean-zero `u`. -/
theorem Tq_generator (δ r ψ s : ℝ) {u : Idx P.d → ℝ → ℝ} (hu : SmoothPer P u)
    (hmean : ∀ k, ∫ θ in (0 : ℝ)..(2 * π), u k θ = 0) :
    HasDerivWithinAt (fun t => Tq δ r ψ s t (funH P s u hu))
      (funH P s (Lop P δ (rotv P ψ (qvec P δ (2 * P.K * r))) u)
        (SmoothPer.lop ((smoothPer_qvec δ _).rot_vec ψ) hu δ)) (Ici 0) 0 := by
  set Q := profRot (P := P) δ r ψ with hQ
  set w₂ := funH P (s + 2) u hu with hw₂
  have h := semi_generator' (Q.Bop δ (s + 2)) (a := s) (σ := s + 2) (by ring) w₂
  have hfun : ∀ t, ((inclH P (s + 2) s (by linarith)).restrictScalars ℝ)
      ((semi P (Q.Bop δ (s + 2))).Tmap t w₂) = Tq δ r ψ s t (funH P s u hu) := by
    intro t
    have := congrArg (fun A => A w₂) (Tq_incl (P := P) δ r ψ (s := s + 2) (t := s) (by linarith) t)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars'] at this
    rw [funH_incl hu] at this
    exact this
  have hval : (-(1 / 2 : ℝ)) • w₂ + ((inclH P (s + 2 - 1) s (by linarith)).restrictScalars ℝ) (Q.Bop δ (s + 2) w₂) =
      funH P s (Lop P δ (rotv P ψ (qvec P δ (2 * P.K * r))) u)
        (SmoothPer.lop ((smoothPer_qvec δ _).rot_vec ψ) hu δ) := by
    rw [← generator_form δ r ψ s hu hmean]
    show _ = (-(1 / 2 : ℝ)) • w₂ + ((inclH P (s + 2 - 1) (s + 2 - 2) (by linarith)).restrictScalars ℝ) (Q.Bop δ (s + 2) w₂)
    rw [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.coe_restrictScalars']
    rw [inclH_congr_target (show s = s + 2 - 2 by ring)]
  rw [hval] at h
  exact h.congr (fun t _ => (hfun t).symm) (hfun 0).symm


/-- **`generator_adj`** of `LinearInputsFor`. -/
theorem Taq_generator (δ r ψ s : ℝ) {u : Idx P.d → ℝ → ℝ} (hu : SmoothPer P u)
    (hmean : ∀ k, ∫ θ in (0 : ℝ)..(2 * π), u k θ = 0) :
    HasDerivWithinAt (fun t => Taq δ r ψ s t (funH P s u hu))
      (funH P s (Ladj P δ (rotv P ψ (qvec P δ (2 * P.K * r))) u)
        (SmoothPer.ladj ((smoothPer_qvec δ _).rot_vec ψ) hu δ)) (Ici 0) 0 := by
  set Q := profRot (P := P) δ r ψ with hQ
  set w₂ := funH P (s + 2) u hu with hw₂
  have h := semi_generator' (Q.Badj δ (s + 2)) (a := s) (σ := s + 2) (by ring) w₂
  have hfun : ∀ t, ((inclH P (s + 2) s (by linarith)).restrictScalars ℝ)
      ((semi P (Q.Badj δ (s + 2))).Tmap t w₂) = Taq δ r ψ s t (funH P s u hu) := by
    intro t
    have := congrArg (fun A => A w₂) (Taq_incl (P := P) δ r ψ (s := s + 2) (t := s) (by linarith) t)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars'] at this
    rw [funH_incl hu] at this
    exact this
  have hval : (-(1 / 2 : ℝ)) • w₂ + ((inclH P (s + 2 - 1) s (by linarith)).restrictScalars ℝ) (Q.Badj δ (s + 2) w₂) =
      funH P s (Ladj P δ (rotv P ψ (qvec P δ (2 * P.K * r))) u)
        (SmoothPer.ladj ((smoothPer_qvec δ _).rot_vec ψ) hu δ) := by
    rw [← generator_adj_form δ r ψ s hu hmean]
    show _ = (-(1 / 2 : ℝ)) • w₂ + ((inclH P (s + 2 - 1) (s + 2 - 2) (by linarith)).restrictScalars ℝ) (Q.Badj δ (s + 2) w₂)
    rw [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.coe_restrictScalars']
    rw [inclH_congr_target (show s = s + 2 - 2 by ring)]
  rw [hval] at h
  exact h.congr (fun t _ => (hfun t).symm) (hfun 0).symm


/-! ### Reconciliation of `Heat.sobNorm` with the `inclH` scale of T1-1 -/

/-- If `b` at level `r` is included into level `s ≤ r` as `u` (`inclH r s b = u`), then
`‖b‖ = sobNorm s r u` (the weighted `ℓ²` norm of order `r` of `u` read at level `s`). In other
words `Heat.sobNorm` is exactly the norm of the preimage under `inclH`, which is how the fields
`smoothing`, `adj_reg`, ... of `LinearInputs` phrase `‖u‖_r`. -/
theorem sobNorm_eq_norm_of_incl {s r : ℝ} (h : s ≤ r) (b u : Hd P) (hb : inclH P r s h b = u) :
    Heat.sobNorm P s r u = ‖b‖ := by
  have hcoef : ∀ k n, ‖WithLp.ofLp b k n‖ ^ 2 =
      freq n ^ (2 * (r - s)) * ‖WithLp.ofLp u k n‖ ^ 2 := by
    intro k n
    have h1 := congrArg (fun x : Hd P => WithLp.ofLp x k n) hb
    simp only [inclH_apply] at h1
    rw [← h1, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (freq_pos n).le _), mul_pow]
    have key : freq n ^ (2 * (r - s)) * (freq n ^ (s - r)) ^ 2 = 1 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (freq_pos n).le, ← Real.rpow_add (freq_pos n)]
      norm_num
      ring_nf
      simp
    linear_combination (-‖WithLp.ofLp b k n‖ ^ 2) * key
  unfold Heat.sobNorm
  rw [← Real.sqrt_sq (norm_nonneg b), Heat.norm_sq_eq_sum_tsum]
  congr 2
  funext k
  exact tsum_congr fun n => (hcoef k n).symm

end T1
end Kuramoto
