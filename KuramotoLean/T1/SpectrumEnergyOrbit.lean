module

public import KuramotoLean.T1.SemigroupFields
public import KuramotoLean.T1.SpectrumEnergyForm

/-!
# Right derivative of the BGP energy

The generator on level `σ` gives a right derivative in `H^{σ-2}` at time zero. Applying it
to the evolved datum and using the semigroup law gives the derivative at every nonnegative time.
-/

@[expose] public section

noncomputable section

namespace Kuramoto

open Set

variable {P : Params}

namespace T1

/-- A level-`σ` orbit has right derivative `L T(t₀) w` on level `σ - 2` at each `t₀ ≥ 0`. -/
theorem Tq_hasDerivWithinAt_right (δ r ψ σ : ℝ) (w : Hd P) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    HasDerivWithinAt (fun t => inclH P σ (σ - 2) (by linarith) (Tq δ r ψ σ t w))
      ((profRot (P := P) δ r ψ).Lop_H δ σ (Tq δ r ψ σ t₀ w)) (Ici t₀) t₀ := by
  let J := inclH P σ (σ - 2) (by linarith)
  let w₀ := Tq δ r ψ σ t₀ w
  have h₀ : HasDerivWithinAt (fun s => J (Tq δ r ψ σ s w₀))
      ((profRot (P := P) δ r ψ).Lop_H δ σ w₀) (Ici 0) 0 :=
    semi_generator ((profRot (P := P) δ r ψ).Bop δ σ) σ w₀
  have hshift : HasDerivWithinAt (fun t : ℝ => t - t₀) 1 (Ici t₀) t₀ :=
    ((hasDerivAt_id t₀).sub_const t₀).hasDerivWithinAt
  have h := HasDerivWithinAt.scomp_of_eq t₀ h₀ hshift (fun t ht => sub_nonneg.2 ht) (by simp)
  rw [one_smul] at h
  have hsem (t : ℝ) (ht : t₀ ≤ t) : J (Tq δ r ψ σ t w) = J (Tq δ r ψ σ (t - t₀) w₀) := by
    have e := Tq_add (P := P) δ r ψ σ (t - t₀) t₀ (sub_nonneg.2 ht) ht₀
    rw [sub_add_cancel] at e
    exact congrArg J (congrArg (fun A => A w) e)
  exact h.congr (fun t ht => hsem t ht) (hsem t₀ le_rfl)

/-- At phase zero the semigroup uses the unrotated stationary profile. -/
theorem profRot_zero_phase (δ r : ℝ) :
    profRot (P := P) δ r 0 = Prof.ofSmooth (smoothPer_qvec δ (2 * P.K * r)) := by
  unfold profRot Prof.ofSmooth
  congr 1
  funext k l
  change fc (fun t => qvec P δ (2 * P.K * r) k (t - 0)) l = _
  simp

end T1


namespace SpecEnergy

open T1 Real MeasureTheory intervalIntegral

/-- At zero disorder and phase the BGP energy has right derivative
`2 ⟪T(t₀)w, L₀ T(t₀)w⟫` for every level-one initial datum. -/
theorem formBGP_Tq_hasDerivWithinAt_right (r : ℝ) (w : Hd P) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    let u := fun t => inclH P 1 (-1) (by norm_num) (Tq 0 r 0 1 t w)
    HasDerivWithinAt (fun t => formBGP P.K r (u t) (u t))
      (2 * formBGP P.K r (u t₀)
        ((Prof.ofSmooth (smoothPer_qvec 0 (2 * P.K * r))).Lop_H 0 1 (Tq 0 r 0 1 t₀ w)))
      (Ici t₀) t₀ := by
  dsimp only
  have h := Tq_hasDerivWithinAt_right 0 r 0 1 w ht₀
  norm_num only [show (1 : ℝ) - 2 = -1 by norm_num] at h
  rw [profRot_zero_phase] at h
  have d := (formBGPCLM (P := P) P.K r).hasDerivWithinAt_of_bilinear h h
  simp only [formBGPCLM_apply] at d
  rwa [formBGP_comm P.K r ((Prof.ofSmooth _).Lop_H 0 1 _), ← two_mul] at d


/-- Integrated BGP dissipation on each nonnegative time interval.
The factor `π⁻¹` comes from the normalized Haar pairing and the two terms in its derivative. -/
theorem formBGP_Tq_sub_eq_integral_Dh (r : ℝ) (w : Hd P) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) :
    let u := fun t => inclH P 1 (-1) (by norm_num) (Tq 0 r 0 1 t w)
    formBGP P.K r (u b) (u b) - formBGP P.K r (u a) (u a) =
      -π⁻¹ * ∫ t in a..b, Dh P r (Tq 0 r 0 1 t w) := by
  let v := fun t => Tq 0 r 0 1 t w
  let u := fun t => inclH P 1 (-1) (by norm_num) (v t)
  have hv : ContinuousOn v (Icc a b) := (Tq_cont 0 r 0 1 w).mono (fun t ht => ha.trans ht.1)
  have hu : ContinuousOn u (Icc a b) := (inclH P 1 (-1) (by norm_num)).continuous.comp_continuousOn hv
  have he : ContinuousOn (fun t => formBGP P.K r (u t) (u t)) (Icc a b) :=
    (formBGPCLM P.K r).continuous₂.comp_continuousOn (hu.prodMk hu)
  have hd (t : ℝ) (ht : t ∈ Ioo a b) :
      HasDerivWithinAt (fun s => formBGP P.K r (u s) (u s)) (-π⁻¹ * Dh P r (v t)) (Ioi t) t := by
    have d := (formBGP_Tq_hasDerivWithinAt_right r w (ha.trans ht.1.le)).mono Ioi_subset_Ici_self
    convert d using 1
    unfold Dh
    field_simp [Real.pi_ne_zero]
    ring
  have hc : ContinuousOn (fun t => -π⁻¹ * Dh P r (v t)) (Icc a b) :=
    continuousOn_const.mul ((continuous_Dh P r).comp_continuousOn hv)
  have h := integral_eq_sub_of_hasDeriv_right_of_le hab he hd (hc.intervalIntegrable_of_Icc hab)
  rw [intervalIntegral.integral_const_mul] at h
  exact h.symm

end SpecEnergy

end Kuramoto
