module

public import KuramotoLean.T1.PerturbSmooth
public import KuramotoLean.T1.Dual

/-! # T1-6. Time derivatives of the adjoint orbit on smooth periodic data -/

@[expose] public section

noncomputable section

open Real Set MeasureTheory

namespace Kuramoto.T1

variable {P : Params}

/-- The right derivative of the orbit of a smooth test profile is the orbit of
its adjoint generator. Centering takes account of the omitted zero Fourier mode. -/
theorem Taq_smooth_orbit_deriv (δ r ψ s : ℝ) {h : Idx P.d → ℝ → ℝ}
    (hh : SmoothPer P h) :
    ∃ (g : Idx P.d → ℝ → ℝ) (hg : SmoothPer P g), ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun τ => Taq δ r ψ s τ (funH P s h hh))
        (Taq δ r ψ s t (funH P s g hg)) (Ici 0) t := by
  let h0 := meanZero (P := P) h
  have hh0 : SmoothPer P h0 := meanZero_smooth hh
  let q := rotv P ψ (qvec P δ (2 * P.K * r))
  have hq : SmoothPer P q := (smoothPer_qvec δ _).rot_vec ψ
  let g := Ladj P δ q h0
  have hg : SmoothPer P g := SmoothPer.ladj hq hh0 δ
  have H : DualAbs.Gen (sgQa δ r ψ s) (funH P s h hh) (funH P s g hg) := by
    change HasDerivWithinAt _ _ _ _
    rw [← funH_meanZero hh s]
    exact Taq_generator δ r ψ s hh0 (meanZero_integral hh)
  refine ⟨g, hg, ?_⟩
  intro t ht
  rcases eq_or_lt_of_le ht with rfl | hp
  · rw [Taq_zero, ContinuousLinearMap.id_apply]
    exact H
  · exact (DualAbs.gen_hasDerivAt _ H hp).hasDerivWithinAt

/-- At every Sobolev level, smooth periodic data generate a smooth orbit up to
and including time zero. -/
theorem Taq_smooth_orbit (δ r ψ s : ℝ) {h : Idx P.d → ℝ → ℝ} (hh : SmoothPer P h)
    (n : ℕ) : ContDiffOn ℝ n (fun t => Taq δ r ψ s t (funH P s h hh)) (Ici 0) := by
  induction n generalizing h with
  | zero => exact contDiffOn_zero.mpr (Taq_cont δ r ψ s _)
  | succ n ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ici _)]
    obtain ⟨g, hg, hder⟩ := Taq_smooth_orbit_deriv δ r ψ s hh
    refine ⟨fun t ht => (hder t ht).differentiableWithinAt, by simp, ?_⟩
    exact (ih hg).congr fun t ht => (hder t ht).derivWithin (uniqueDiffOn_Ici _ _ ht)

end Kuramoto.T1
