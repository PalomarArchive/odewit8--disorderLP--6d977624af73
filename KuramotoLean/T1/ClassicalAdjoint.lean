module

public import KuramotoLean.T1.HalfLineMoments
public import KuramotoLean.T1.HalfLineExtension
public import KuramotoLean.T1.ClassicalAdjRight
public import KuramotoLean.T1.ClassicalAdjBound

/-! # T1-6. A classical realization of the adjoint semigroup -/

@[expose] public section

noncomputable section

open Real Set MeasureTheory

namespace Kuramoto.T1

variable {P : Params} {δ r : ℝ} {hr : SelfCons P δ r} {V : V0Data P δ r}

theorem HalfLine.moments_nonempty : Nonempty HalfLine.Moments := by
  obtain ⟨a, b, hb, hm⟩ := exists_halfLine_moments
  exact ⟨⟨a, b, hb, fun n => (hm n).1, fun n => (hm n).2⟩⟩

/-- Smooth periodic initial data have a bounded, globally smooth, real
representative of the concrete adjoint flow. At nonnegative times it solves
the classical adjoint equation modulo a constant in each frequency class. -/
def adjSmooth_of_Taq (I : LinearInputsFor P δ r hr V)
    (hI : ∀ s t : ℝ, I.Tadj s 0 t = Taq δ r 0 s t) : Moments.AdjSmooth I := by
  classical
  let m := Classical.choice HalfLine.moments_nonempty
  let F (h : Idx P.d → ℝ → ℝ) (t : ℝ) (k : Idx P.d) (θ : ℝ) :=
    if hh : SmoothPer P h then
      m.cutoffExtension (fun x => classicalAdjRight δ r 0 hh x.1 k x.2) (t, θ)
    else 0
  have hf {h : Idx P.d → ℝ → ℝ} (hh : SmoothPer P h) (t : ℝ) (k : Idx P.d) (θ : ℝ) :
      F h t k θ = m.cutoffExtension (fun x => classicalAdjRight δ r 0 hh x.1 k x.2) (t, θ) := by
    simp [F, hh]
  have hC {h : Idx P.d → ℝ → ℝ} (hh : SmoothPer P h) (k : Idx P.d) (n : ℕ) :
      ContDiff ℝ n (Function.uncurry (fun t θ => F h t k θ)) := by
    have hpos : HalfLine.pos = Ici (0:ℝ) ×ˢ (univ : Set ℝ) := by ext x; simp [HalfLine.pos]
    have H := m.cutoffExtension_contDiff (f := fun x => classicalAdjRight δ r 0 hh x.1 k x.2)
      (fun p => hpos ▸ classicalAdjRight_contDiffOn δ r 0 hh k p) n
    convert H using 1
    funext x
    exact hf hh x.1 k x.2
  have he {h : Idx P.d → ℝ → ℝ} (hh : SmoothPer P h) (t : ℝ) (ht : 0 ≤ t) :
      F h t = classicalAdjRight δ r 0 hh t := by
    funext k θ
    rw [hf hh, m.cutoffExtension_eq _ ht]
  have hp {h : Idx P.d → ℝ → ℝ} (hh : SmoothPer P h) (t : ℝ) (k : Idx P.d) :
      Function.Periodic (F h t k) (2 * π) := by
    intro θ
    rw [hf hh, hf hh]
    apply m.cutoffExtension_periodic
    intro u _ z
    obtain ⟨hs, -, -⟩ := classicalAdjRight_spec δ r 0 hh u
    exact (hs k).2 z
  have hH {h : Idx P.d → ℝ → ℝ} (hh : SmoothPer P h) (s t : ℝ) (ht : 0 ≤ t)
      (hg : SmoothPer P (F h t)) :
      funH P s (F h t) hg = I.Tadj s 0 t (funH P s h hh) := by
    obtain ⟨_, _, hspec⟩ := classicalAdjRight_spec δ r 0 hh t
    rw [hI s t]
    exact (funH_congr s (he hh t ht) hg _).trans (hspec s)
  refine { adjFun := F, contDiff := fun _ hh => hC hh, periodic := fun _ hh => hp hh,
           bdd := ?_, funH_eq_aux := fun _ hh s _ t ht hg => hH hh s t ht hg,
           pde := fun _ hh => classicalAdjRight_extension_pde δ r hh (fun k => hC hh k 2) (he hh),
           zero := ?_ }
  · intro h hh
    apply classicalAdj_bdd I hh _ (hC hh) (hp hh) _ (hH hh 1)
    intro t ht k θ
    rw [hf hh, m.cutoffExtension_zero _ ht]
  · intro h hh
    refine ⟨fun k => -((2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), h k θ), ?_⟩
    rw [he hh 0 le_rfl, classicalAdjRight_zero]
    exact fun k θ => sub_eq_add_neg ..

end Kuramoto.T1
