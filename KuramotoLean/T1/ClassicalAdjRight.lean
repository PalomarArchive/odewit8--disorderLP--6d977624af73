module

public import KuramotoLean.T1.ClassicalAdjEval

/-! # T1-6. The classical adjoint solution for nonnegative time -/

@[expose] public section

noncomputable section

open Real Set MeasureTheory

namespace Kuramoto.T1

variable {P : Params}

/-- The real adjoint solution represented by its zero-mean periodic time slices. -/
def classicalAdjRight (δ r ψ : ℝ) {h : Idx P.d → ℝ → ℝ} (hh : SmoothPer P h)
    (t : ℝ) (k : Idx P.d) (θ : ℝ) : ℝ := evalPoint 4 k θ (adjOrbit δ r ψ hh t 4)

private lemma classicalAdjRight_of_rep (δ r ψ : ℝ) {h : Idx P.d → ℝ → ℝ} (hh : SmoothPer P h)
    (t : ℝ) {g : Idx P.d → ℝ → ℝ} (hg : SmoothPer P g)
    (hm : ∀ k, ∫ θ in (0 : ℝ)..(2 * π), g k θ = 0)
    (he : funH P 4 g hg = adjOrbit δ r ψ hh t 4) :
    classicalAdjRight δ r ψ hh t = g := by
  funext k θ
  rw [classicalAdjRight, ← he, evalPoint_funH hg _ (by norm_num)]
  simp [meanZero, hm]

theorem classicalAdjRight_spec (δ r ψ : ℝ) {h : Idx P.d → ℝ → ℝ} (hh : SmoothPer P h)
    (t : ℝ) : ∃ hg : SmoothPer P (classicalAdjRight δ r ψ hh t),
      (∀ k, ∫ θ in (0 : ℝ)..(2 * π), classicalAdjRight δ r ψ hh t k θ = 0) ∧
        ∀ s, funH P s _ hg = adjOrbit δ r ψ hh t s := by
  obtain ⟨g, hg, hm, he⟩ := exists_adjOrbit_slice δ r ψ hh t
  rw [classicalAdjRight_of_rep δ r ψ hh t hg hm (he 4)]
  exact ⟨hg, hm, he⟩

private lemma classicalAdjRight_eq (δ r ψ : ℝ) {h : Idx P.d → ℝ → ℝ} (hh : SmoothPer P h)
    (t s : ℝ) (hs : 1 < s) (k : Idx P.d) (θ : ℝ) :
    classicalAdjRight δ r ψ hh t k θ = evalPoint s k θ (adjOrbit δ r ψ hh t s) := by
  obtain ⟨hg, hm, he⟩ := classicalAdjRight_spec δ r ψ hh t
  rw [← he s, evalPoint_funH hg _ hs]
  simp [meanZero, hm]

/-- Joint smoothness on the closed half-plane, including the initial edge. -/
theorem classicalAdjRight_contDiffOn (δ r ψ : ℝ) {h : Idx P.d → ℝ → ℝ} (hh : SmoothPer P h)
    (k : Idx P.d) (n : ℕ) :
    ContDiffOn ℝ n (Function.uncurry (fun t θ => classicalAdjRight δ r ψ hh t k θ))
      (Ici 0 ×ˢ univ) := by
  let s : ℝ := n + 4
  have H := evalPoint_contDiff k n s (by dsimp [s]; linarith)
  have Ho := Taq_smooth_orbit δ r ψ s hh n
  have HF : MapsTo (Prod.fst : ℝ × ℝ → ℝ) (Ici 0 ×ˢ univ) (Ici 0) := fun _ hx => hx.1
  apply ((H.comp contDiff_snd).contDiffOn.clm_apply
    (Ho.comp contDiffOn_fst HF)).congr
  intro x _
  exact classicalAdjRight_eq δ r ψ hh x.1 s (by dsimp [s]; linarith [Nat.cast_nonneg (α := ℝ) n]) k x.2

/-- At time zero the classical representative is the initial datum minus its class averages. -/
theorem classicalAdjRight_zero (δ r ψ : ℝ) {h : Idx P.d → ℝ → ℝ} (hh : SmoothPer P h) :
    classicalAdjRight δ r ψ hh 0 = meanZero h := by
  funext k θ
  rw [classicalAdjRight, adjOrbit, Taq_zero, ContinuousLinearMap.id_apply,
    evalPoint_funH hh 4 (by norm_num)]

/-- At every nonnegative time, the angular function's time derivative is the
adjoint image with its class averages subtracted. -/
theorem classicalAdjRight_pde (δ r : ℝ) {h : Idx P.d → ℝ → ℝ} (hh : SmoothPer P h)
    (t : ℝ) (ht : 0 ≤ t) (k : Idx P.d) (θ : ℝ) :
    HasDerivWithinAt (fun τ => classicalAdjRight δ r 0 hh τ k θ)
      (meanZero (Ladj P δ (qvec P δ (2 * P.K * r)) (classicalAdjRight δ r 0 hh t)) k θ)
      (Ici 0) t := by
  let v := classicalAdjRight δ r 0 hh t
  obtain ⟨hv, hm, he⟩ := classicalAdjRight_spec δ r 0 hh t
  obtain ⟨g, hg, hd⟩ := Taq_smooth_orbit_deriv δ r 0 4 hh
  have hi : DualAbs.Gen (sgQa δ r 0 4) (funH P 4 h hh) (funH P 4 g hg) := by
    change HasDerivWithinAt (fun τ => Taq δ r 0 4 τ (funH P 4 h hh)) _ _ _
    simpa only [Taq_zero, ContinuousLinearMap.id_apply] using hd 0 le_rfl
  have hcur := DualAbs.gen_T _ hi ht
  change DualAbs.Gen (sgQa δ r 0 4) (adjOrbit δ r 0 hh t 4) (adjOrbit δ r 0 hg t 4) at hcur
  rw [← he 4] at hcur
  have hq := (smoothPer_qvec (P := P) δ (2 * P.K * r)).rot_vec 0
  have hL : DualAbs.Gen (sgQa δ r 0 4) (funH P 4 _ hv)
      (funH P 4 _ (SmoothPer.ladj hq hv δ)) := Taq_generator δ r 0 4 hv hm
  have H := (evalPoint 4 k θ).hasFDerivAt.comp_hasDerivWithinAt t (hd t ht)
  change HasDerivWithinAt _ (evalPoint 4 k θ (adjOrbit δ r 0 hg t 4)) _ _ at H
  rw [DualAbs.gen_unique _ hcur hL, evalPoint_funH _ _ (by norm_num), Nonlin.rotv_zero] at H
  exact H

/-- The PDE for a global classical extension follows at the initial edge as
well as at positive times by uniqueness of the right derivative. -/
theorem classicalAdjRight_extension_pde (δ r : ℝ) {h : Idx P.d → ℝ → ℝ}
    (hh : SmoothPer P h) {F : ℝ → Idx P.d → ℝ → ℝ}
    (hF : ∀ k, ContDiff ℝ 2 (Function.uncurry (fun t θ => F t k θ)))
    (he : ∀ t, 0 ≤ t → F t = classicalAdjRight δ r 0 hh t) :
    ∃ c : ℝ → Idx P.d → ℝ, ∀ t, 0 ≤ t → ∀ k θ,
      Ito.dt (fun u x => F u k x) t θ = Ladj P δ (qvec P δ (2 * P.K * r)) (F t) k θ + c t k := by
  let L (t : ℝ) := Ladj P δ (qvec P δ (2 * P.K * r)) (F t)
  refine ⟨fun t k => -((2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), L t k θ), ?_⟩
  intro t ht k θ
  have HC := (Ito.hasDerivAt_g_t (hF k) t θ).hasDerivWithinAt (s := Ici 0)
  have HR := (classicalAdjRight_pde δ r hh t ht k θ).congr
    (f₁ := fun u => F u k θ) (fun u hu => congrFun (congrFun (he u hu) k) θ)
    (congrFun (congrFun (he t ht) k) θ)
  have D := (uniqueDiffOn_Ici (0 : ℝ) t ht).eq_deriv _ HC HR
  rw [← he t ht] at D
  exact D.trans (sub_eq_add_neg ..)

end Kuramoto.T1
