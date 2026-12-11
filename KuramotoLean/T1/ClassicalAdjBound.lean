module

public import KuramotoLean.NoiseMoments2
public import KuramotoLean.T2.Corollaries

/-! # T1-6: bounded angular derivative of the classical adjoint orbit -/

@[expose] public section
noncomputable section

open Real Set
namespace Kuramoto.T1
open Moments
variable {P : Params} {δ r : ℝ} {hr : SelfCons P δ r} {V : V0Data P δ r}

/-- At large time, full adjoint regularity controls the spatial derivative. -/
private theorem derivative_bound_tail (I : LinearInputsFor P δ r hr V)
    {h : Idx P.d → ℝ → ℝ} (hh : SmoothPer P h)
    (F : ℝ → Idx P.d → ℝ → ℝ) (hf : ∀ t, SmoothPer P (F t))
    (he : ∀ t, 0 ≤ t → funH P 1 (F t) (hf t) = I.Tadj 1 0 t (funH P 1 h hh))
    (k : Idx P.d) :
    ∃ B : ℝ, ∀ t θ : ℝ, 1 ≤ t → |_root_.deriv (F t k) θ| ≤ B := by
  let L := (sqrt (P.lam k))⁻¹
  have hL : 0 ≤ L := inv_nonneg.mpr (sqrt_nonneg _)
  let A := I.Cadj 1 0
  have hA : 0 < A := I.Cadj_pos _ _
  let M := A * 2 * ‖funH P 1 h hh‖
  have hM : 0 ≤ M := by dsimp [M]; positivity
  refine ⟨(sobC (3/2) + 1) * (L*M), fun t θ ht => ?_⟩
  have ht0 : 0 < t := one_pos.trans_le ht
  obtain ⟨b,hb,hn⟩ := I.adj_reg 1 (by norm_num) le_rfl 0 le_rfl I.γadj_pos 0 t (funH P 1 h hh) ht0
  norm_num only at hb hn
  have eb : b = funH P 3 (F t) (hf t) := inclH_injective (P := P) (by norm_num : (1:ℝ) ≤ 3)
    (hb.trans ((he t ht0.le).symm.trans (funH_incl (hf t) 3 1 (by norm_num)).symm))
  rw [eb] at hn
  have hbound : ‖funH P 3 (F t) (hf t)‖ ≤ M := by
    refine hn.trans ?_
    dsimp [M, A]
    simp only [zero_mul, exp_zero, one_mul, rpow_neg_one]
    gcongr; linarith [inv_le_one_of_one_le₀ ht]
  apply sob_deriv_le (hf t k) (ε := 3/2) (by norm_num) (mul_nonneg hL hM) _ θ
  rw [show (3/2 + 3/2 : ℝ) = 3 by norm_num]
  exact (norm_funH_comp_le (hf t) 3 k).trans (mul_le_mul_of_nonneg_left hbound hL)

/-- A smooth periodic extension supported in time above `-1` has the global
angular derivative bound required by `Moments.AdjSmooth`. -/
theorem classicalAdj_bdd (I : LinearInputsFor P δ r hr V)
    {h : Idx P.d → ℝ → ℝ} (hh : SmoothPer P h)
    (F : ℝ → Idx P.d → ℝ → ℝ)
    (hC : ∀ k (n : ℕ), ContDiff ℝ n (Function.uncurry fun t θ => F t k θ))
    (hp : ∀ t k, Function.Periodic (F t k) (2*π))
    (hneg : ∀ t, t ≤ -1 → ∀ k θ, F t k θ = 0)
    (he : ∀ t, 0 ≤ t → ∀ hf : SmoothPer P (F t),
      funH P 1 (F t) hf = I.Tadj 1 0 t (funH P 1 h hh)) :
    ∃ C : ℝ, ∀ t k θ, |Ito.dθ (fun s z => F s k z) t θ| ≤ C := by
  have hf (t) : SmoothPer P (F t) := fun k =>
    ⟨fun n => (hC k n).comp (contDiff_const.prodMk contDiff_id), hp t k⟩
  have each (k : Idx P.d) : ∃ B : ℝ, ∀ t θ : ℝ, |Ito.dθ (fun s z => F s k z) t θ| ≤ B := by
    obtain ⟨B,hB⟩ := derivative_bound_tail I hh F hf (fun t ht => he t ht _) k
    let D := fun p : ℝ × ℝ => |Ito.dθ (fun s z => F s k z) p.1 p.2|
    have hc : Continuous D := (Ito.continuous_dθ (hC k 2)).abs
    obtain ⟨A,hA⟩ := ((isCompact_Icc (a := (-1:ℝ)) (b := 1)).prod
      (isCompact_Icc (a := (0:ℝ)) (b := 2*π))).bddAbove_image hc.continuousOn
    refine ⟨max 0 (max A B), fun t θ => ?_⟩
    by_cases hn : t ≤ -1
    · have hzero : F t k = fun _ => 0 := funext (hneg t hn k)
      simp only [Ito.dθ, hzero, deriv_const', abs_zero]
      exact le_max_left _ _
    by_cases ht : 1 ≤ t
    · exact (hB t θ ht).trans ((le_max_right _ _).trans (le_max_right _ _))
    let period := 2*π
    have hper : 0 < period := by dsimp [period]; positivity
    let z := toIcoMod hper 0 θ
    have hz := toIcoMod_mem_Ico' hper θ
    have heq : D (t,θ) = D (t,z) := by
      have hh := (T2.periodic_deriv' (hp t k)).zsmul (toIcoDiv hper 0 θ) z
      rw [toIcoMod_add_toIcoDiv_zsmul] at hh
      exact congrArg abs hh
    change D (t,θ) ≤ _
    rw [heq]
    apply (hA ⟨(t,z), ?_, rfl⟩).trans ((le_max_left _ _).trans (le_max_right _ _))
    exact ⟨⟨by linarith, by linarith⟩, hz.1, hz.2.le⟩
  choose B hB using each
  exact ⟨∑ k, |B k|, fun t k θ => (hB k t θ).trans ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun j => |B j|) (fun j _ => abs_nonneg _) (Finset.mem_univ k)))⟩

end Kuramoto.T1
