module

public import KuramotoLean.T1.PerturbInverse
public import KuramotoLean.T1.PerturbDomain

/-! # T1-6: the augmented adjoint is invertible at the base profile

The neutral projection supplies the missing scalar equation. The level-three
domain identification upgrades the semigroup resolvent to the fixed Sobolev
spaces in which nearby generators are compared.
-/

@[expose] public section

noncomputable section

open Set Real

namespace Kuramoto.T1

open SpecEnergy

variable (P : Params) (hK : 1 < P.K)

local notation "r₀" => BranchData.r₀ (stBranch P hK)
local notation "D₀" => V0Data.prof (v0Data_zero P hK)
local notation "Pr" => ProfileData.P0adj D₀ 1 0
local notation "J" => ContinuousLinearMap.restrictScalars ℝ (inclH P 3 1 (by norm_num))

/-- Level-three to level-one adjoint operator augmented by the fixed base neutral projection. -/
def augmentedAdjoint (δ r : ℝ) : Hd P →L[ℝ] Hd P :=
  (profRot δ r 0).Ladj_H δ 3 + (Pr).comp J

lemma augmentedAdjoint_apply (δ r : ℝ) (u : Hd P) :
    augmentedAdjoint P hK δ r u =
      (profRot δ r 0).Ladj_H δ 3 u + Pr (inclH P 3 1 (by norm_num) u) := rfl

private lemma gen_fixed_sub {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : DualAbs.SG E) {x y z : E}
    (hx : ∀ t, 0 ≤ t → S.T t x = x) (hy : DualAbs.Gen S y (-z)) :
    DualAbs.Gen S (x - y) z := by
  have hd := hy.const_sub x
  rw [neg_neg] at hd
  refine hd.congr (fun t ht => ?_) ?_
  · rw [map_sub, hx t ht]
  · rw [map_sub, hx 0 le_rfl]

/-- At zero disorder the augmented adjoint has a bounded two-sided inverse. -/
theorem augmentedAdjoint_base_isUnit : IsUnit (augmentedAdjoint P hK 0 r₀) := by
  rw [ContinuousLinearMap.isUnit_iff_bijective]
  constructor
  · have hinj (z : Hd P) (hz : augmentedAdjoint P hK 0 r₀ z = 0) : z = 0 := by
      let f := (profRot (P := P) 0 r₀ 0).Ladj_H 0 3 z
      have hgen : DualAbs.Gen (sgQa 0 r₀ 0 1) (J z) f := by
        simpa only [show (1:ℝ)+2 = 3 by norm_num] using (gen_Taq 0 r₀ 0 1 z)
      have hr := P0adj_of_adj_gen P hK hgen
      change f + Pr (J z) = 0 at hz
      have hp := congrArg (fun w : Hd P => Pr w) hz
      simp only [map_add, map_zero, hr, zero_add, adjProjection_idempotent] at hp
      rw [hp, add_zero] at hz
      rw [hz] at hgen
      have h0 := adj_gen_zero_transverse P hK hp hgen
      exact Moments.inclH_injective (P := P) (s := 3) (t := 1) (by norm_num)
        (h0.trans (map_zero _).symm)
    intro x y he
    exact sub_eq_zero.mp (hinj (x-y) (by rw [map_sub, he, sub_self]))
  · intro y
    let x := Pr y - adjReducedResolvent P hK y
    have hg : DualAbs.Gen (sgQa 0 r₀ 0 1) x (y - Pr y) :=
      gen_fixed_sub _ (fun t ht => Taq_P0adj_fixed P hK 1 0 ht y) (adjReducedResolvent_gen P hK y)
    obtain ⟨z, hz, hf⟩ := adjoint_domain_one 0 r₀ 0 hg
    refine ⟨z, ?_⟩
    rw [augmentedAdjoint_apply, hf, hz]
    simp only [x, map_sub, adjProjection_idempotent, P0adj_adjReducedResolvent, sub_zero, sub_add_cancel]

end Kuramoto.T1
