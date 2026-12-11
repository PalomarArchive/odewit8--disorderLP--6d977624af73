module

public import KuramotoLean.T1.ZeroDisorder
public import KuramotoLean.T1.SemigroupInterpolation

/-! # T1-6: the Sobolev domain of the adjoint generator

The heat part is minus one half times the identity in normalized
Fourier coordinates. The first-order remainder gains one level relative to
the generator. Applying this identity twice recovers the full domain. -/

@[expose] public section

noncomputable section

namespace Kuramoto.T1

variable {P : Params}

private lemma inclH_eq_of_diff {a b c d : ℝ} (hab : b ≤ a) (hcd : d ≤ c)
    (h : b - a = d - c) : inclH P a b hab = inclH P c d hcd := by
  ext u k n; rw [inclH_apply, inclH_apply, h]

/-- Every generator pair of the adjoint semigroup at level one is given by
a level-three vector and the concrete second-order differential operator. -/
theorem adjoint_domain_one (δ r ψ : ℝ) {v f : Hd P}
    (h : DualAbs.Gen (sgQa δ r ψ 1) v f) :
    ∃ z : Hd P, inclH P 3 1 (by norm_num) z = v ∧ (profRot (P := P) δ r ψ).Ladj_H δ 3 z = f := by
  let Q := profRot (P := P) δ r ψ
  let J := (inclH P 2 1 (by norm_num)).restrictScalars ℝ
  let I := (inclH P 1 (-1) (by norm_num)).restrictScalars ℝ
  have hd := I.hasFDerivAt.comp_hasDerivWithinAt 0 h
  have hi (t : ℝ) : Taq δ r ψ (-1) t (I v) = I (Taq δ r ψ 1 t v) :=
    (DFunLike.congr_fun (Taq_incl (P := P) δ r ψ (s := 1) (t := -1) (by norm_num) t) v).symm
  have hlow : DualAbs.Gen (sgQa δ r ψ (-1)) (I v) (I f) := hd.congr (fun t _ => hi t) (hi 0)
  have hstrong := gen_Taq δ r ψ (-1) v
  norm_num only at hstrong
  have he : Q.Ladj_H δ 1 v = I f := DualAbs.gen_unique _ hstrong hlow
  have hJ : inclH P (1 - 1) (1 - 2) (by norm_num) = inclH P 2 1 (by norm_num) :=
    inclH_eq_of_diff _ _ (by norm_num)
  have hJJ (x : Hd P) : J (J x) = I x := by
    have h1 := inclH_eq_of_diff (P := P) (a := 0) (b := -1) (c := 2) (d := 1)
      (by norm_num) (by norm_num) (by norm_num)
    have h2 := inclH_eq_of_diff (P := P) (a := 1) (b := 0) (c := 2) (d := 1)
      (by norm_num) (by norm_num) (by norm_num)
    have hh := inclH_trans P (s := 1) (m := 0) (a := -1) (by norm_num) (by norm_num) x
    rwa [h1, h2] at hh
  have he' : (-(1/2 : ℝ)) • v + J (Q.Badj δ 1 v) = J (J f) := by
    rw [hJJ, ← he]
    simp only [Prof.Ladj_H, add_apply, smul_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply, hJ, J]
  let w := (2 : ℝ) • (Q.Badj δ 1 v - J f)
  have hw : J w = v := by
    dsimp only [w]; rw [map_smul, map_sub, ← he']; module
  let z := (2 : ℝ) • (Q.Badj δ 2 w - f)
  have hz : J z = w := by
    dsimp only [z, w]; rw [map_smul, map_sub]
    change (2:ℝ) • (inclH P 2 1 _ (Q.Badj δ 2 w) - J f) = _
    rw [← Prof.Badj_incl, show inclH P 2 1 _ w = v from hw]
  have hv : inclH P 3 1 (by norm_num) z = v := by
    rw [← inclH_trans P (s := 3) (m := 2) (a := 1) (by norm_num) (by norm_num)]
    rw [inclH_eq_of_diff (P := P) (a := 3) (b := 2) _ (by norm_num) (by norm_num : (2:ℝ)-3 = 1-2)]
    exact (congrArg J hz).trans hw
  refine ⟨z, hv, ?_⟩
  have hg := gen_Taq δ r ψ 1 z
  norm_num only at hg
  rw [ContinuousLinearMap.coe_restrictScalars', hv] at hg
  exact DualAbs.gen_unique _ hg h

end Kuramoto.T1
