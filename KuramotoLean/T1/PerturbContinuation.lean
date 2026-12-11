module

public import KuramotoLean.T1.PerturbOperator
public import KuramotoLean.T1.PerturbBaseEquiv
public import Mathlib.Analysis.Normed.Ring.Units

/-! # T1-6: continuation of the adjoint neutral vector on the stationary branch -/

@[expose] public section

noncomputable section

open Set Real Filter Topology

namespace Kuramoto.T1

open SpecEnergy

variable {P : Params}

private lemma local_inverse_bound (A : Hd P →L[ℝ] Hd P) (hA : IsUnit A) :
    ∃ ε > (0 : ℝ), ∃ M > (0 : ℝ), ∀ B : Hd P →L[ℝ] Hd P, ‖B-A‖ < ε →
      IsUnit B ∧ ‖Ring.inverse B‖ ≤ M := by
  obtain ⟨a, rfl⟩ := hA
  have hc := (NormedRing.inverse_continuousAt a).norm
  have hunit : ∀ᶠ B in 𝓝 (a : Hd P →L[ℝ] Hd P), IsUnit B := Units.isOpen.mem_nhds a.isUnit
  have hh : ∀ᶠ B in 𝓝 (a : Hd P →L[ℝ] Hd P),
      IsUnit B ∧ ‖Ring.inverse B‖ < ‖Ring.inverse (a : Hd P →L[ℝ] Hd P)‖ + 1 :=
    hunit.and (hc.eventually_lt_const (by linarith))
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp hh
  exact ⟨ε, hε, _, by positivity, fun B hB =>
    let h := hb (show B ∈ Metric.ball (a : Hd P →L[ℝ] Hd P) ε by simpa [dist_eq_norm] using hB)
    ⟨h.1, h.2.le⟩⟩

/-- Translation invariance annihilates the image of the adjoint in the
level-minus-one / level-one pairing. -/
private lemma tangent_annihilates {δ r : ℝ} (hr : SelfCons P δ r) (z : Hd P) :
    inner ℝ (funH P (-1) (dqfun P δ r) (smoothPer_dqvec δ _))
      ((profRot (P := P) δ r 0).Ladj_H δ 3 z) = 0 := by
  let d := funH P (-1) (dqfun P δ r) (smoothPer_dqvec δ _)
  let hq := smoothPer_qvec (P := P) δ (2*P.K*r)
  have he : Lop P δ (qvec P δ (2*P.K*r)) (dqfun P δ r) = fun _ _ => 0 :=
    funext fun k => funext (Lop_deriv_q P δ r hr.momC_qvec k)
  have hl : (Prof.ofSmooth hq).Lop_H δ (-1) d = 0 := by
    refine (Lop_H_funH hq (u := dqfun P δ r) (smoothPer_dqvec δ _)
      (fun k => (hq k).integral_deriv) δ (-1)).trans ?_
    exact (funH_congr (P := P) _ he _ (fun _ => SPer.zero)).trans (funH_zero _ _)
  have h := duality_Hd hq δ (-1) d z
  norm_num only at h
  rw [hl, inner_zero_left] at h
  rw [profRot_zero_phase]
  exact h.symm

private lemma base_augmented_v0 (P : Params) (hK : 1 < P.K) :
    let r := (stBranch P hK).r₀
    let V := v0Data_zero P hK
    augmentedAdjoint P hK 0 r (V.prof.v0 3) = V.prof.v0 1 := by
  let r := (stBranch P hK).r₀
  let V := v0Data_zero P hK
  let D := V.prof
  have gen := gen_Taq (P := P) 0 r 0 1 (D.v0 3)
  norm_num only at gen
  rw [ContinuousLinearMap.coe_restrictScalars', D.v0_incl] at gen
  have hfix (t : ℝ) (ht : 0 ≤ t) : Taq 0 r 0 1 t (D.v0 1) = D.v0 1 := by
    simpa only [rotH_zero, ContinuousLinearMap.id_apply] using Taq_v0_fixed V 1 0 ht
  have hz : DualAbs.Gen (sgQa 0 r 0 1) (D.v0 1) 0 :=
    (hasDerivWithinAt_const 0 (Ici 0) (D.v0 1)).congr hfix (hfix 0 le_rfl)
  have hker := DualAbs.gen_unique _ gen hz
  have hp := D.pdq (-1) le_rfl
  norm_num only at hp
  dsimp only
  rw [augmentedAdjoint_apply, hker, zero_add, D.v0_incl, ProfileData.P0adj_apply,
    rotH_zero, ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply,
    re_inner_Hd, ← real_inner_comm (D.dq (-1)) (D.v0 1), ← re_inner_Hd, hp, one_smul]

private lemma norm_augmented_sub (P : Params) (hK : 1 < P.K) (δ r : ℝ) :
    let r₀ := (stBranch P hK).r₀
    ‖augmentedAdjoint P hK δ r - augmentedAdjoint P hK 0 r₀‖ ≤
      ‖(profRot (P := P) δ r 0).Badj δ 3 - (profRot (P := P) 0 r₀ 0).Badj 0 3‖ := by
  dsimp only
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  simp only [sub_apply, augmentedAdjoint_apply, add_sub_add_right_eq_sub,
    Prof.Ladj_H, add_apply, smul_apply, ContinuousLinearMap.comp_apply, add_sub_add_left_eq_sub,
    ContinuousLinearMap.coe_restrictScalars', ← map_sub]
  exact (norm_inclH_le P _ _).trans (( _ - _ : Hd P →L[ℝ] Hd P).le_opNorm x)

/-- A Hilbert-space left kernel vector near the normalized base vector,
with a uniform first-order estimate along the actual stationary branch. -/
theorem weakLeftMode_stBranch (P : Params) (hK : 1 < P.K) :
    let B := stBranch P hK
    let D := (v0Data_zero P hK).prof
    ∃ η > (0 : ℝ), ∃ C > (0 : ℝ), ∀ δ : ℝ, |δ| < η → ∃ w : Hd P,
      (profRot (P := P) δ (B.rδ δ) 0).Ladj_H δ 3 w = 0 ∧
      ‖inclH P 3 1 (by norm_num) w - D.v0 1‖ ≤ C * |δ| := by
  let B := stBranch P hK
  let D := (v0Data_zero P hK).prof
  let A := augmentedAdjoint P hK 0 B.r₀
  obtain ⟨ε, hε, M, hM, hinv⟩ := local_inverse_bound A (augmentedAdjoint_base_isUnit P hK)
  obtain ⟨η, hη, hop⟩ := Badj_perturbation_stBranch P hK
  obtain ⟨N, hN, hop3⟩ := hop 3 (by norm_num)
  obtain ⟨η', hη', hpair⟩ := dqfun_base_pair_near P hK
  have hB := (stBranch_spec P hK).1
  refine ⟨min (min η η') (min B.δ₀ (ε/N)), lt_min (lt_min hη hη') (lt_min hB (div_pos hε hN)),
    M*N*(‖D.v0 3‖+1), by positivity, fun δ hδ => ?_⟩
  obtain ⟨hηδ, hrest⟩ := lt_min_iff.mp hδ
  obtain ⟨ha, hb⟩ := lt_min_iff.mp hηδ
  obtain ⟨hc, hd⟩ := lt_min_iff.mp hrest
  let U := augmentedAdjoint P hK δ (B.rδ δ)
  have hdiff : ‖U - A‖ ≤ N * |δ| := (norm_augmented_sub P hK δ _).trans (hop3 δ ha)
  obtain ⟨hu, hnorm⟩ := hinv U (hdiff.trans_lt (by linarith [(lt_div_iff₀ hN).mp hd]))
  let x := D.v0 3
  let y := D.v0 1
  let v := (Ring.inverse U) ((U - A) x)
  let w := x - v
  have hUw : U w = y := by
    have hu' := DFunLike.congr_fun (Ring.mul_inverse_cancel U hu) ((U - A) x)
    change U v = (U-A) x at hu'
    change U (x-v) = y
    rw [map_sub, hu', sub_apply, sub_sub_cancel]
    exact base_augmented_v0 P hK
  let d := funH P (-1) (dqfun P δ (B.rδ δ)) (smoothPer_dqvec δ _)
  have hdpos : 0 < inner ℝ d y := by
    have hh := hpair δ hb
    simp only [ProfileData.pCLM_apply, rotH_zero, ContinuousLinearMap.id_apply, re_inner_Hd,
      neg_neg] at hh
    change 0 < inner ℝ d (D.v0 1)
    rw [real_inner_comm]
    linarith
  let L := (profRot (P := P) δ (B.rδ δ) 0).Ladj_H δ 3
  let c := (inner ℂ (D.dq (-1)) (inclH P 3 1 (by norm_num) w)).re
  have he : L w + c • y = y := by
    simpa only [U, augmentedAdjoint_apply, ProfileData.P0adj_apply, rotH_zero,
      ContinuousLinearMap.id_apply] using hUw
  have hh := congrArg (inner ℝ d) he
  have hs := stBranch_selfCons P hK δ (abs_lt.mp hc).1 (abs_lt.mp hc).2
  have hz : inner ℝ d (L w) = 0 := tangent_annihilates hs w
  simp only [inner_add_right, real_inner_smul_right, hz, zero_add] at hh
  have hc1 : c = 1 := by nlinarith
  rw [hc1, one_smul] at he
  refine ⟨w, add_right_cancel (he.trans (zero_add y).symm), ?_⟩
  have hv : ‖v‖ ≤ M * (N * |δ|) * ‖x‖ := calc
    _ ≤ ‖Ring.inverse U‖ * ‖(U-A) x‖ := (Ring.inverse U).le_opNorm _
    _ ≤ M * ((N * |δ|) * ‖x‖) :=
      mul_le_mul hnorm (((U-A).le_opNorm x).trans (mul_le_mul_of_nonneg_right hdiff (norm_nonneg x)))
        (norm_nonneg _) hM.le
    _ = _ := by ring
  change ‖inclH P 3 1 _ (x-v) - y‖ ≤ _
  rw [map_sub, show inclH P 3 1 _ x = y from D.v0_incl _ _ _, sub_sub_cancel_left, norm_neg]
  refine (norm_inclH_le P _ v).trans (hv.trans ?_)
  dsimp only [x]; nlinarith [mul_nonneg (mul_nonneg hM.le hN.le) (abs_nonneg δ)]

end Kuramoto.T1
