module

public import KuramotoLean.T1.ZeroDisorder
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # T1-6: the zero-disorder reduced adjoint resolvent

Integrating the decaying part of the semigroup gives the inverse of minus its
generator on the transverse space. All data and generator limits are read in H¹.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Real Filter Topology

namespace Kuramoto.T1

open SpecEnergy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma gen_integral_Ioi (S : DualAbs.SG E) (x : E)
    (hi : IntegrableOn (fun t => S.T t x) (Ioi 0)) :
    DualAbs.Gen S (∫ t in Ioi (0 : ℝ), S.T t x) (-x) := by
  let f := fun t => S.T t x
  have shift (s : ℝ) (hs : 0 ≤ s) :
      S.T s (∫ t in Ioi (0 : ℝ), f t) = (∫ t in Ioi (0 : ℝ), f t) - ∫ t in (0 : ℝ)..s, f t := by
    rw [← (S.T s).integral_comp_comm hi]
    have htr := (measurePreserving_add_left (volume : Measure ℝ) s).setIntegral_preimage_emb
      (Homeomorph.addLeft s).isClosedEmbedding.measurableEmbedding f (Ioi s)
    have hpre : (fun t : ℝ => s + t) ⁻¹' Ioi s = Ioi 0 := by ext t; simp
    rw [hpre] at htr
    calc
      _ = ∫ t in Ioi (0 : ℝ), f (s + t) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro t ht
        simp only [f, S.add s t hs ht.le, ContinuousLinearMap.comp_apply]
      _ = _ := htr
      _ = _ := by
        have h := intervalIntegral.integral_interval_add_Ioi hi (hi.mono_set (Ioi_subset_Ioi hs))
        change (∫ t in Ioi s, f t) = _
        change (∫ t in (0 : ℝ)..s, f t) + _ = _ at h
        rw [← h]; abel
  have hc : ContinuousOn f (Ioi 0) := (S.cont x).mono Ioi_subset_Ici_self
  have hd := intervalIntegral.integral_hasDerivWithinAt_right (a := 0) (b := 0)
    (s := Ici 0) (t := Ioi 0) (f := f) (IntervalIntegrable.refl)
    (hc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Ioi 0)
    (((S.cont x) 0 le_rfl).mono Ioi_subset_Ici_self)
  have he : f 0 = x := by simp [f, S.zero]
  rw [he] at hd
  exact (hd.const_sub _).congr (fun t ht => shift t ht) (shift 0 le_rfl)

omit [CompleteSpace E] in
private lemma gen_sub_of_eq (S : DualAbs.SG E) {x y z : E}
    (hx : DualAbs.Gen S x z) (hy : DualAbs.Gen S y z) : DualAbs.Gen S (x - y) 0 := by
  simpa only [DualAbs.Gen, map_sub, sub_self, Pi.sub_def] using hx.sub hy

omit [CompleteSpace E] in
private lemma gen_map_const (S : DualAbs.SG E) (A : E →L[ℝ] E)
    {x y : E} (h : DualAbs.Gen S x y) (hc : ∀ t, 0 ≤ t → A (S.T t x) = A x) : A y = 0 := by
  have hd := A.hasFDerivAt.comp_hasDerivWithinAt 0 h
  have hd' : HasDerivWithinAt (fun _ : ℝ => A x) (A y) (Ici 0) 0 :=
    hd.congr (fun t ht => (hc t ht).symm) (hc 0 le_rfl).symm
  exact (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ hd' (hasDerivWithinAt_const 0 _ _)

variable (P : Params) (hK : 1 < P.K)

local notation "r₀" => BranchData.r₀ (stBranch P hK)
local notation "D₀" => V0Data.prof (v0Data_zero P hK)
local notation "Q₀" => (ContinuousLinearMap.id ℝ (Hd P) - (ProfileData.P0adj D₀ 1 0))

private lemma orbit_majorant (u : Hd P) {g C : ℝ} (hg : 0 < g)
    (h : ∀ t, 0 ≤ t → ‖Taq 0 r₀ 0 1 t (Q₀ u)‖ ≤ C * exp (-g * t) * ‖Q₀ u‖) :
    IntegrableOn (fun t => Taq 0 r₀ 0 1 t (Q₀ u)) (Ioi 0) ∧
      ‖∫ t in Ioi (0 : ℝ), Taq 0 r₀ 0 1 t (Q₀ u)‖ ≤ (C/g) * ‖Q₀ u‖ := by
  have hi := ((integrableOn_exp_mul_Ioi (neg_neg_of_pos hg) 0).const_mul C).mul_const ‖Q₀ u‖
  have hle : ∀ᵐ t : ℝ ∂volume.restrict (Ioi 0),
      ‖Taq 0 r₀ 0 1 t (Q₀ u)‖ ≤ C * exp (-g * t) * ‖Q₀ u‖ :=
    (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun t ht => h t ht.le)
  refine ⟨hi.mono' (((Taq_cont 0 r₀ 0 1 (Q₀ u)).mono Ioi_subset_Ici_self).aestronglyMeasurable
    measurableSet_Ioi) hle, ?_⟩
  apply (norm_integral_le_of_norm_le hi hle).trans_eq
  rw [integral_mul_const, integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos hg)]
  simp [div_eq_mul_inv]

private lemma orbit_integrable (u : Hd P) :
    IntegrableOn (fun t => Taq 0 r₀ 0 1 t (Q₀ u)) (Ioi 0) := by
  obtain ⟨g, hg, C, _, h⟩ := Taq_projected_decay_zero P hK
  exact (orbit_majorant P hK u hg (fun t ht => h 0 t u ht)).1

/-- The reduced resolvent at spectral parameter zero, with the sign convention
`(-L₀*)⁻¹` on the complement of the left neutral mode. -/
def adjReducedResolvent : Hd P →L[ℝ] Hd P :=
  let R : Hd P →ₗ[ℝ] Hd P := {
    toFun := fun u => ∫ t in Ioi (0 : ℝ), Taq 0 r₀ 0 1 t (Q₀ u)
    map_add' := by
      intro u v
      simp only [map_add]
      exact integral_add (orbit_integrable P hK u) (orbit_integrable P hK v)
    map_smul' := by
      intro c u
      simp only [map_smul, integral_smul, RingHom.id_apply] }
  LinearMap.mkContinuousOfExistsBound R (by
    obtain ⟨g, hg, C, hC, h⟩ := Taq_projected_decay_zero P hK
    refine ⟨C/g * ‖Q₀‖, fun u => ?_⟩
    exact (orbit_majorant P hK u hg (fun t ht => h 0 t u ht)).2.trans (by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left ((Q₀).le_opNorm _) (by positivity)))

/-- The reduced resolvent solves the generator equation for every right-hand side. -/
theorem adjReducedResolvent_gen (u : Hd P) :
    DualAbs.Gen (sgQa 0 r₀ 0 1) (adjReducedResolvent P hK u) (-(u - (ProfileData.P0adj D₀ 1 0) u)) :=
  gen_integral_Ioi (sgQa 0 r₀ 0 1) (Q₀ u) (orbit_integrable P hK u)

lemma adjProjection_idempotent (D : ProfileData P) (u : Hd P) :
    D.P0adj 1 0 (D.P0adj 1 0 u) = D.P0adj 1 0 u := by
  apply ext_inner_right ℝ
  intro x
  simp only [← re_inner_Hd, ← D.P0adj_adjoint]
  have h := DFunLike.congr_fun (D.P0_comp_P0 (s := -1) le_rfl 0) x
  change D.P0 (-1) 0 (D.P0 (-1) 0 x) = D.P0 (-1) 0 x at h
  rw [h]

/-- The reduced resolvent takes values in the transverse space. -/
theorem P0adj_adjReducedResolvent (u : Hd P) :
    (ProfileData.P0adj D₀ 1 0) (adjReducedResolvent P hK u) = 0 := by
  change (ProfileData.P0adj D₀ 1 0) (∫ t in Ioi (0 : ℝ), Taq 0 r₀ 0 1 t (Q₀ u)) = 0
  rw [← (ProfileData.P0adj D₀ 1 0).integral_comp_comm (orbit_integrable P hK u)]
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro t ht
  rw [← ContinuousLinearMap.comp_apply, ← Taq_comm_P0adj _ (selfCons_zero_stBranch P hK) 1 0 ht.le,
    ContinuousLinearMap.comp_apply]
  change Taq 0 r₀ 0 1 t ((ProfileData.P0adj D₀ 1 0) (u - (ProfileData.P0adj D₀ 1 0) u)) = 0
  rw [map_sub, adjProjection_idempotent, sub_self, map_zero]

/-- The neutral coefficient of every vector in the generator range vanishes. -/
theorem P0adj_of_adj_gen {x y : Hd P} (h : DualAbs.Gen (sgQa 0 r₀ 0 1) x y) :
    (ProfileData.P0adj D₀ 1 0) y = 0 := by
  apply gen_map_const _ _ h
  intro t ht
  change (ProfileData.P0adj D₀ 1 0) (Taq 0 r₀ 0 1 t x) = _
  rw [← ContinuousLinearMap.comp_apply, ← Taq_comm_P0adj _ (selfCons_zero_stBranch P hK) 1 0 ht,
    ContinuousLinearMap.comp_apply, Taq_P0adj_fixed P hK 1 0 ht x]

/-- The sole transverse fixed generator vector is zero. -/
theorem adj_gen_zero_transverse {u : Hd P} (hu : (ProfileData.P0adj D₀ 1 0) u = 0)
    (hgen : DualAbs.Gen (sgQa 0 r₀ 0 1) u 0) : u = 0 := by
  obtain ⟨g, hg, C, hC, hdec⟩ := Taq_projected_decay_zero P hK
  let t := log (C + 1) / g
  have ht : 0 ≤ t := div_nonneg (Real.log_nonneg (by linarith)) hg.le
  have hf := DualAbs.gen_integral _ hgen ht
  change Taq 0 r₀ 0 1 t u = u + ∫ s in (0 : ℝ)..t, Taq 0 r₀ 0 1 s 0 at hf
  simp only [map_zero, intervalIntegral.integral_zero, add_zero] at hf
  have h := hdec 0 t u ht
  rw [hu, sub_zero, hf] at h
  have he : -g * t = -log (C + 1) := by dsimp [t]; field_simp
  rw [he, Real.exp_neg, Real.exp_log (by linarith)] at h
  have hl : C * (C + 1)⁻¹ < 1 := by rw [← div_eq_mul_inv, div_lt_one (by linarith)]; linarith
  by_contra hn
  exact (not_lt_of_ge h) (by simpa using mul_lt_mul_of_pos_right hl (norm_pos_iff.mpr hn))

/-- The solution in the transverse space is unique. -/
theorem eq_adjReducedResolvent {x y : Hd P} (hx : (ProfileData.P0adj D₀ 1 0) x = 0)
    (hgen : DualAbs.Gen (sgQa 0 r₀ 0 1) x (-(y - (ProfileData.P0adj D₀ 1 0) y))) :
    x = adjReducedResolvent P hK y := by
  apply sub_eq_zero.mp
  apply adj_gen_zero_transverse P hK (by rw [map_sub, hx, P0adj_adjReducedResolvent, sub_zero])
  exact gen_sub_of_eq _ hgen (adjReducedResolvent_gen P hK y)

end Kuramoto.T1
