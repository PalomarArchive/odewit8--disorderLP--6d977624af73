module

public import KuramotoLean.T1.SemigroupFields
public import KuramotoLean.T1.DualAbs
public import KuramotoLean.T1.DualDensity

/-!
# The `dual` field of `LinearInputsFor` for `Tq`, `Taq` (T1-3)

`⟨T(t) u, h⟩ = ⟨u, T*(t) h⟩`, proved by the weak-derivative argument of `DualAbs` (no Duhamel
Fubini): the generator pairs `(incl w, L w)` of `Tq` and `(incl v, L* v)` of `Taq` are in duality by
`duality_Hd`, and the data `incl w` (resp. `incl v`) are dense.
-/

@[expose] public section

noncomputable section

namespace Kuramoto
namespace T1

open Real Set Filter Topology MeasureTheory intervalIntegral

variable {P : Params}

/-- `Tq δ r ψ a` as an abstract semigroup. -/
def sgQ (δ r ψ a : ℝ) : DualAbs.SG (Hd P) where
  T := Tq δ r ψ a
  zero := Tq_zero δ r ψ a
  add := fun t s ht hs => Tq_add δ r ψ a t s ht hs
  cont := Tq_cont δ r ψ a

def sgQa (δ r ψ a : ℝ) : DualAbs.SG (Hd P) where
  T := Taq δ r ψ a
  zero := Taq_zero δ r ψ a
  add := fun t s ht hs => Taq_add δ r ψ a t s ht hs
  cont := Taq_cont δ r ψ a

/-- Generator pairs of `Tq` for all data `w ∈ H^{a+2}`: `(incl w, L_{a+2} w)`. -/
theorem gen_Tq (δ r ψ a : ℝ) (w : Hd P) :
    DualAbs.Gen (sgQ δ r ψ a) ((inclH P (a + 2) a (by linarith)).restrictScalars ℝ w)
      ((profRot (P := P) δ r ψ).Lop_H δ (a + 2) w) := by
  set Q := profRot (P := P) δ r ψ with hQ
  have h := semi_generator' (Q.Bop δ (a + 2)) (a := a) (σ := a + 2) (by ring) w
  have hfun : ∀ t, ((inclH P (a + 2) a (by linarith)).restrictScalars ℝ)
      ((semi P (Q.Bop δ (a + 2))).Tmap t w) = Tq δ r ψ a t (((inclH P (a + 2) a (by linarith)).restrictScalars ℝ) w) := by
    intro t
    have := congrArg (fun A => A w) (Tq_incl (P := P) δ r ψ (s := a + 2) (t := a) (by linarith) t)
    simp only [ContinuousLinearMap.comp_apply] at this
    exact this
  have hval : (-(1 / 2 : ℝ)) • w + ((inclH P (a + 2 - 1) a (by linarith)).restrictScalars ℝ) (Q.Bop δ (a + 2) w) =
      Q.Lop_H δ (a + 2) w := by
    show _ = (-(1 / 2 : ℝ)) • w + ((inclH P (a + 2 - 1) (a + 2 - 2) (by linarith)).restrictScalars ℝ) (Q.Bop δ (a + 2) w)
    rw [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.coe_restrictScalars']
    rw [inclH_congr_target (show a = a + 2 - 2 by ring)]
  rw [hval] at h
  exact h.congr (fun t _ => (hfun t).symm) (hfun 0).symm

theorem gen_Taq (δ r ψ a : ℝ) (w : Hd P) :
    DualAbs.Gen (sgQa δ r ψ a) ((inclH P (a + 2) a (by linarith)).restrictScalars ℝ w)
      ((profRot (P := P) δ r ψ).Ladj_H δ (a + 2) w) := by
  set Q := profRot (P := P) δ r ψ with hQ
  have h := semi_generator' (Q.Badj δ (a + 2)) (a := a) (σ := a + 2) (by ring) w
  have hfun : ∀ t, ((inclH P (a + 2) a (by linarith)).restrictScalars ℝ)
      ((semi P (Q.Badj δ (a + 2))).Tmap t w) = Taq δ r ψ a t (((inclH P (a + 2) a (by linarith)).restrictScalars ℝ) w) := by
    intro t
    have := congrArg (fun A => A w) (Taq_incl (P := P) δ r ψ (s := a + 2) (t := a) (by linarith) t)
    simp only [ContinuousLinearMap.comp_apply] at this
    exact this
  have hval : (-(1 / 2 : ℝ)) • w + ((inclH P (a + 2 - 1) a (by linarith)).restrictScalars ℝ) (Q.Badj δ (a + 2) w) =
      Q.Ladj_H δ (a + 2) w := by
    show _ = (-(1 / 2 : ℝ)) • w + ((inclH P (a + 2 - 1) (a + 2 - 2) (by linarith)).restrictScalars ℝ) (Q.Badj δ (a + 2) w)
    rw [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.coe_restrictScalars']
    rw [inclH_congr_target (show a = a + 2 - 2 by ring)]
  rw [hval] at h
  exact h.congr (fun t _ => (hfun t).symm) (hfun 0).symm

/-- Level covariance of `L*`. -/
theorem Ladj_H_incl (Q : Prof P) (δ : ℝ) {s t s' t' : ℝ} (h : t ≤ s) (hs' : s' = s - 2)
    (ht' : t' = t - 2) (h' : t' ≤ s') (v : Hd P) :
    Q.Ladj_H δ t (inclH P s t h v) = inclH P s' t' h' (Q.Ladj_H δ s v) := by
  subst hs' ht'
  unfold Prof.Ladj_H
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.id_apply]
  rw [Prof.Badj_incl Q δ h v]
  ext k n
  simp only [hd_add_apply, hd_smulR_apply, inclH_apply]
  have a1 : t - 2 - (s - 2) = t - s := by ring
  rw [a1]
  have key : ((freq n ^ (t - 2 - (t - 1)) : ℝ) : ℂ) * ((freq n ^ (t - s) : ℝ) : ℂ) =
      ((freq n ^ (t - s) : ℝ) : ℂ) * ((freq n ^ (s - 2 - (s - 1)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Real.rpow_add (freq_pos n),
      ← Real.rpow_add (freq_pos n)]
    congr 2; ring
  linear_combination (WithLp.ofLp ((Q.Badj δ s) v) k n) * key


/-- Generator duality in the form used by `sg_dual`:
`⟨L_{a+2} w, incl v⟩ = ⟨incl w, L*_{2-a} v⟩`. -/
theorem gen_pair_dual (δ r ψ a : ℝ) (w v : Hd P) :
    inner ℝ ((profRot (P := P) δ r ψ).Lop_H δ (a + 2) w)
        ((inclH P (-a + 2) (-a) (by linarith)).restrictScalars ℝ v) =
      inner ℝ ((inclH P (a + 2) a (by linarith)).restrictScalars ℝ w)
        ((profRot (P := P) δ r ψ).Ladj_H δ (-a + 2) v) := by
  have hq := (smoothPer_qvec (P := P) δ (2 * P.K * r)).rot_vec ψ
  have d := duality_Hd hq δ (a + 2) w ((inclH P (-a + 2) (-a) (by linarith)).restrictScalars ℝ v)
  have e : (2 : ℝ) - (a + 2) = -a := by ring
  rw [e] at d
  have hQ : profRot (P := P) δ r ψ = Prof.ofSmooth hq := rfl
  rw [hQ]
  rw [d]
  have c := Ladj_H_incl (Prof.ofSmooth hq) δ (s := -a + 2) (t := -a) (s' := -a) (t' := -(a + 2))
    (by linarith) (by ring) (by ring) (by linarith) v
  simp only [ContinuousLinearMap.coe_restrictScalars']
  rw [c]
  have sw := ProfileData.inner_inclH_swap (P := P) (a + 2) a (by linarith) (by linarith)
    ((Prof.ofSmooth hq).Ladj_H δ (-a + 2) v) w
  have sw' : inner ℝ ((inclH P (-a) (-(a + 2)) (by linarith))
      ((Prof.ofSmooth hq).Ladj_H δ (-a + 2) v)) w =
      inner ℝ ((Prof.ofSmooth hq).Ladj_H δ (-a + 2) v) (inclH P (a + 2) a (by linarith) w) := by
    rw [inner_Hd_real_eq, inner_Hd_real_eq, sw]
  rw [real_inner_comm, sw', real_inner_comm]


/-- `Tq` and `Taq` have dual generator pairs and these are stable under the semigroups. -/
theorem Tq_dual_basis (δ r ψ a : ℝ) {t : ℝ} (ht : 0 ≤ t) (w v : Hd P) :
    inner ℝ (Tq δ r ψ a t ((inclH P (a + 2) a (by linarith)).restrictScalars ℝ w))
        ((inclH P (-a + 2) (-a) (by linarith)).restrictScalars ℝ v) =
      inner ℝ ((inclH P (a + 2) a (by linarith)).restrictScalars ℝ w)
        (Taq δ r ψ (-a) t ((inclH P (-a + 2) (-a) (by linarith)).restrictScalars ℝ v)) := by
  let Q := profRot (P := P) δ r ψ
  have hS : ∀ w r', 0 ≤ r' → ∃ w', Tq δ r ψ a r' (((inclH P (a + 2) a (by linarith)).restrictScalars ℝ) w) =
      ((inclH P (a + 2) a (by linarith)).restrictScalars ℝ) w' ∧
      Tq δ r ψ a r' (Q.Lop_H δ (a + 2) w) = Q.Lop_H δ (a + 2) w' := by
    intro w r' hr'
    refine ⟨Tq δ r ψ (a + 2) r' w, ?_, ?_⟩
    · have := congrArg (fun A => A w) (Tq_incl (P := P) δ r ψ (s := a + 2) (t := a) (by linarith) r')
      simp only [ContinuousLinearMap.comp_apply] at this
      exact this.symm
    · have g1 := DualAbs.gen_T (sgQ δ r ψ a) (gen_Tq δ r ψ a w) hr'
      have g2 := gen_Tq δ r ψ a (Tq δ r ψ (a + 2) r' w)
      have e : (sgQ δ r ψ a).T r' (((inclH P (a + 2) a (by linarith)).restrictScalars ℝ) w) =
          ((inclH P (a + 2) a (by linarith)).restrictScalars ℝ) (Tq δ r ψ (a + 2) r' w) := by
        have := congrArg (fun A => A w) (Tq_incl (P := P) δ r ψ (s := a + 2) (t := a) (by linarith) r')
        simp only [ContinuousLinearMap.comp_apply] at this
        exact this.symm
      rw [e] at g1
      exact DualAbs.gen_unique _ g1 g2
  have hU : ∀ v r', 0 ≤ r' → ∃ v', Taq δ r ψ (-a) r' (((inclH P (-a + 2) (-a) (by linarith)).restrictScalars ℝ) v) =
      ((inclH P (-a + 2) (-a) (by linarith)).restrictScalars ℝ) v' ∧
      Taq δ r ψ (-a) r' (Q.Ladj_H δ (-a + 2) v) = Q.Ladj_H δ (-a + 2) v' := by
    intro v r' hr'
    refine ⟨Taq δ r ψ (-a + 2) r' v, ?_, ?_⟩
    · have := congrArg (fun A => A v) (Taq_incl (P := P) δ r ψ (s := -a + 2) (t := -a) (by linarith) r')
      simp only [ContinuousLinearMap.comp_apply] at this
      exact this.symm
    · have g1 := DualAbs.gen_T (sgQa δ r ψ (-a)) (gen_Taq δ r ψ (-a) v) hr'
      have g2 := gen_Taq δ r ψ (-a) (Taq δ r ψ (-a + 2) r' v)
      have e : (sgQa δ r ψ (-a)).T r' (((inclH P (-a + 2) (-a) (by linarith)).restrictScalars ℝ) v) =
          ((inclH P (-a + 2) (-a) (by linarith)).restrictScalars ℝ) (Taq δ r ψ (-a + 2) r' v) := by
        have := congrArg (fun A => A v) (Taq_incl (P := P) δ r ψ (s := -a + 2) (t := -a) (by linarith) r')
        simp only [ContinuousLinearMap.comp_apply] at this
        exact this.symm
      rw [e] at g1
      exact DualAbs.gen_unique _ g1 g2
  refine DualAbs.sg_dual (sgQ δ r ψ a) (sgQa δ r ψ (-a))
    (fun y z => ∃ w, y = ((inclH P (a + 2) a (by linarith)).restrictScalars ℝ) w ∧ z = Q.Lop_H δ (a + 2) w)
    (fun y z => ∃ v, y = ((inclH P (-a + 2) (-a) (by linarith)).restrictScalars ℝ) v ∧ z = Q.Ladj_H δ (-a + 2) v)
    ?_ ?_ ?_ ?_ ?_ ⟨w, rfl, rfl⟩ ⟨v, rfl, rfl⟩ ht
  · rintro y z ⟨w, rfl, rfl⟩; exact gen_Tq δ r ψ a w
  · rintro y z ⟨v, rfl, rfl⟩; exact gen_Taq δ r ψ (-a) v
  · rintro y z r' hr' ⟨w, rfl, rfl⟩
    obtain ⟨w', h1, h2⟩ := hS w r' hr'
    exact ⟨w', h1, h2⟩
  · rintro y z r' hr' ⟨v, rfl, rfl⟩
    obtain ⟨v', h1, h2⟩ := hU v r' hr'
    exact ⟨v', h1, h2⟩
  · rintro y z h g ⟨w, rfl, rfl⟩ ⟨v, rfl, rfl⟩
    exact gen_pair_dual δ r ψ a w v


/-- **Duality `⟨T(t) u, h⟩ = ⟨u, T*(t) h⟩`** for all `u` (level `a`) and `h` (level `-a`). -/
theorem Tq_dual (δ r ψ a : ℝ) {t : ℝ} (ht : 0 ≤ t) (u h : Hd P) :
    inner ℝ (Tq δ r ψ a t u) h = inner ℝ u (Taq δ r ψ (-a) t h) := by
  have bas : ∀ p p' : BIdx P,
      inner ℝ (Tq δ r ψ a t (funH P a (gBas p) (smoothPer_gBas p)))
        (funH P (-a) (gBas p') (smoothPer_gBas p')) =
      inner ℝ (funH P a (gBas p) (smoothPer_gBas p))
        (Taq δ r ψ (-a) t (funH P (-a) (gBas p') (smoothPer_gBas p'))) := by
    intro p p'
    have h1 := funH_incl (smoothPer_gBas p) (a + 2) a (by linarith)
    have h2 := funH_incl (smoothPer_gBas p') (-a + 2) (-a) (by linarith)
    have := Tq_dual_basis δ r ψ a ht (funH P (a + 2) (gBas p) (smoothPer_gBas p))
      (funH P (-a + 2) (gBas p') (smoothPer_gBas p'))
    simp only [ContinuousLinearMap.coe_restrictScalars', h1, h2] at this
    exact this
  -- step 1: `h` a test function, `u` arbitrary
  have step1 : ∀ p' : BIdx P, ∀ u : Hd P,
      inner ℝ (Tq δ r ψ a t u) (funH P (-a) (gBas p') (smoothPer_gBas p')) =
        inner ℝ u (Taq δ r ψ (-a) t (funH P (-a) (gBas p') (smoothPer_gBas p'))) := by
    intro p' u
    have := clm_ext_gBas a (P := P)
      (ℓ₁ := (innerSL ℝ (funH P (-a) (gBas p') (smoothPer_gBas p'))).comp (Tq δ r ψ a t))
      (ℓ₂ := (innerSL ℝ (Taq δ r ψ (-a) t (funH P (-a) (gBas p') (smoothPer_gBas p')))))
      (fun p => by
        simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply]
        have d := bas p p'
        linarith [real_inner_comm (Tq δ r ψ a t (funH P a (gBas p) (smoothPer_gBas p)))
          (funH P (-a) (gBas p') (smoothPer_gBas p')),
          real_inner_comm (funH P a (gBas p) (smoothPer_gBas p))
          (Taq δ r ψ (-a) t (funH P (-a) (gBas p') (smoothPer_gBas p')))])
    have h := congrArg (fun ℓ => ℓ u) this
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply] at h
    linarith [real_inner_comm (Tq δ r ψ a t u) (funH P (-a) (gBas p') (smoothPer_gBas p')),
      real_inner_comm u (Taq δ r ψ (-a) t (funH P (-a) (gBas p') (smoothPer_gBas p')))]
  have := clm_ext_gBas (-a) (P := P)
    (ℓ₁ := innerSL ℝ (Tq δ r ψ a t u))
    (ℓ₂ := (innerSL ℝ u).comp (Taq δ r ψ (-a) t))
    (fun p' => by
      simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply]
      exact step1 p' u)
  have h := congrArg (fun ℓ => ℓ h) this
  simpa using h

/-- The `dual` field of `LinearInputsFor` (statement shape, `(inner ℂ ·).re`). -/
theorem Tq_dual_field (δ r ψ s : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) (u h : Hd P) :
    (inner ℂ h (Tq δ r ψ (-s) τ u)).re = (inner ℂ (Taq δ r ψ s τ h) u).re := by
  have := Tq_dual δ r ψ (-s) hτ u h
  rw [neg_neg, inner_Hd_real_eq, inner_Hd_real_eq] at this
  have e1 := inner_re_symm (𝕜 := ℂ) h (Tq δ r ψ (-s) τ u)
  have e2 := inner_re_symm (𝕜 := ℂ) (Taq δ r ψ s τ h) u
  simp only [RCLike.re_to_complex] at e1 e2
  rw [e1, e2]; exact this

end T1
end Kuramoto
