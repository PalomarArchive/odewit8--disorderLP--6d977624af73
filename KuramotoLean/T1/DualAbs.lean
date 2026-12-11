module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Abstract duality of two semigroups from duality of generators (T1-3)

`T`, `U` are strongly continuous semigroups on a real Hilbert space `E`. Call `(y, z)` a
*generator pair* of `T` if `t ↦ T t y` has right derivative `z` at `0`. If the generator pairs of
`T` and `U` are in duality (`⟨z, h⟩ = ⟨y, g⟩`) then `⟨T t y, h⟩ = ⟨y, U t h⟩` for generator pairs
`(y, z)`, `(h, g)`. This is the weak-derivative argument `r ↦ ⟨T(r) y, U(t - r) h⟩ = const`.
-/

@[expose] public section

noncomputable section

namespace Kuramoto
namespace DualAbs

open Set MeasureTheory intervalIntegral Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- A strongly continuous semigroup on `[0, ∞)`. -/
structure SG (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  T : ℝ → E →L[ℝ] E
  zero : T 0 = ContinuousLinearMap.id ℝ E
  add : ∀ t s, 0 ≤ t → 0 ≤ s → T (t + s) = (T t).comp (T s)
  cont : ∀ x, ContinuousOn (fun t => T t x) (Ici 0)

/-- `(y, z)` is a generator pair: right derivative of the orbit at `0`. -/
def Gen (S : SG E) (y z : E) : Prop := HasDerivWithinAt (fun t => S.T t y) z (Ici 0) 0

variable (S : SG E)

/-- Right derivative of the orbit at every `r ≥ 0`. -/
lemma gen_right {y z : E} (h : Gen S y z) {r : ℝ} (hr : 0 ≤ r) :
    HasDerivWithinAt (fun t => S.T t y) (S.T r z) (Ici r) r := by
  have h1 : HasDerivWithinAt (fun s => S.T r (S.T s y)) (S.T r z) (Ici 0) 0 :=
    (S.T r).hasFDerivAt.comp_hasDerivWithinAt _ h
  have h2 : HasDerivWithinAt (fun t : ℝ => t - r) 1 (Ici r) r :=
    ((hasDerivAt_id r).sub_const r).hasDerivWithinAt
  have h3 := HasDerivWithinAt.scomp_of_eq r h1 h2 (fun t ht => sub_nonneg.2 ht) (by simp)
  have h4 : HasDerivWithinAt (fun t => S.T r (S.T (t - r) y)) (S.T r z) (Ici r) r := by
    rw [one_smul] at h3
    exact h3
  have key : ∀ t, r ≤ t → S.T r (S.T (t - r) y) = S.T t y := by
    intro t ht
    have := S.add r (t - r) hr (by linarith)
    rw [show r + (t - r) = t by ring] at this
    rw [this]; rfl
  exact h4.congr (fun t ht => (key t ht).symm) (key r le_rfl).symm

/-- Generator pairs are transported by the semigroup. -/
lemma gen_T {y z : E} (h : Gen S y z) {r : ℝ} (hr : 0 ≤ r) : Gen S (S.T r y) (S.T r z) := by
  have h1 : HasDerivWithinAt (fun s => S.T r (S.T s y)) (S.T r z) (Ici 0) 0 :=
    (S.T r).hasFDerivAt.comp_hasDerivWithinAt _ h
  refine h1.congr (fun t ht => ?_) ?_
  · have ht' : 0 ≤ t := ht
    show S.T t (S.T r y) = S.T r (S.T t y)
    have a1 := S.add r t hr ht'
    have a2 := S.add t r ht' hr
    rw [add_comm] at a1
    rw [← ContinuousLinearMap.comp_apply, ← a2, ← ContinuousLinearMap.comp_apply, ← a1]
  · have a1 := S.add r 0 hr le_rfl
    have a2 := S.add 0 r le_rfl hr
    simp only [add_zero, zero_add] at a1 a2
    show S.T 0 (S.T r y) = S.T r (S.T 0 y)
    rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply, ← a1, ← a2]

/-- Integral form: `T s y = y + ∫₀ˢ T ρ z dρ`. -/
lemma gen_integral {y z : E} (h : Gen S y z) {s : ℝ} (hs : 0 ≤ s) :
    S.T s y = y + ∫ ρ in (0 : ℝ)..s, S.T ρ z := by
  set F : ℝ → E := fun u => S.T u y - ∫ ρ in (0 : ℝ)..u, S.T ρ z with hF
  have hint : ∀ u, 0 ≤ u → IntervalIntegrable (fun ρ => S.T ρ z) volume 0 u := fun u hu =>
    ((S.cont z).mono (fun x hx => (by simpa using hx.1 : 0 ≤ x))).intervalIntegrable_of_Icc hu
  have hder : ∀ x ∈ Ico (0 : ℝ) s, HasDerivWithinAt F 0 (Ici x) x := by
    intro x hx
    have hx0 : 0 ≤ x := hx.1
    have h1 := gen_right S h hx0
    have h2 : HasDerivWithinAt (fun u => ∫ ρ in (0 : ℝ)..u, S.T ρ z) (S.T x z) (Ici x) x := by
      refine intervalIntegral.integral_hasDerivWithinAt_right (t := Ioi x) (hint x hx0) ?_ ?_
      · exact (ContinuousOn.stronglyMeasurableAtFilter_nhdsWithin
          ((S.cont z).mono (fun ρ hρ => le_of_lt (lt_of_le_of_lt hx0 hρ))) measurableSet_Ioi x)
      · exact ((S.cont z) x hx0).mono (fun ρ hρ => le_of_lt (lt_of_le_of_lt hx0 hρ))
    have h3 := h1.sub h2
    rw [sub_self] at h3
    exact h3
  have hc : ContinuousOn F (Icc 0 s) := by
    refine ContinuousOn.sub ((S.cont y).mono (fun x hx => hx.1)) ?_
    have := intervalIntegral.continuousOn_primitive_interval' (hint s hs)
      (by simp [hs] : (0 : ℝ) ∈ uIcc 0 s)
    rwa [uIcc_of_le hs] at this
  have hconst := constant_of_has_deriv_right_zero hc hder
  rcases hs.eq_or_lt with h0 | h0
  · subst h0; simp [S.zero]
  · have h1 := hconst s ⟨hs, le_rfl⟩
    have h0 : F 0 = y := by simp [hF, S.zero]
    rw [h0] at h1
    exact eq_add_of_sub_eq h1


/-- Uniqueness of the generator. -/
lemma gen_unique {y z z' : E} (h : Gen S y z) (h' : Gen S y z') : z = z' :=
  (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ h h'

/-- The orbit of a generator pair is `C¹` on `(0, ∞)`. -/
lemma gen_hasDerivAt {y z : E} (h : Gen S y z) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun t => S.T t y) (S.T r z) r := by
  have hint : IntervalIntegrable (fun ρ => S.T ρ z) volume 0 r :=
    ((S.cont z).mono (fun x hx => (by simpa using hx.1 : 0 ≤ x))).intervalIntegrable_of_Icc hr.le
  have hcz : ContinuousOn (fun ρ => S.T ρ z) (Ioi 0) := (S.cont z).mono Ioi_subset_Ici_self
  have h1 : HasDerivAt (fun u => ∫ ρ in (0 : ℝ)..u, S.T ρ z) (S.T r z) r :=
    intervalIntegral.integral_hasDerivAt_right hint
      (hcz.stronglyMeasurableAtFilter isOpen_Ioi r hr)
      (hcz.continuousAt (Ioi_mem_nhds hr))
  have h2 := h1.const_add y
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [Ici_mem_nhds hr] with t ht
  exact gen_integral S h (mem_Ici.1 ht)

/-- **Duality of semigroups from duality of generators.** -/
theorem sg_dual (U : SG E) (GS GU : E → E → Prop)
    (hGS : ∀ y z, GS y z → Gen S y z) (hGU : ∀ y z, GU y z → Gen U y z)
    (sS : ∀ y z r, 0 ≤ r → GS y z → GS (S.T r y) (S.T r z))
    (sU : ∀ y z r, 0 ≤ r → GU y z → GU (U.T r y) (U.T r z))
    (hdual : ∀ y z h g, GS y z → GU h g → inner ℝ z h = inner ℝ y g)
    {y z h g : E} (hy' : GS y z) (hh' : GU h g)
    {t : ℝ} (ht : 0 ≤ t) : inner ℝ (S.T t y) h = inner ℝ y (U.T t h) := by
  have hy := hGS _ _ hy'
  have hh := hGU _ _ hh'
  set φ : ℝ → ℝ := fun r => inner ℝ (S.T r y) (U.T (t - r) h) with hφ
  have hc : ContinuousOn φ (Icc 0 t) := by
    refine ContinuousOn.inner ?_ ?_
    · exact (S.cont y).mono (fun x hx => hx.1)
    · have : ContinuousOn (fun s => U.T s h) (Ici 0) := U.cont h
      exact this.comp (by fun_prop) (fun x hx => sub_nonneg.2 hx.2)
  have hd : ∀ x ∈ Ico 0 t, HasDerivWithinAt φ 0 (Ici x) x := by
    intro x hx
    have h1 := gen_right S hy hx.1
    have h2 : HasDerivAt (fun r => U.T (t - r) h) (-(U.T (t - x) g)) x := by
      have h5 := (gen_hasDerivAt U hh (sub_pos.2 hx.2)).scomp x ((hasDerivAt_id x).const_sub t)
      rw [neg_smul, one_smul] at h5
      exact h5
    have h3 := h1.inner ℝ h2.hasDerivWithinAt
    have h4 := hdual _ _ _ _ (sS _ _ _ hx.1 hy') (sU _ _ _ (sub_nonneg.2 hx.2.le) hh')
    convert h3 using 1
    rw [inner_neg_right]; linarith
  have := constant_of_has_deriv_right_zero hc hd t ⟨ht, le_rfl⟩
  simp only [hφ, sub_self, sub_zero, U.zero, S.zero, ContinuousLinearMap.id_apply] at this
  exact this

end DualAbs
end Kuramoto
