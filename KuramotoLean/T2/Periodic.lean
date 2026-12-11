module

public import KuramotoLean.T2.GMT
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# T2-3 helpers: periodic `C^{1,2}` functions are uniformly controlled on `ℝⁿ × (compact)`.
-/

@[expose] public section

noncomputable section

namespace Kuramoto.T2

open MeasureTheory Filter Topology Set
open scoped NNReal

section Periodic

variable {n k : ℕ}

/-- Translation of the state space `ℝⁿ × ℝᵏ` by `2π c` in the first factor. -/
def shiftX (c : Fin n → ℤ) : (Fin n → ℝ) × (Fin k → ℝ) :=
  (fun i => 2 * Real.pi * (c i), 0)

lemma reduce_coord (x : Fin n → ℝ) :
    ∃ c : Fin n → ℤ, ∀ i, 0 ≤ x i - 2 * Real.pi * c i ∧ x i - 2 * Real.pi * c i < 2 * Real.pi := by
  have h2 : 0 < 2 * Real.pi := by positivity
  refine ⟨fun i => ⌊x i / (2 * Real.pi)⌋, fun i => ?_⟩
  have a1 := Int.floor_le (x i / (2 * Real.pi))
  have a2 := Int.lt_floor_add_one (x i / (2 * Real.pi))
  constructor
  · have := (le_div_iff₀ h2).1 a1; linarith
  · have := (div_lt_iff₀ h2).1 a2; linarith

lemma neg_shift_apply (c : Fin n → ℤ) (p : ℝ × ((Fin n → ℝ) × (Fin k → ℝ))) :
    (p.1, p.2 + shiftX (-c)) = (p.1, (fun i => p.2.1 i - 2 * Real.pi * c i, p.2.2)) := by
  ext <;> simp [shiftX, sub_eq_add_neg]

/-- A continuous function on `ℝ × (ℝⁿ × ℝᵏ)`, periodic in the first spatial factor, is bounded
and uniformly continuous on `[0,T] × ℝⁿ × K'` with `K'` compact. -/
lemma periodic_unif {G : Type*} [NormedAddCommGroup G]
    (f : ℝ × ((Fin n → ℝ) × (Fin k → ℝ)) → G) (hc : Continuous f)
    (hper : ∀ p c, f (p.1, p.2 + shiftX c) = f p) (T : ℝ) {K' : Set (Fin k → ℝ)}
    (hK' : IsCompact K') :
    UniformContinuousOn f (Icc 0 T ×ˢ ((univ : Set (Fin n → ℝ)) ×ˢ K')) ∧
      ∃ C, ∀ p ∈ Icc 0 T ×ˢ ((univ : Set (Fin n → ℝ)) ×ˢ K'), ‖f p‖ ≤ C := by
  set Kb : Set (ℝ × ((Fin n → ℝ) × (Fin k → ℝ))) :=
    Icc 0 T ×ˢ ((Icc (fun _ => -(2 * Real.pi)) (fun _ => 4 * Real.pi)) ×ˢ K') with hKb
  have hKbc : IsCompact Kb := isCompact_Icc.prod (isCompact_Icc.prod hK')
  have hpi : 0 < Real.pi := Real.pi_pos
  have hfp : ∀ (p : ℝ × ((Fin n → ℝ) × (Fin k → ℝ))) (c : Fin n → ℤ),
      f p = f (p.1, (fun i => p.2.1 i - 2 * Real.pi * c i, p.2.2)) := by
    intro p c
    rw [← neg_shift_apply, hper p (-c)]
  constructor
  · rw [Metric.uniformContinuousOn_iff]
    intro ε hε
    obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuousOn_iff.1
      (hKbc.uniformContinuousOn_of_continuous hc.continuousOn) ε hε
    refine ⟨min δ Real.pi, lt_min hδ hpi, ?_⟩
    rintro p ⟨hp1, -, hp3⟩ q ⟨hq1, -, hq3⟩ hpq
    obtain ⟨c, hc⟩ := reduce_coord p.2.1
    have hd1 : dist p q < δ := lt_of_lt_of_le hpq (min_le_left _ _)
    have hd2 : dist p q < Real.pi := lt_of_lt_of_le hpq (min_le_right _ _)
    have hcoord : ∀ i, |q.2.1 i - p.2.1 i| < Real.pi := by
      intro i
      have h1 : ‖q.2.1 i - p.2.1 i‖ ≤ ‖q - p‖ := by
        calc ‖q.2.1 i - p.2.1 i‖ = ‖(q.2.1 - p.2.1) i‖ := rfl
          _ ≤ ‖q.2.1 - p.2.1‖ := norm_le_pi_norm _ i
          _ = ‖(q - p).2.1‖ := rfl
          _ ≤ ‖(q - p).2‖ := norm_fst_le _
          _ ≤ ‖q - p‖ := norm_snd_le _
      rw [← Real.norm_eq_abs]
      refine lt_of_le_of_lt h1 ?_
      rw [← dist_eq_norm, dist_comm]; exact hd2
    set p' : ℝ × ((Fin n → ℝ) × (Fin k → ℝ)) := (p.1, (fun i => p.2.1 i - 2 * Real.pi * c i, p.2.2))
      with hp'
    set q' : ℝ × ((Fin n → ℝ) × (Fin k → ℝ)) := (q.1, (fun i => q.2.1 i - 2 * Real.pi * c i, q.2.2))
      with hq'
    have hp'K : p' ∈ Kb := by
      refine ⟨hp1, ⟨?_, ?_⟩, hp3⟩
      · intro i; have := (hc i).1; show -(2 * Real.pi) ≤ _; linarith
      · intro i; have := (hc i).2; show _ ≤ 4 * Real.pi; linarith
    have hq'K : q' ∈ Kb := by
      refine ⟨hq1, ⟨?_, ?_⟩, hq3⟩
      · intro i
        have a := hcoord i; have b := (hc i).1
        have := (abs_lt.1 a).1
        show -(2 * Real.pi) ≤ _; simp only [hq']; linarith
      · intro i
        have a := hcoord i; have b := (hc i).2
        have := (abs_lt.1 a).2
        show _ ≤ 4 * Real.pi; simp only [hq']; linarith
    have hdist : dist p' q' = dist p q := by
      rw [dist_eq_norm, dist_eq_norm]
      congr 1
      ext <;> simp [hp', hq']
    rw [hfp p c, hfp q c]
    exact hδ' p' hp'K q' hq'K (by rw [hdist]; exact hd1)
  · obtain ⟨C, hC⟩ := hKbc.exists_bound_of_continuousOn hc.continuousOn
    refine ⟨C, ?_⟩
    rintro p ⟨hp1, -, hp3⟩
    obtain ⟨c, hc⟩ := reduce_coord p.2.1
    rw [hfp p c]
    refine hC _ ⟨hp1, ⟨?_, ?_⟩, hp3⟩
    · intro i; have := (hc i).1; show -(2 * Real.pi) ≤ _; linarith
    · intro i; have := (hc i).2; show _ ≤ 4 * Real.pi; linarith

end Periodic

section OfContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma fderiv_slice {f : ℝ × E → ℝ} (hf : Differentiable ℝ f) (t : ℝ) (y : E) :
    fderiv ℝ (fun y => f (t, y)) y = (fderiv ℝ f (t, y)).comp (ContinuousLinearMap.inr ℝ ℝ E) := by
  have h := (hf (t, y)).hasFDerivAt.comp y ((hasFDerivAt_const t y).prodMk (hasFDerivAt_id y))
  exact h.fderiv

lemma fderiv_slice' {D : ℝ × E → E →L[ℝ] ℝ} (hf : Differentiable ℝ D) (t : ℝ) (y : E) :
    fderiv ℝ (fun y => D (t, y)) y = (fderiv ℝ D (t, y)).comp (ContinuousLinearMap.inr ℝ ℝ E) := by
  have h := (hf (t, y)).hasFDerivAt.comp y ((hasFDerivAt_const t y).prodMk (hasFDerivAt_id y))
  exact h.fderiv

/-- A jointly `C²` function is `Smooth2`. -/
theorem Smooth2.of_contDiff {F : ℝ → E → ℝ} (hF : ContDiff ℝ 2 (Function.uncurry F)) :
    Smooth2 F := by
  have hd : Differentiable ℝ (Function.uncurry F) := hF.differentiable (by norm_num)
  have hC1 : Continuous (fderiv ℝ (Function.uncurry F)) := hF.continuous_fderiv (by norm_num)
  have e1 : ∀ t, F t = fun y => Function.uncurry F (t, y) := fun t => rfl
  set D : ℝ × E → E →L[ℝ] ℝ := fun p =>
    (fderiv ℝ (Function.uncurry F) p).comp (ContinuousLinearMap.inr ℝ ℝ E) with hD
  have hD1 : ContDiff ℝ 1 D :=
    (hF.fderiv_right (m := 1) (by norm_num)).clm_comp contDiff_const
  have hfd : ∀ t y, fderiv ℝ (F t) y = D (t, y) := fun t y => by
    rw [e1 t]; exact fderiv_slice hd t y
  refine ⟨fun t => ?_, fun y => ?_, hF.continuous, ?_, ?_, ?_⟩
  · exact hF.comp (contDiff_const.prodMk contDiff_id)
  · exact hd.comp ((differentiable_id.prodMk (differentiable_const y)))
  · have : (fun p : ℝ × E => deriv (fun t => F t p.2) p.1) =
        fun p => fderiv ℝ (Function.uncurry F) p (1, 0) := by
      funext p
      have hg : HasDerivAt (fun t : ℝ => (t, p.2)) ((1 : ℝ), (0 : E)) p.1 :=
        (hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2)
      have h := (hd (p.1, p.2)).hasFDerivAt.comp_hasDerivAt p.1 hg
      exact h.deriv
    rw [this]; exact hC1.clm_apply continuous_const
  · have : (fun p : ℝ × E => fderiv ℝ (F p.1) p.2) = D := by
      funext p; exact hfd p.1 p.2
    rw [this]; exact hD1.continuous
  · have : (fun p : ℝ × E => fderiv ℝ (fderiv ℝ (F p.1)) p.2) =
        fun p => (fderiv ℝ D p).comp (ContinuousLinearMap.inr ℝ ℝ E) := by
      funext p
      have : fderiv ℝ (F p.1) = fun y => D (p.1, y) := funext fun y => hfd p.1 y
      rw [this]
      exact fderiv_slice' (hD1.differentiable (by norm_num)) p.1 p.2
    rw [this]
    exact (hD1.continuous_fderiv (by norm_num)).clm_comp continuous_const

end OfContDiff

section PeriodicSmooth

variable {n k : ℕ}

/-- `F` is `2π`-periodic in the first spatial factor. -/
def XPer (F : ℝ → (Fin n → ℝ) × (Fin k → ℝ) → ℝ) : Prop :=
  ∀ t y (c : Fin n → ℤ), F t (y + shiftX c) = F t y

lemma XPer.fderiv_eq {F : ℝ → (Fin n → ℝ) × (Fin k → ℝ) → ℝ} (h : XPer F) (t : ℝ)
    (y : (Fin n → ℝ) × (Fin k → ℝ)) (c : Fin n → ℤ) :
    fderiv ℝ (F t) (y + shiftX c) = fderiv ℝ (F t) y := by
  have e : (fun x => F t (x + shiftX c)) = F t := funext fun x => h t x c
  calc fderiv ℝ (F t) (y + shiftX c) = fderiv ℝ (fun x => F t (x + shiftX c)) y :=
        (fderiv_comp_add_right (shiftX c)).symm
    _ = _ := by rw [e]

lemma XPer.fderiv2_eq {F : ℝ → (Fin n → ℝ) × (Fin k → ℝ) → ℝ} (h : XPer F) (t : ℝ)
    (y : (Fin n → ℝ) × (Fin k → ℝ)) (c : Fin n → ℤ) :
    fderiv ℝ (fderiv ℝ (F t)) (y + shiftX c) = fderiv ℝ (fderiv ℝ (F t)) y := by
  have e : (fun x => fderiv ℝ (F t) (x + shiftX c)) = fderiv ℝ (F t) :=
    funext fun x => h.fderiv_eq t x c
  calc fderiv ℝ (fderiv ℝ (F t)) (y + shiftX c)
      = fderiv ℝ (fun x => fderiv ℝ (F t) (x + shiftX c)) y :=
        (fderiv_comp_add_right (shiftX c)).symm
    _ = _ := by rw [e]

/-- A `C^{1,2}` function periodic in `x` is uniformly controlled on `univ × K'`. -/
theorem unif_of_periodic {F : ℝ → (Fin n → ℝ) × (Fin k → ℝ) → ℝ} (hF : Smooth2 F) (hP : XPer F)
    {K' : Set (Fin k → ℝ)} (hK' : IsCompact K') :
    Smooth2.Unif F ((univ : Set (Fin n → ℝ)) ×ˢ K') := by
  intro T
  obtain ⟨u1, M0, h0⟩ := periodic_unif (n := n) (k := k) (Function.uncurry F) hF.cF
    (fun p c => hP p.1 p.2 c) T hK'
  obtain ⟨u2, M1, h1⟩ := periodic_unif (n := n) (k := k)
    (fun p => deriv (fun t => F t p.2) p.1) hF.cT
    (fun p c => by
      show deriv (fun t => F t (p.2 + shiftX c)) p.1 = deriv (fun t => F t p.2) p.1
      simp only [hP _ _ c]) T hK'
  obtain ⟨u3, M2, h2⟩ := periodic_unif (n := n) (k := k)
    (fun p => fderiv ℝ (F p.1) p.2) hF.c1
    (fun p c => hP.fderiv_eq p.1 p.2 c) T hK'
  obtain ⟨u4, M3, h3⟩ := periodic_unif (n := n) (k := k)
    (fun p => fderiv ℝ (fderiv ℝ (F p.1)) p.2) hF.c2'
    (fun p c => hP.fderiv2_eq p.1 p.2 c) T hK'
  refine ⟨⟨|M0| + |M1| + |M2| + |M3|, by positivity, fun t ht y hy => ?_⟩, u2, u4⟩
  have a0 := h0 (t, y) ⟨ht, hy⟩
  have a1 := h1 (t, y) ⟨ht, hy⟩
  have a2 := h2 (t, y) ⟨ht, hy⟩
  have a3 := h3 (t, y) ⟨ht, hy⟩
  simp only [Real.norm_eq_abs, Function.uncurry_apply_pair] at a0 a1
  have := abs_nonneg M0; have := abs_nonneg M1; have := abs_nonneg M2; have := abs_nonneg M3
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith [le_abs_self M0]
  · linarith [le_abs_self M1]
  · linarith [le_abs_self M2]
  · linarith [le_abs_self M3]

end PeriodicSmooth

end Kuramoto.T2
