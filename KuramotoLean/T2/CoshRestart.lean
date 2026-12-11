module

public import KuramotoLean.T2.CoshIncr

/-!
# T2-4b, part 3: restarting at time `s` turns the increment form into the form from `0`
-/

@[expose] public section

noncomputable section

namespace Kuramoto.T2

open MeasureTheory ProbabilityTheory Filter Topology Set Ito
open scoped NNReal ENNReal

section Shift

variable {P : Params} {δ : ℝ} {w : ℕ → Idx P.d} {N : ℕ}

/-- Time shift of a test function. -/
def shiftF (s : ℝ≥0) (F : ℝ → Idx P.d → ℝ → ℝ) : ℝ → Idx P.d → ℝ → ℝ :=
  fun r k θ => F ((s : ℝ) + r) k θ

lemma dθ_shift (g : ℝ → ℝ → ℝ) (a r θ : ℝ) : dθ (fun r θ => g (a + r) θ) r θ = dθ g (a + r) θ := rfl

lemma dθθ_shift (g : ℝ → ℝ → ℝ) (a r θ : ℝ) :
    dθθ (fun r θ => g (a + r) θ) r θ = dθθ g (a + r) θ := rfl

lemma dt_shift (g : ℝ → ℝ → ℝ) (a r θ : ℝ) : dt (fun r θ => g (a + r) θ) r θ = dt g (a + r) θ := by
  unfold dt
  exact deriv_comp_const_add (f := fun u => g u θ) a r

lemma isTest_shift {g : ℝ → ℝ → ℝ} (hg : IsTest g) (a : ℝ) : IsTest (fun r θ => g (a + r) θ) := by
  refine ⟨?_, fun t θ => hg.2.1 _ θ, ?_⟩
  · have : Function.uncurry (fun r θ => g (a + r) θ) =
        Function.uncurry g ∘ fun p : ℝ × ℝ => (a + p.1, p.2) := rfl
    rw [this]
    exact hg.1.comp ((contDiff_const.add contDiff_fst).prodMk contDiff_snd)
  · obtain ⟨C, hC⟩ := hg.2.2
    exact ⟨C, fun t θ => hC (a + t) θ⟩

lemma isTestVec_shift {F : ℝ → Idx P.d → ℝ → ℝ} (hF : IsTestVec F) (s : ℝ≥0) :
    IsTestVec (shiftF s F) := fun k => isTest_shift (hF k) s

lemma genInt_shift {g : ℝ → ℝ → ℝ} (x : ℝ≥0 → Fin N → ℝ) (s : ℝ≥0) (j : Fin N) {r : ℝ}
    (hr : 0 ≤ r) :
    genInt P δ w N (fun r θ => g ((s : ℝ) + r) θ) (fun u => x (s + u)) j r =
      genInt P δ w N g x j ((s : ℝ) + r) := by
  unfold genInt
  have e : (s + r.toNNReal : ℝ≥0) = ((s : ℝ) + r).toNNReal := by
    rw [Real.toNNReal_add s.coe_nonneg hr, Real.toNNReal_coe]
  simp only [dt_shift, dθ_shift, dθθ_shift, e]

lemma partMart_shift {g : ℝ → ℝ → ℝ} (hg : ContDiff ℝ 2 (Function.uncurry g))
    {x : ℝ≥0 → Fin N → ℝ} (hx : Continuous x) (s u : ℝ≥0) (j : Fin N) :
    partMart P δ w N (fun r θ => g ((s : ℝ) + r) θ) (fun v => x (s + v)) j u =
      partMart P δ w N g x j (s + u) - partMart P δ w N g x j s := by
  have hc := continuous_genInt (P := P) (δ := δ) (w := w) hg hx j
  have h1 : ∫ r in (0 : ℝ)..u, genInt P δ w N (fun r θ => g ((s : ℝ) + r) θ) (fun v => x (s + v)) j r
      = ∫ r in (0 : ℝ)..u, genInt P δ w N g x j ((s : ℝ) + r) := by
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le u.coe_nonneg] at hr
    exact genInt_shift x s j hr.1
  have h2 : ∫ r in (0 : ℝ)..u, genInt P δ w N g x j ((s : ℝ) + r) =
      ∫ r in (s : ℝ)..((s : ℝ) + u), genInt P δ w N g x j r := by
    simpa using intervalIntegral.integral_comp_add_left (f := genInt P δ w N g x j) (a := 0)
      (b := (u : ℝ)) (s : ℝ)
  have h3 := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) 0 s) (hc.intervalIntegrable (μ := volume) (s : ℝ) ((s : ℝ) + u))
  unfold partMart
  rw [h1, h2]
  simp only [NNReal.coe_add, add_zero]
  linarith



lemma brInt_shift {g : ℝ → ℝ → ℝ} (hg : ContDiff ℝ 2 (Function.uncurry g))
    {x : ℝ≥0 → Fin N → ℝ} (hx : Continuous x) (s u : ℝ≥0) (j : Fin N) :
    ∫ r in (0 : ℝ)..u, (dθ (fun r θ => g ((s : ℝ) + r) θ) r (x (s + r.toNNReal) j)) ^ 2 =
      (∫ r in (0 : ℝ)..((s + u : ℝ≥0) : ℝ), (dθ g r (x r.toNNReal j)) ^ 2) -
        ∫ r in (0 : ℝ)..s, (dθ g r (x r.toNNReal j)) ^ 2 := by
  set f : ℝ → ℝ := fun r => (dθ g r (x r.toNNReal j)) ^ 2 with hf
  have hc : Continuous f :=
    (((continuous_dθ hg).comp (continuous_id.prodMk
      ((continuous_apply j).comp (hx.comp continuous_real_toNNReal))))).pow 2
  have h1 : ∫ r in (0 : ℝ)..u, (dθ (fun r θ => g ((s : ℝ) + r) θ) r (x (s + r.toNNReal) j)) ^ 2 =
      ∫ r in (0 : ℝ)..u, f ((s : ℝ) + r) := by
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le u.coe_nonneg] at hr
    have e : (s + r.toNNReal : ℝ≥0) = ((s : ℝ) + r).toNNReal := by
      rw [Real.toNNReal_add s.coe_nonneg hr.1, Real.toNNReal_coe]
    simp only [hf, dθ_shift, e]
  have h2 : ∫ r in (0 : ℝ)..u, f ((s : ℝ) + r) = ∫ r in (s : ℝ)..((s : ℝ) + u), f r := by
    simpa using intervalIntegral.integral_comp_add_left (f := f) (a := 0) (b := (u : ℝ)) (s : ℝ)
  have h3 := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) 0 s) (hc.intervalIntegrable (μ := volume) (s : ℝ) ((s : ℝ) + u))
  rw [h1, h2]
  simp only [NNReal.coe_add]
  linarith

section Procs

variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  (S S' : ParticleSystem P δ w N μ) {s : ℝ≥0}
  (hφ : ∀ (r : ℝ≥0) ω, S'.φ r ω = S.φ (s + r) ω)
include hφ

lemma Mproc_shift {F : ℝ → Idx P.d → ℝ → ℝ} (hF : IsTestVec F) (u : ℝ≥0) (ω : Ω) :
    Mproc S' (shiftF s F) u ω = Mproc S F (s + u) ω - Mproc S F s ω := by
  have e : (fun r => S'.φ r ω) = fun r => S.φ (s + r) ω := funext fun r => hφ r ω
  unfold Mproc
  rw [e, martPath_eq_sum, martPath_eq_sum, martPath_eq_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_sub, ← partMart_shift (hF (w j)).1 (S.continuous_φ ω) s u j]
  rfl

lemma Aproc_shift {F : ℝ → Idx P.d → ℝ → ℝ} (hF : IsTestVec F) (u : ℝ≥0) (ω : Ω) :
    Aproc S' (shiftF s F) u ω = Aproc S F (s + u) ω - Aproc S F s ω := by
  have e : (fun r => S'.φ r ω) = fun r => S.φ (s + r) ω := funext fun r => hφ r ω
  unfold Aproc
  rw [e, brPath_eq_sum, brPath_eq_sum, brPath_eq_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_sub, ← brInt_shift (hF (w j)).1 (S.continuous_φ ω) s u j]
  rfl

end Procs


section Final

variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

lemma sum_equiv_fin {ι : Type} (J : Finset ι) (f : ι → ℝ) :
    ∑ l ∈ J, f l = ∑ i : Fin J.card, f (J.equivFin.symm i).1 := by
  rw [← Finset.sum_coe_sort J f]
  exact (Equiv.sum_comp J.equivFin.symm (fun l : J => f l.1)).symm

/-- **Pinelis' cosh supermartingale in increment form** holds for every particle system. -/
theorem cosh_incr_all (S : ParticleSystem P δ w N μ) {ι : Type} (J : Finset ι)
    (F : ι → ℝ → Idx P.d → ℝ → ℝ) (hF : ∀ l, IsTestVec (F l)) ⦃s t : ℝ≥0⦄ (hst : s ≤ t)
    (lam : ℝ) :
    ∫⁻ ω, ENNReal.ofReal (Real.cosh (lam * Real.sqrt (∑ l ∈ J, (Mproc S (F l) t ω -
        Mproc S (F l) s ω) ^ 2)) *
      Real.exp (-(lam ^ 2 / 2) * ∑ l ∈ J, (Aproc S (F l) t ω - Aproc S (F l) s ω))) ∂μ ≤ 1 := by
  set S' := restart S (s : ℝ) (fun _ => 0) s.coe_nonneg measurable_const with hS'
  have hφ : ∀ (r : ℝ≥0) ω, S'.φ r ω = S.φ (s + r) ω := fun r ω => by
    show xsh S (s : ℝ) 0 ω r = _
    simp [xsh, toNNReal_add_coe' s.coe_nonneg]
    rfl
  set F' : Fin J.card → ℝ → Idx P.d → ℝ → ℝ := fun i => shiftF s (F (J.equivFin.symm i).1) with hF'
  have hF'' : ∀ i, IsTestVec (F' i) := fun i => isTestVec_shift (hF _) s
  have key := cosh_zero (FiltData.aug S') F' hF'' lam (t - s)
  have hts : s + (t - s) = t := add_tsub_cancel_of_le hst
  refine le_of_eq_of_le ?_ key
  refine lintegral_congr fun ω => ?_
  have hM : ∑ l ∈ J, (Mproc S (F l) t ω - Mproc S (F l) s ω) ^ 2 =
      ∑ i, Mproc S' (F' i) (t - s) ω ^ 2 := by
    rw [sum_equiv_fin J]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hF', Mproc_shift S S' hφ (hF _), hts]
  have hA : ∑ l ∈ J, (Aproc S (F l) t ω - Aproc S (F l) s ω) =
      ∑ i, Aproc S' (F' i) (t - s) ω := by
    rw [sum_equiv_fin J]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hF', Aproc_shift S S' hφ (hF _), hts]
  rw [hM, hA]

end Final

end Shift

section Instances

variable {P : Params} {δ : ℝ} {w : ℕ → Idx P.d} {N : ℕ} {Ω : Type*} [m : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

open Moments in
/-- **`ItoVec`** holds for every particle system and every Itô interface (the field only involves
the pathwise objects `Mproc` and `Aproc` of `S`). This covers `Ito.aug`, `Ito.ofFiltration`
and the restarted systems. -/
theorem itoVec_of_system {S : ParticleSystem P δ w N μ} (I : Ito.ItoInterface S) :
    ItoVec I :=
  ⟨fun J F hF _ _ hst lam _ => cosh_incr_all S J F hF hst lam⟩

/-- The filtration data of the restarted system for the shifted filtration
`ℱ^{(a)}_t = ℱ_{a+t}`. -/
def FiltData.restart (S : ParticleSystem P δ w N μ) (a : ℝ) (ψ : Ω → ℝ) (ha : 0 ≤ a)
    (hψ : Measurable[Ito.Aug.filtration S a.toNNReal] ψ) :
    FiltData (_root_.Kuramoto.restart S a ψ ha hψ) where
  ℱ := Ito.Aug.restartFiltration S a
  adapted_B := Ito.Aug.restart_adapted_B S
  adapted_φ := Ito.Aug.restart_adapted_φ S
  indep_vec s t hst := by
    have h := Ito.Aug.indep_shift_filtration S (a.toNNReal + s)
    have hs : Ito.Aug.restartFiltration S a s = Ito.Aug.filtration S (a.toNNReal + s) := by
      rw [Ito.Aug.restartFiltration_apply, toNNReal_add_coe' ha]
    rw [hs]
    refine indep_of_indep_of_le_left h ?_
    refine measurable_iff_comap_le.1 ?_
    refine (@measurable_pi_iff Ω (Fin N) (fun _ => ℝ)
      (⨆ j : Fin N, MeasurableSpace.comap (Ito.Aug.shiftPath S (a.toNNReal + s) j) inferInstance :
        MeasurableSpace Ω) _ _).2 fun j => ?_
    have e : (fun ω => (_root_.Kuramoto.restart S a ψ ha hψ).B j t ω -
        (_root_.Kuramoto.restart S a ψ ha hψ).B j s ω) =
        fun ω => Ito.Aug.shiftPath S (a.toNNReal + s) j ω (t - s) := by
      funext ω
      have : a.toNNReal + s + (t - s) = a.toNNReal + t := by
        rw [add_assoc, add_tsub_cancel_of_le hst]
      simp only [Ito.Aug.shiftPath, this]
      show S.B j (a.toNNReal + t) ω - S.B j a.toNNReal ω -
        (S.B j (a.toNNReal + s) ω - S.B j a.toNNReal ω) = _
      ring
    rw [e]
    exact (measurable_pi_apply (t - s)).comp
      ((comap_measurable (Ito.Aug.shiftPath S (a.toNNReal + s) j)).mono
        (le_iSup (fun j : Fin N => MeasurableSpace.comap
          (Ito.Aug.shiftPath S (a.toNNReal + s) j) inferInstance) j) le_rfl)

end Instances

end Kuramoto.T2
