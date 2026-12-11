module

public import KuramotoLean.T2.Filtration
public import KuramotoLean.T2.Picard
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-!
# `adapted_φ` for the augmented filtration (packet T2-1, part 2b)

`φ_t` is the a.s. limit of the Picard iterates `X_k(t)`, each of which is a measurable functional
of `(φ 0, B|[0,t])` (Karatzas–Shreve Def. 5.2.1 / Prop. 2.7.7: the augmentation by null sets makes
a.s. limits adapted).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace Kuramoto
namespace Ito
namespace Aug

/-- An `m`-measurable limit of `𝒢`-measurable real functions, convergent outside a `𝒢`-measurable
set `N0`, is `𝒢`-measurable if `𝒢` contains the `m`-measurable subsets of `N0`. -/
lemma measurable_of_tendsto_off {Ω : Type*} {m : MeasurableSpace Ω}
    (𝒢 : MeasurableSpace Ω) (N0 : Set Ω) (hN0g : MeasurableSet[𝒢] N0)
    (hnull : ∀ s, MeasurableSet[m] s → s ⊆ N0 → MeasurableSet[𝒢] s)
    {fk : ℕ → Ω → ℝ} {f : Ω → ℝ} (hk : ∀ k, Measurable[𝒢] (fk k)) (hf : Measurable[m] f)
    (hlim : ∀ ω, ω ∉ N0 → Tendsto (fun k => fk k ω) atTop (𝓝 (f ω))) (hN0m : MeasurableSet[m] N0) :
    Measurable[𝒢] f := by
  have hg : Measurable[𝒢] (N0ᶜ.indicator f) := by
    refine @measurable_of_tendsto_metrizable Ω ℝ 𝒢 _ _ _ _ (fun k => N0ᶜ.indicator (fk k))
      (N0ᶜ.indicator f) (fun k => (hk k).indicator hN0g.compl) ?_
    refine tendsto_pi_nhds.2 fun ω => ?_
    by_cases h : ω ∈ N0
    · simp [indicator, h]
    · simpa [indicator, h] using hlim ω h
  intro U hU
  have hfU : f ⁻¹' U = (N0ᶜ.indicator f ⁻¹' U ∩ N0ᶜ) ∪ (f ⁻¹' U ∩ N0) := by
    ext ω
    by_cases h : ω ∈ N0 <;> simp [h, indicator]
  rw [hfU]
  refine (hg hU |>.inter hN0g.compl).union ?_
  exact hnull _ ((hf hU).inter hN0m) inter_subset_right

section Meas

variable {P : Params} {δ : ℝ} {w : ℕ → Idx P.d} {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- The Picard iterates are measurable functions of `(x0, b)`. -/
lemma measurable_picardD (x0 : Ω → Fin N → ℝ) (b : Fin N → ℝ → Ω → ℝ) (hx0 : Measurable x0)
    (hb : ∀ j s, Measurable (b j s)) (hbc : ∀ j ω, Continuous fun s => b j s ω) :
    ∀ (k : ℕ) (s : ℝ), Measurable fun ω => picardD P δ w N (x0 ω) (fun j s => b j s ω) k s
  | 0, s => by simpa [picardD] using hx0
  | k + 1, s => by
    have ih := measurable_picardD x0 b hx0 hb hbc k
    have hcont : ∀ ω, Continuous fun u => picardD P δ w N (x0 ω) (fun j s => b j s ω) k u :=
      fun ω => continuous_picardD (fun j => hbc j ω) k
    have hjoint : Measurable (Function.uncurry fun (u : ℝ) (ω : Ω) =>
        picardD P δ w N (x0 ω) (fun j s => b j s ω) k u) :=
      measurable_uncurry_of_continuous_of_measurable hcont ih
    refine measurable_pi_iff.2 fun j => ?_
    have hF : Measurable (Function.uncurry fun (ω : Ω) (u : ℝ) =>
        drift P δ w N (picardD P δ w N (x0 ω) (fun j s => b j s ω) k u) j) :=
      ((continuous_apply j).comp (drift_lipschitz P δ w N).continuous).measurable.comp
        (hjoint.comp measurable_swap)
    have hI : Measurable fun ω => ∫ u in (0 : ℝ)..s,
        drift P δ w N (picardD P δ w N (x0 ω) (fun j s => b j s ω) k u) j := by
      simp only [intervalIntegral]
      exact (hF.stronglyMeasurable.integral_prod_right (ν := volume.restrict (Ioc 0 s))).measurable.sub
        (hF.stronglyMeasurable.integral_prod_right (ν := volume.restrict (Ioc s 0))).measurable
    exact (((measurable_pi_apply j).comp hx0).add hI).add (hb j s)

lemma measurable_picardD_apply (x0 : Ω → Fin N → ℝ) (b : Fin N → ℝ → Ω → ℝ)
    (hx0 : Measurable x0) (hb : ∀ j s, Measurable (b j s))
    (hbc : ∀ j ω, Continuous fun s => b j s ω) (k : ℕ) (s : ℝ) (j : Fin N) :
    Measurable fun ω => picardD P δ w N (x0 ω) (fun j s => b j s ω) k s j :=
  measurable_pi_iff.1 (measurable_picardD (P := P) (δ := δ) (w := w) x0 b hx0 hb hbc k s) j

end Meas

section Main

variable {P : Params} {δ : ℝ} {w : ℕ → Idx P.d} {N : ℕ} {Ω : Type*} [m : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] (S : ParticleSystem P δ w N μ)

/-- **`adapted_φ`.** -/
theorem adapted_φ (j : Fin N) (t : ℝ≥0) :
    StronglyMeasurable[(filtration S) t] (fun ω => S.φ t ω j) := by
  classical
  let good : Ω → Prop := fun ω => (∀ i, Continuous fun u => S.B i u ω) ∧
    IsPathSolution P δ w N (fun i u => S.B i u ω) (S.φ 0 ω) (fun u => S.φ u ω)
  have hgood : ∀ᵐ ω ∂μ, good ω := by
    filter_upwards [S.solves, ae_all_iff.2 fun i => (S.brownian i).cont] with ω h1 h2 using
      ⟨h2, h1⟩
  set N0 : Set Ω := toMeasurable μ {ω | ¬ good ω} with hN0
  have hN0m : MeasurableSet[m] N0 := measurableSet_toMeasurable _ _
  have hN00 : μ N0 = 0 := by rw [hN0, measure_toMeasurable]; exact ae_iff.1 hgood
  have hN0g : MeasurableSet[((filtration S) t)] N0 := measurableSet_filtration_of_null S hN0m hN00
  have hnull : ∀ s, MeasurableSet[m] s → s ⊆ N0 → MeasurableSet[((filtration S) t)] s := fun s hs hsub =>
    measurableSet_filtration_of_null S hs (measure_mono_null hsub hN00)
  have hgoodN : ∀ ω, ω ∉ N0 → good ω := fun ω hω => by
    by_contra h; exact hω (subset_toMeasurable _ _ h)
  set T : ℝ := (t : ℝ) with hT
  have hT0 : 0 ≤ T := t.2
  let b : Fin N → ℝ → Ω → ℝ := fun i s => N0ᶜ.indicator (fun ω => S.B i (min s T).toNNReal ω)
  let x0 : Ω → Fin N → ℝ := S.φ 0
  have hx0 : Measurable[((filtration S) t)] x0 := by
    have : MeasurableSpace.comap (S.φ 0) inferInstance ≤ ((filtration S) t) :=
      le_sup_of_le_left (le_sup_of_le_left le_rfl)
    exact Measurable.mono (comap_measurable (S.φ 0)) this le_rfl
  have hBm : ∀ i (u : ℝ≥0), u ≤ t → Measurable[((filtration S) t)] (S.B i u) := fun i u hu =>
    Measurable.mono (adapted_B S i u).measurable ((filtration S).mono hu) le_rfl
  have hb : ∀ i s, Measurable[((filtration S) t)] (b i s) := fun i s =>
    (hBm i _ (by
      rw [Real.toNNReal_le_iff_le_coe]; exact min_le_right _ _)).indicator hN0g.compl
  have hbc : ∀ i ω, Continuous fun s => b i s ω := fun i ω => by
    by_cases h : ω ∈ N0
    · simp [b, h]; exact continuous_const
    · have hω : ω ∈ N0ᶜ := h
      simp only [b, indicator, hω, if_true]
      exact ((hgoodN ω h).1 i).comp (continuous_real_toNNReal.comp (continuous_id.min continuous_const))
  have hlim : ∀ ω, ω ∉ N0 → Tendsto (fun k => picardD P δ w N (x0 ω) (fun i s => b i s ω) k T j)
      atTop (𝓝 (S.φ t ω j)) := by
    intro ω hω
    obtain ⟨hBc, hφc, hsol⟩ := (show (∀ i, Continuous fun u => S.B i u ω) ∧
      Continuous (fun u => S.φ u ω) ∧ _ from ⟨(hgoodN ω hω).1, (hgoodN ω hω).2.1, (hgoodN ω hω).2.2⟩)
    let y : ℝ → Fin N → ℝ := fun s => S.φ s.toNNReal ω
    have hyc : ContinuousOn y (Icc 0 T) :=
      (hφc.comp continuous_real_toNNReal).continuousOn
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (f := fun s => dist (x0 ω) (y s))
      ((continuous_const.dist (hφc.comp continuous_real_toNNReal)).continuousOn)
    have hbω : ∀ i, Continuous fun s => b i s ω := fun i => hbc i ω
    have hy : ∀ s ∈ Icc (0 : ℝ) T, ∀ i,
        y s i = x0 ω i + (∫ u in (0 : ℝ)..s, drift P δ w N (y u) i) + b i s ω := by
      intro s hs i
      have h1 := hsol s.toNNReal i
      rw [Real.coe_toNNReal s hs.1] at h1
      have h2 : b i s ω = S.B i s.toNNReal ω := by
        simp [b, hω, min_eq_left hs.2]
      rw [h2]
      exact h1
    have := tendsto_picardD (P := P) (δ := δ) (w := w) hT0 hbω hyc hy
      (fun s hs => (Real.le_norm_self _).trans (hC s hs)) (s := T) ⟨hT0, le_rfl⟩
    have hyT : y T = S.φ t ω := by simp [y, hT]
    rw [hyT] at this
    exact tendsto_pi_nhds.1 this j
  have hk : ∀ k, Measurable[((filtration S) t)] fun ω => picardD P δ w N (x0 ω) (fun i s => b i s ω) k T j :=
    fun k => @measurable_picardD_apply P δ w N Ω ((filtration S) t) x0 b hx0 hb hbc k T j
  have hf : Measurable[m] (fun ω => S.φ t ω j) :=
    (measurable_pi_apply j).comp (S.measurable_φ t)
  exact (measurable_of_tendsto_off ((filtration S) t) N0 hN0g hnull hk hf hlim hN0m).stronglyMeasurable

/-- The three filtration fields of `ItoInterface` (`ℱ`, `adapted_B`, `adapted_φ`, `indep_incr`),
constructed from the source definition `ParticleSystem` alone. -/
theorem exists_filtration :
    ∃ ℱ : Filtration ℝ≥0 m,
      (∀ (j : Fin N) (t : ℝ≥0), StronglyMeasurable[ℱ t] (S.B j t)) ∧
      (∀ (j : Fin N) (t : ℝ≥0), StronglyMeasurable[ℱ t] (fun ω => S.φ t ω j)) ∧
      (∀ (j : Fin N) (s t : ℝ≥0), s ≤ t →
        Indep (MeasurableSpace.comap (fun ω => S.B j t ω - S.B j s ω) inferInstance) (ℱ s) μ) :=
  ⟨filtration S, adapted_B S, adapted_φ S, indep_incr S⟩

end Main

end Aug
end Ito
end Kuramoto
