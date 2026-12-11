module

public import KuramotoLean.MainTheorem
public import KuramotoLean.Empirical

/-!
# Continuity of `s ↦ μ_{N,s}(ω)` (discharges `hcont` of `PathResidual`)

Luçon–Poquet, arXiv:1505.00497, (1.4) and (2.4). The field `hcont` of `PathResidual` asks that
`s ↦ muN (SI.sys N) s ω` be continuous for the given `ω`. Continuity of the lifted angles gives
continuity of the empirical measures in `H^{-1}_d` (`continuous_empiricalVec`), once all classes are
nonempty (`eventually_classCount_pos`). Path continuity holds almost surely (`ParticleSystem.solves`),
so the statement proved here is the almost-sure form: for all large `N`, almost surely the path is
continuous. The pointwise lemma `continuous_muN_of_continuous_path` is what `hcont` needs at each `ω`
where the path is continuous.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology
open scoped NNReal

namespace Kuramoto

variable {P : Params}

/-- **Pointwise form**: if all classes are nonempty and the lifted angles are continuous at `ω`,
then `s ↦ muN S s ω` is continuous. -/
theorem continuous_muN_of_continuous_path {δ : ℝ} {w : ℕ → Idx P.d} {N : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (S : ParticleSystem P δ w N μ) (ω : Ω) (hc : ∀ k, 0 < classCount P w N k)
    (hφ : Continuous fun t : ℝ≥0 => S.φ t ω) :
    Continuous fun s : ℝ => muN S s ω := by
  have h1 := (continuous_empiricalVec (P := P) (w := w) (N := N) hc hφ).comp
    continuous_real_toNNReal
  simp only [muN, dif_pos hc]
  exact h1

/-- **Almost-sure form**: if all classes are nonempty, then almost surely `s ↦ muN S s ω` is
continuous, by `ParticleSystem.solves`. -/
theorem ae_continuous_muN {δ : ℝ} {w : ℕ → Idx P.d} {N : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (S : ParticleSystem P δ w N μ) (hc : ∀ k, 0 < classCount P w N k) :
    ∀ᵐ ω ∂μ, Continuous fun s : ℝ => muN S s ω := by
  filter_upwards [S.solves] with ω hω
  exact continuous_muN_of_continuous_path S ω hc hω.1

/-- **Discharge of `hcont` (a.s. form)**: for all large `N` (all classes nonempty, by admissibility),
almost surely `s ↦ muN (SI.sys N) s ω` is continuous. -/
theorem eventually_ae_continuous_muN {Ω : Type*} [MeasurableSpace Ω] {δ r : ℝ} {hr : SelfCons P δ r}
    {w : ℕ → Idx P.d} {μ : Measure Ω} [IsProbabilityMeasure μ] {LA : LinearAt P δ r hr}
    {tf : ℝ} {t0 : ℕ → ℝ} {C0 : ℝ} (SI : StochasticInputs w μ LA tf t0 C0)
    (hw : Admissible P w) :
    ∀ᶠ N : ℕ in atTop, ∀ᵐ ω ∂μ, Continuous fun s : ℝ => muN (SI.sys N) s ω := by
  filter_upwards [eventually_classCount_pos P w hw] with N hN
  exact ae_continuous_muN (SI.sys N) hN

end Kuramoto
