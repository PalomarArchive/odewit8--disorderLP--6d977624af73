module

public import KuramotoLean.MildEquation
public import KuramotoLean.Conditioning
public import KuramotoLean.GridNoise
public import KuramotoLean.Assembly
public import KuramotoLean.PhasesMeas
public import KuramotoLean.T3.Assembly
public import KuramotoLean.T1.Assembly

/-!
# The main theorem (Luçon–Poquet, Theorem 2.3)

Assembles `dynamics` (`MainTheorem.lean`), `blockBound` (`MildEquation.lean`) and the Doob step
(`Conditioning.lean`). The `𝒢`-measurability of the phases is a theorem (`PhasesMeas.lean`).
-/

@[expose] public section

noncomputable section

namespace Kuramoto

open Set MeasureTheory Filter Topology
open scoped NNReal ENNReal

variable {P : Params}

section Events

variable {Ω : Type*} [m : MeasurableSpace Ω] {δ r : ℝ} {hr : SelfCons P δ r} {w : ℕ → Idx P.d}
  {μ : Measure Ω} [IsProbabilityMeasure μ] {LA : LinearAt P δ r hr} {tf : ℝ} {C0 : ℝ}
  {t0 : ℕ → ℝ} {SI : StochasticInputs w μ LA tf t0 C0} (PI : PDEInput SI)

/-- `P(Eᶜ) → 0` for the noise events `E = A^N ∩ Ã₂^N ∩ Ã₃^N` of the three schemes: each is the generic
grid event `gridA` (`tendsto_gridA_compl`), with `nf ≤ A √N` for the three grids. -/
theorem tendsto_noiseEvents (hw : Admissible P w) (ht0 : ∀ N, t0 N = C0 * Real.log N)
    (hC0 : LA.K.T * (1 / 2 - 2 * zeta) / Real.log 2 + 1 ≤ C0)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    Tendsto (fun N : ℕ => μ.real (SI.Aev (PI.ψn ε₀) N ∩ PI.A2ev ε₀ N ∩ PI.A3ev ε₀ N)ᶜ) atTop (𝓝 0) := by
  have hT1 := LA.K.one_le_T
  have hT : 0 < LA.K.T := by linarith
  have hC00 : 0 ≤ C0 := by
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hz : 0 < 1 / 2 - 2 * zeta := by unfold zeta; norm_num
    have : 0 ≤ LA.K.T * (1 / 2 - 2 * zeta) / Real.log 2 := by positivity
    linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hz : 0 < 1 / 2 - 2 * zeta := by unfold zeta; norm_num
  -- the three families of grids
  have h1 : Tendsto (fun N : ℕ => μ.real (SI.Aev (PI.ψn ε₀) N)ᶜ) atTop (𝓝 0) := by
    refine tendsto_gridA_compl SI hw (A := (tf + 1) / LA.K.T) (by have := SI.tf_nonneg; positivity)
      (Tmax := LA.K.T) (fun N => t0 N) (fun _ => LA.K.T) (fun N => nfN LA.K.T tf t0 N)
      (PI.ψn ε₀) (fun N => SI.t0_nonneg N) (Eventually.of_forall fun N => ⟨hT1, le_rfl⟩)
      (Eventually.of_forall fun N => ?_) (fun N i => PI.measurable_ψn ε₀ N i)
    have := nfN_le hT SI.tf_nonneg N (SI.t0_nonneg N)
    calc (nfN LA.K.T tf t0 N : ℝ) ≤ Real.sqrt N * (tf + 1) / LA.K.T := this
      _ = (tf + 1) / LA.K.T * Real.sqrt N := by ring
  have h2 : Tendsto (fun N : ℕ => μ.real (PI.A2ev ε₀ N)ᶜ) atTop (𝓝 0) := by
    set a1 : ℝ := |Real.log ((1 + ‖LA.Q.b0‖ * LA.pd.Cproj) * ε₀)| / Real.log 2 + 2 with ha1
    set b1 : ℝ := (1 / 2 - 2 * zeta) / Real.log 2 with hb1
    have ha10 : 0 ≤ a1 := by rw [ha1]; positivity
    have hb10 : 0 ≤ b1 := by rw [hb1]; positivity
    refine tendsto_gridA_compl SI hw (A := a1 + 2 * b1) (by positivity) (Tmax := LA.K.T)
      (fun _ => PI.s₁ ε₀) (fun _ => LA.K.T) (fun N => LA.n2 ε₀ N) (PI.ψ2n ε₀)
      (fun _ => PI.s₁_nonneg ε₀) (Eventually.of_forall fun N => ⟨hT1, le_rfl⟩) ?_
      (fun N i => PI.measurable_ψ2n ε₀ N i)
    filter_upwards [eventually_ge_atTop 2] with N hN
    have h := LA.n2_le hε₀ hN
    have hNr : (1 : ℝ) ≤ Real.sqrt N := by
      rw [Real.one_le_sqrt]; exact_mod_cast (by omega : 1 ≤ N)
    have hlog := log_le_two_sqrt (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
    calc (LA.n2 ε₀ N : ℝ) ≤ a1 + b1 * Real.log N := h
      _ ≤ a1 * Real.sqrt N + b1 * (2 * Real.sqrt N) := by
          have := mul_le_mul_of_nonneg_left hlog hb10
          nlinarith
      _ = (a1 + 2 * b1) * Real.sqrt N := by ring
  have h3 : Tendsto (fun N : ℕ => μ.real (PI.A3ev ε₀ N)ᶜ) atTop (𝓝 0) := by
    have hlarge := PI.eventually_large hε₀ hC0 ht0
    refine tendsto_gridA_compl SI hw (A := 2 * C0 / LA.K.T + 1) (by positivity)
      (Tmax := 2 * LA.K.T) (fun N => PI.s₂ ε₀ N) (fun N => PI.T3 ε₀ N)
      (fun N => PI.m3Of ε₀ N + 1) (PI.ψ3n ε₀) (fun N => ?_) ?_ ?_ (fun N i => PI.measurable_ψ3n ε₀ N i)
    · unfold PDEInput.s₂
      have := PI.s₁_nonneg ε₀
      positivity
    · filter_upwards [hlarge] with N hN
      exact ⟨hT1.trans (PI.le_T3 ε₀ N), (PI.T3_spec ε₀ N hN).2.1⟩
    · filter_upwards [eventually_ge_atTop 2] with N hN
      have hm := PI.m3Of_le (PI.s₁_nonneg ε₀) hC00 ht0 (by omega : 1 ≤ N)
      have hNr : (1 : ℝ) ≤ Real.sqrt N := by
        rw [Real.one_le_sqrt]; exact_mod_cast (by omega : 1 ≤ N)
      have hlog := log_le_two_sqrt (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
      push_cast
      calc (PI.m3Of ε₀ N : ℝ) + 1 ≤ C0 * Real.log N / LA.K.T + 1 := by linarith
        _ ≤ C0 * (2 * Real.sqrt N) / LA.K.T + Real.sqrt N := by
            have : C0 * Real.log N / LA.K.T ≤ C0 * (2 * Real.sqrt N) / LA.K.T := by
              gcongr
            linarith
        _ = (2 * C0 / LA.K.T + 1) * Real.sqrt N := by ring
  have hsum := (h1.add h2).add h3
  rw [zero_add, add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun N => measureReal_nonneg) fun N => ?_
  simp only [Set.compl_inter]
  exact (measureReal_union_le _ _).trans (add_le_add
    ((measureReal_union_le _ _).trans (add_le_add le_rfl le_rfl)) le_rfl)

end Events

/-- Luçon–Poquet, Theorem 2.3, for the finite symmetric disorder laws represented by
`Params`. Each frequency class, including class zero, has positive weight.

For sufficiently small disorder on the synchronized branch, `bFun` is linear and has
first-order term `δ * omSum P ξ` on zero-sum fluctuations. If the empirical initial
measures converge in probability to a datum close to the stationary manifold, then on
the square-root time scale the empirical trajectory follows a rotating profile. After
the logarithmic initial time, the error is uniformly small on sets whose complementary
probabilities tend to zero. -/
theorem main_theorem.{u} (hK : 1 < P.K) :
    let L := T1.linearTheory_stBranch P hK
    ∃ δK : ℝ, 0 < δK ∧ ∃ C'' : ℝ, 0 ≤ C'' ∧ ∀ (δ : ℝ) (hδ : |δ| < L.δ₁), |δ| < δK →
      ((∀ ξ ξ' : Idx P.d → ℝ, bFun (L.lin δ hδ) (fun k => ξ k + ξ' k) =
          bFun (L.lin δ hδ) ξ + bFun (L.lin δ hδ) ξ') ∧
        (∀ (c : ℝ) (ξ : Idx P.d → ℝ), bFun (L.lin δ hδ) (fun k => c * ξ k) =
          c * bFun (L.lin δ hδ) ξ)) ∧
      (∀ ξ : Idx P.d → ℝ, ∑ k, ξ k = 0 →
        |bFun (L.lin δ hδ) ξ - δ * omSum P ξ| ≤ C'' * δ ^ 2 * l1 P ξ) ∧
      ∃ C0 : ℝ, 0 ≤ C0 ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ {Ω : Type u} [m : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (w : ℕ → Idx P.d), Admissible P w → ∀ (tf : ℝ)
        (SI : StochasticInputs w μ (L.lin δ hδ) tf (fun N : ℕ => C0 * Real.log N) C0)
        (p0 : Hd P), (∃ ψ, ‖p0 - rotH P ψ (L.lin δ hδ).Q.q0‖ ≤ ε₀) →
        (∀ ε > 0, Tendsto (fun N : ℕ => μ.real {ω | ε ≤ ‖muN (SI.sys N) 0 ω - p0‖}) atTop (𝓝 0)) →
        ∃ θ0 : ℝ, ∀ ε : ℝ, 0 < ε →
        ∃ G : ℕ → Set Ω, (∀ᶠ N : ℕ in atTop, ∀ ω ∈ G N,
          ∀ t ∈ Icc (C0 * (N : ℝ) ^ (-1 / 2 : ℝ) * Real.log N) tf,
            ‖muN (SI.sys N) (Real.sqrt N * t) ω -
              rotH P (θ0 + bFun (L.lin δ hδ) (xi P w N) * t) (L.lin δ hδ).Q.q0‖ ≤ ε) ∧
          Tendsto (fun N : ℕ => μ.real (G N)ᶜ) atTop (𝓝 0) := by
  intro L
  obtain ⟨δ₂, hδ₂, C'', hC'', hb⟩ := b_expansion hK L
  refine ⟨min δ₂ 1, lt_min hδ₂ one_pos, C'', hC'', fun δ hδ hsmall => ?_⟩
  have h1 : |δ| < δ₂ := lt_of_lt_of_le hsmall (min_le_left _ _)
  have h2 : |δ| ≤ 1 := (lt_of_lt_of_le hsmall (min_le_right _ _)).le
  have hT := (L.lin δ hδ).K.one_le_T
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hz : 0 < 1 / 2 - 2 * zeta := by unfold zeta; norm_num
  refine ⟨bFun_linear (L.lin δ hδ), fun ξ hξ => hb δ hδ h1 h2 ξ hξ,
    (L.lin δ hδ).K.T * (1 / 2 - 2 * zeta) / Real.log 2 + 1, by positivity,
    (Kuramoto.T3.Asm.pdeTheory.{u} (L.lin δ hδ)).ε₀, (Kuramoto.T3.Asm.pdeTheory.{u} (L.lin δ hδ)).ε₀_pos, ?_⟩
  intro Ω _ μ _ w hw tf SI p0 hnear hconv
  let PI : PDEInput SI := ⟨(Kuramoto.T3.Asm.pdeTheory.{u} (L.lin δ hδ)).θ0 p0, (Kuramoto.T3.Asm.pdeTheory.{u} (L.lin δ hδ)).s₁ p0, (Kuramoto.T3.Asm.pdeTheory.{u} (L.lin δ hδ)).s₁_nonneg p0,
    (Kuramoto.T3.Asm.pdeTheory.{u} (L.lin δ hδ)).step1 μ w hw SI.sys p0 hnear hconv⟩
  refine ⟨PI.θ0, ?_⟩
  intro ε hε
  have hC0 : (L.lin δ hδ).K.T * (1 / 2 - 2 * zeta) / Real.log 2 + 1 ≤
      (L.lin δ hδ).K.T * (1 / 2 - 2 * zeta) / Real.log 2 + 1 := le_rfl
  refine dynamics PI PI.ψn
    (fun ε₀ N => SI.Aev (PI.ψn ε₀) N ∩ PI.A2ev ε₀ N ∩ PI.A3ev ε₀ N)
    (fun ε₀ hε₀ => tendsto_noiseEvents PI hw (fun N => rfl) hC0 hε₀)
    (hw.2 zeta (by norm_num [zeta]))
    (fun ε₀ => Conditioning.tendsto_Ω2ev SI _ (PI.measurable_ψn ε₀) hw) (fun ε₀ hε₀ => ?_) hε
  filter_upwards [hw.2 zeta (by norm_num [zeta]), eventually_gt_atTop 0,
    PI.eventually_large hε₀ hC0 (fun N => rfl), eventually_classCount_pos P w hw] with
    N hx hN0 hlarge hpos hS ω hω
  obtain ⟨hsm2, hH, hσ1, hσ2⟩ := hS
  have hφ : Continuous fun s : ℝ≥0 => (SI.sys N).φ s ω := hω.1.2
  obtain ⟨⟨hA, hA2⟩, hA3⟩ := hω.2
  exact ⟨(PathResidual.of_events PI hε₀ hN0 (MildDict.of_pos hpos) hφ hx hlarge hsm2 hH hσ1 hσ2
    hω.1.1.2 hA2 hA3 hA).toData hN0 hx hlarge⟩

end Kuramoto
