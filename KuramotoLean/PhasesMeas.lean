module

public import KuramotoLean.Assembly

/-!
# Measurability of the scheme phases (WP8 step 4)

`PDEInput.ψn`, `ψ2n`, `ψ3n` are defined for every `ω` through `RawScheme` (rational exit times, no
continuity guard), so `ℱ_{T_i}`-measurability follows from `RawScheme.measurable_psi`, the
adaptedness of the angles (`ItoInterface.adapted_φ`) and the Borel measurability of the truncated
projection (`measurable_projFn_comp`).
-/

@[expose] public section

noncomputable section

namespace Kuramoto

open Set MeasureTheory
open scoped NNReal

variable {P : Params}

section

variable {Ω : Type*} [m : MeasurableSpace Ω] {δ r : ℝ} {hr : SelfCons P δ r} {w : ℕ → Idx P.d}
  {μ : Measure Ω} [IsProbabilityMeasure μ] {LA : LinearAt P δ r hr} {tf : ℝ} {t0 : ℕ → ℝ}
  {C0 : ℝ} {SI : StochasticInputs w μ LA tf t0 C0} (PI : PDEInput SI)

/-- The filtration `s ↦ ℱ_{s⁺}` on `ℝ`. -/
def StochasticInputs.Fℝ (SI : StochasticInputs w μ LA tf t0 C0) (N : ℕ) (s : ℝ) :
    MeasurableSpace Ω := (SI.ito N).ℱ s.toNNReal

lemma StochasticInputs.Fℝ_mono (N : ℕ) : Monotone (SI.Fℝ N) :=
  fun _ _ h => (SI.ito N).ℱ.mono (Real.toNNReal_le_toNNReal h)

lemma StochasticInputs.measurable_xN (N : ℕ) (s : ℝ) :
    Measurable[SI.Fℝ N s] (SI.xN N s) := by
  have hj : ∀ j : Fin N, Measurable[SI.Fℝ N s] (fun ω => (SI.sys N).φ s.toNNReal ω j) :=
    fun j => ((SI.ito N).adapted_φ j s.toNNReal).measurable
  exact @measurable_pi_lambda Ω (Fin N) (fun _ => ℝ) (SI.Fℝ N s) _ _ hj

variable (N : ℕ) (h : ∀ k, 0 < classCount P w N k)

lemma PDEInput.continuous_Φh : Continuous (PDEInput.Φh (P := P) (w := w) N h) :=
  continuous_empiricalToHd h

lemma PDEInput.measurable_hproj :
    Measurable fun p : ℝ × (Fin N → ℝ) => LA.pd.proj p.1 (PDEInput.Φh (P := P) (w := w) N h p.2) :=
  LA.measurable_pd_proj (PDEInput.continuous_Φh N h)

lemma PDEInput.measurable_hdev :
    Measurable fun p : ℝ × (Fin N → ℝ) =>
      ‖PDEInput.Φh (P := P) (w := w) N h p.2 - LA.pd.q p.1‖ :=
  ((PDEInput.continuous_Φh N h).comp continuous_snd |>.sub
    (LA.continuous_pd_q.comp continuous_fst)).norm.measurable

theorem PDEInput.measurable_ψ2n (ε₀ : ℝ) (N : ℕ) (i : ℕ) :
    Measurable[(SI.ito N).ℱ (PI.s₁ ε₀ + (i : ℝ) * LA.K.T).toNNReal] (PI.ψ2n ε₀ N i) := by
  by_cases h : ∀ k, 0 < classCount P w N k
  · have e : PI.ψ2n ε₀ N i = fun ω => (PI.r2 ε₀ N h ω).psi i := by
      funext ω; unfold PDEInput.ψ2n; rw [dif_pos h]
    rw [e]
    have hT : 0 ≤ LA.K.T := by linarith [LA.K.one_le_T]
    exact measurable_psi LA.pd (PDEInput.Φh (P := P) (w := w) N h) (SI.Fℝ N)
      (SI.Fℝ_mono N) (PI.s₁ ε₀) LA.K.T hT (LA.n2 ε₀ N) (fun _ => PI.θ0) (SI.xN N)
      (PDEInput.measurable_hproj N h) (PDEInput.measurable_hdev N h)
      (SI.measurable_xN N) measurable_const i
  · have e : PI.ψ2n ε₀ N i = fun _ => 0 := by
      funext ω; unfold PDEInput.ψ2n; rw [dif_neg h]
    rw [e]; exact measurable_const

theorem PDEInput.measurable_r2psi (ε₀ : ℝ) (N : ℕ) (h : ∀ k, 0 < classCount P w N k) (i : ℕ) :
    Measurable[SI.Fℝ N (PI.s₁ ε₀ + (i : ℝ) * LA.K.T)]
      (fun ω => (PI.r2 ε₀ N h ω).psi i) := by
  have hT : 0 ≤ LA.K.T := by linarith [LA.K.one_le_T]
  exact measurable_psi LA.pd (PDEInput.Φh (P := P) (w := w) N h) (SI.Fℝ N)
      (SI.Fℝ_mono N) (PI.s₁ ε₀) LA.K.T hT (LA.n2 ε₀ N) (fun _ => PI.θ0) (SI.xN N)
      (PDEInput.measurable_hproj N h) (PDEInput.measurable_hdev N h)
      (SI.measurable_xN N) measurable_const i

theorem PDEInput.measurable_r3psi (ε₀ : ℝ) (N : ℕ) (h : ∀ k, 0 < classCount P w N k) (i : ℕ) :
    Measurable[SI.Fℝ N (PI.s₂ ε₀ N + (i : ℝ) * PI.T3 ε₀ N)]
      (fun ω => (PI.r3 ε₀ N h ω).psi i) := by
  have hT : 0 ≤ PI.T3 ε₀ N := by linarith [LA.K.one_le_T, PI.le_T3 ε₀ N]
  exact measurable_psi LA.pd (PDEInput.Φh (P := P) (w := w) N h) (SI.Fℝ N)
      (SI.Fℝ_mono N) (PI.s₂ ε₀ N) (PI.T3 ε₀ N) hT (PI.m3Of ε₀ N + 1)
      (fun ω => (PI.r2 ε₀ N h ω).psi (LA.n2 ε₀ N)) (SI.xN N)
      (PDEInput.measurable_hproj N h) (PDEInput.measurable_hdev N h)
      (SI.measurable_xN N) (PI.measurable_r2psi ε₀ N h (LA.n2 ε₀ N)) i

theorem PDEInput.measurable_ψ3n (ε₀ : ℝ) (N : ℕ) (i : ℕ) :
    Measurable[(SI.ito N).ℱ (PI.s₂ ε₀ N + (i : ℝ) * PI.T3 ε₀ N).toNNReal] (PI.ψ3n ε₀ N i) := by
  by_cases h : ∀ k, 0 < classCount P w N k
  · have e : PI.ψ3n ε₀ N i = fun ω => (PI.r3 ε₀ N h ω).psi i := by
      funext ω; unfold PDEInput.ψ3n; rw [dif_pos h]
    rw [e]
    exact PI.measurable_r3psi ε₀ N h i
  · have e : PI.ψ3n ε₀ N i = fun _ => 0 := by
      funext ω; unfold PDEInput.ψ3n; rw [dif_neg h]
    rw [e]; exact measurable_const

theorem PDEInput.measurable_ψn (ε₀ : ℝ) (N : ℕ) (i : ℕ) :
    Measurable[SI.𝒢 N i] (PI.ψn ε₀ N i) := by
  by_cases h : (∀ k, 0 < classCount P w N k) ∧ PI.s₂ ε₀ N + LA.K.T ≤ t0 N
  · have e : PI.ψn ε₀ N i = fun ω => (PI.rM ε₀ N h.1 ω).psi i := by
      funext ω; unfold PDEInput.ψn; rw [dif_pos h]
    rw [e]
    have hT : 0 ≤ LA.K.T := by linarith [LA.K.one_le_T]
    have hglue := (PI.T3_spec ε₀ N h.2).2.2
    have ha : Measurable[SI.Fℝ N (t0 N)] (fun ω => (PI.r3 ε₀ N h.1 ω).psi (PI.m3Of ε₀ N)) := by
      have := PI.measurable_r3psi ε₀ N h.1 (PI.m3Of ε₀ N)
      have e2 : PI.s₂ ε₀ N + (PI.m3Of ε₀ N : ℝ) * PI.T3 ε₀ N = t0 N := by linarith
      rwa [e2] at this
    exact measurable_psi LA.pd (PDEInput.Φh (P := P) (w := w) N h.1) (SI.Fℝ N)
      (SI.Fℝ_mono N) (t0 N) LA.K.T hT (nfN LA.K.T tf t0 N)
      (fun ω => (PI.r3 ε₀ N h.1 ω).psi (PI.m3Of ε₀ N)) (SI.xN N)
      (PDEInput.measurable_hproj N h.1) (PDEInput.measurable_hdev N h.1)
      (SI.measurable_xN N) ha i
  · have e : PI.ψn ε₀ N i = fun _ => 0 := by
      funext ω; unfold PDEInput.ψn; rw [dif_neg h]
    rw [e]; exact measurable_const

end

end Kuramoto
