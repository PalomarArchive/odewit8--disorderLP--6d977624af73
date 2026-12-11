module

public import KuramotoLean.GridNoise

/-!
# The sequential assembly of the residual (WP8b, steps 2 and 3)

`PathResidual.of_events` *constructs* the residual (the bounds `StopBounds` of the three schemes of
§7) on the good event: the noise bounds `hZ` come from the grid events (`blkZ_bound_of_gridA`),
the starting bounds `hS0` from the projection (`Scheme.p_nu_zero_of_start`), the start of step 2 from the event
`B^N`, and the starts of steps 3 and of the main scheme from the outputs of `approach_step2` and
`scheme_bound`.
-/

@[expose] public section

noncomputable section

namespace Kuramoto

open Set MeasureTheory Filter Topology
open scoped NNReal

variable {P : Params}

/-- `ν_{n,0}` lies in the kernel of `p_{ψ_{n-1}}` (orthogonality of the projection), as soon as the
path starts in the tube around the hint, `‖μ_{t_0} - q_{a_0}‖ ≤ σ`. -/
lemma Scheme.p_nu_zero_of_start (S : Scheme (Hd P)) (hh : ‖S.μ S.t0 - S.q S.a0‖ ≤ S.σ) {n : ℕ} (h1 : 1 ≤ n)
    (hn : n ≤ S.nf) : S.p (S.psi (n - 1)) (S.nu n 0) = 0 := by
  have hτ1 := Scheme.one_le_nτ S
  have hm1 : 1 ≤ min n S.nτ := le_min h1 hτ1
  have hpsi : S.psi (n - 1) = S.gam (min n S.nτ - 1) := by
    unfold Scheme.psi
    congr 2
    omega
  rw [Scheme.nu_zero, hpsi]
  obtain ⟨k, hk⟩ : ∃ k, min n S.nτ - 1 = k := ⟨_, rfl⟩
  rw [hk]
  cases k with
  | zero =>
    rw [Scheme.gam_zero, Scheme.Tn_zero]
    exact S.proj_spec S.a0 (S.μ S.t0) hh
  | succ j =>
    have hmn : min n S.nτ = j + 2 := by omega
    have hjn : j + 1 ≤ S.nf := by have := min_le_left n S.nτ; omega
    have hjτ : j + 1 < S.nτ := by have := min_le_right n S.nτ; omega
    have hT : S.T ∈ Icc (0 : ℝ) S.T := ⟨S.T_pos.le, le_rfl⟩
    have hlt := Scheme.norm_nu_lt S (n := j + 1) (by omega) hjn hjτ hT
    rw [Scheme.nu_unstopped S (by omega) hjτ hT] at hlt
    simp only [Nat.add_sub_cancel] at hlt
    have e : S.Tn j + S.T = S.Tn (j + 1) := (Scheme.Tn_succ S j).symm
    rw [e] at hlt
    rw [Scheme.gam_succ]
    exact S.proj_spec (S.gam j) (S.μ (S.Tn (j + 1))) hlt.le

/-- **`StopBounds.hS0`**: (2.16) on every block, as soon as the path starts in the tube. -/
lemma hS0_of_start {δ r : ℝ} {hr : SelfCons P δ r} (LA : LinearAt P δ r hr) (S : Scheme (Hd P))
    (hP : S.toProjData = LA.pd) (hh : ‖S.μ S.t0 - S.q S.a0‖ ≤ S.σ) :
    ∀ n, 1 ≤ n → n ≤ S.nf → ∀ t ∈ Icc 0 S.T,
      ‖LA.I.T (-1) (S.psi (n - 1)) t (S.nu n 0)‖ ≤
        LA.K.CL * Real.exp (-(LA.K.γ * t)) * ‖S.nu n 0‖ := by
  intro n h1 hn t ht
  refine norm_T_le_of_p LA ?_ ht.1
  have h := Scheme.p_nu_zero_of_start S hh h1 hn
  have hp : S.p (S.psi (n - 1)) (S.nu n 0) = -(LA.I.prof.pCLM (-1) (S.psi (n - 1)) (S.nu n 0)) :=
    (congrFun (congrFun (congrArg ProjData.p hP) _) _).trans (LA.pd_p _ _)
  rw [hp] at h
  exact neg_eq_zero.1 h


section Events

variable {Ω : Type*} [m : MeasurableSpace Ω] {δ r : ℝ} {hr : SelfCons P δ r} {w : ℕ → Idx P.d}
  {μ : Measure Ω} [IsProbabilityMeasure μ] {LA : LinearAt P δ r hr} {tf : ℝ} {t0 : ℕ → ℝ} {C0 : ℝ}
  {SI : StochasticInputs w μ LA tf t0 C0} (PI : PDEInput SI)

/-- The noise event `Ã^N` of step 2 (grid `s₁ + (n-1)T`, `ñ_f` blocks). -/
def PDEInput.A2ev (ε₀ : ℝ) (N : ℕ) : Set Ω :=
  SI.gridA N (PI.s₁ ε₀) LA.K.T (LA.n2 ε₀ N) (PI.ψ2n ε₀ N)

/-- The noise event `Ã^N` of step 3 (grid `s₂ + (n-1)T̂`, `m₃ + 1` blocks). -/
def PDEInput.A3ev (ε₀ : ℝ) (N : ℕ) : Set Ω :=
  SI.gridA N (PI.s₂ ε₀ N) (PI.T3 ε₀ N) (PI.m3Of ε₀ N + 1) (PI.ψ3n ε₀ N)

/-- The last block of step 3 starts at `t0 N`. -/
lemma PDEInput.sch3_Tn {ε₀ : ℝ} {N : ℕ} (hlarge : PI.s₂ ε₀ N + LA.K.T ≤ t0 N) (path : ℝ → Hd P)
    (hc : Continuous path) :
    (PI.sch3 ε₀ N path hc).Tn ((PI.sch3 ε₀ N path hc).nf - 1) = t0 N := by
  have h := (PI.T3_spec ε₀ N hlarge).2.2
  simp only [Scheme.Tn, pathScheme, pathS2, pathS3, Nat.add_sub_cancel]
  unfold PDEInput.s₂ at h
  linarith

/-- **The residual, constructed** (WP8b, steps 2 and 3): on the good event
`A^N ∩ Ã₂^N ∩ Ã₃^N ∩ B^N` the bounds `StopBounds` of the three schemes hold, sequentially: step 2
starts in the tube by `B^N`, step 3 by the output of `approach_step2`, the main scheme by the output of
`scheme_bound` for step 3. -/
theorem PathResidual.of_events {ε₀ : ℝ} (hε₀ : 0 < ε₀) {N : ℕ} (hN : 0 < N) {ω : Ω}
    (Dk : MildDict LA (SI.sys N)) (hφ : Continuous fun s : ℝ≥0 => (SI.sys N).φ s ω)
    (hxi : ∀ k, |xi P w N k| ≤ (N : ℝ) ^ zeta)
    (hlarge : PI.s₂ ε₀ N + LA.K.T ≤ t0 N) (hsm2 : LA.K2.Small (rhoN N) (etaN N))
    (hH : ∀ n, 1 ≤ n → n ≤ LA.n2 ε₀ N →
      LA.K.HalfSmall (halve ((1 + ‖LA.Q.b0‖ * LA.pd.Cproj) * ε₀) n) (etaN N))
    (hσ1 : 2 * LA.K.CL * ((1 + ‖LA.Q.b0‖ * LA.pd.Cproj) * ε₀) ≤ LA.pd.σ)
    (hσ2 : 2 * LA.K.CL * rhoN N ≤ LA.pd.σ)
    (hBω : ω ∈ PI.Bev ε₀ N) (hA2 : ω ∈ PI.A2ev ε₀ N) (hA3 : ω ∈ PI.A3ev ε₀ N)
    (hA : ω ∈ SI.Aev (PI.ψn ε₀) N) : PathResidual PI ε₀ N ω Dk hφ := by
  have hc := continuous_muN_of_continuous_path (SI.sys N) ω Dk.hpos hφ
  have hCL1 := LA.K.one_le_CL
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hρpos : 0 < rhoN N := Real.rpow_pos_of_pos hNpos _
  have hCproj := LA.pd.Cproj_nonneg
  have hb0 := norm_nonneg LA.Q.b0
  have hh1 : 0 < (1 + ‖LA.Q.b0‖ * LA.pd.Cproj) * ε₀ := by
    have := mul_nonneg hb0 hCproj; positivity
  have hε₀h : ε₀ ≤ (1 + ‖LA.Q.b0‖ * LA.pd.Cproj) * ε₀ := by
    have := mul_nonneg hb0 hCproj; nlinarith
  have hε₀σ : ε₀ ≤ LA.pd.σ := by nlinarith
  have hρσ : rhoN N ≤ LA.pd.σ := by nlinarith
  have hsm : LA.K.Small (rhoN N) (etaN N) := LA.small_of_K2 hsm2
  obtain ⟨hT3le, hT3', -⟩ := PI.T3_spec ε₀ N hlarge
  have hT3 := PI.le_T3 ε₀ N
  -- the scheme data
  have hqS : ∀ ψ, LA.pd.q ψ = rotH P ψ LA.Q.q0 := fun ψ => LA.pd_q ψ
  have hlipq : ∀ ψ ψ', ‖rotH P ψ LA.Q.q0 - rotH P ψ' LA.Q.q0‖ ≤ ‖LA.Q.b0‖ * |ψ - ψ'| :=
    fun ψ ψ' => norm_rotH_q_sub_le LA.Q ψ ψ'
  have hrec : ∀ (X : Scheme (Hd P)) (K : BlockConsts), X.toProjData = LA.pd → LA.K.CP ≤ K.CP →
      LA.K.Crec ≤ K.Crec → ∀ n, 1 ≤ n → n + 1 ≤ X.nτ → n ≤ X.nf → ‖X.nu (n + 1) 0‖ ≤
        K.CP * ‖X.nu n X.T‖ + K.Crec * (‖X.nu n X.T‖ + ‖X.nu n 0‖) ^ 2 := by
    intro X K hX hCP hCrec
    refine Scheme.hrec_of_inputs' LA.I.toLinearInputs LA.Q X K
      (fun ψ => (congrFun (congrArg ProjData.q hX) ψ).trans (LA.pd_q ψ))
      (fun ψ u => (congrFun (congrFun (congrArg ProjData.p hX) ψ) u).trans (LA.pd_p ψ u))
      (LA.hCP.trans hCP) ?_
    rw [congrArg ProjData.Cproj hX]
    exact LA.hCrec.trans hCrec
  -- step 2
  have hS2 : (PI.sch2 ε₀ N _ hc).toProjData = LA.pd := rfl
  have h02 : ‖(PI.sch2 ε₀ N _ hc).μ (PI.sch2 ε₀ N _ hc).t0 -
      (PI.sch2 ε₀ N _ hc).q (PI.sch2 ε₀ N _ hc).a0‖ ≤ (PI.sch2 ε₀ N _ hc).σ := by
    show ‖muN (SI.sys N) (PI.s₁ ε₀) ω - LA.pd.q PI.θ0‖ ≤ LA.pd.σ
    rw [LA.pd_q]; exact hBω.trans hε₀σ
  have B2 : StopBounds Dk ω (etaN N) (PI.sch2 ε₀ N _ hc) (le_refl _) :=
    ⟨hS0_of_start LA _ hS2 h02, blkZ_bound_of_gridA SI hN _ (PI.ψ2n ε₀ N)
      (fun i _ => (PI.sch2_psi ε₀ N ω Dk.hpos hc i).symm) hA2⟩
  have Dt2 : Scheme.StoppedData (PI.sch2 ε₀ N _ hc) LA.K (etaN N) :=
    (B2.toStopRes hN hxi (fun _ => rfl) (fun ψ => LA.pd_q ψ) hφ).toData
  have hspec := nfTilde_spec hh1 hρpos
  obtain ⟨hno2, hA2out, -⟩ := Scheme.approach_step2 (S := PI.sch2 ε₀ N _ hc) (K := LA.K)
    (η := etaN N) (ε0 := ε₀) (θ0 := PI.θ0) (Cq := ‖LA.Q.b0‖) (ρ := rhoN N) hε₀ hb0
    (fun ψ ψ' => by
      show ‖LA.pd.q ψ - LA.pd.q ψ'‖ ≤ _
      rw [hqS, hqS]; exact hlipq ψ ψ')
    rfl (LA.pd_proj_q _) hH hσ1 hspec.1
    (by show ‖muN (SI.sys N) (PI.s₁ ε₀) ω - LA.pd.q PI.θ0‖ ≤ ε₀
        rw [LA.pd_q]; exact hBω)
    hspec.2 Dt2 (hrec _ LA.K hS2 le_rfl le_rfl)
  -- step 3
  have hS3 : (PI.sch3 ε₀ N _ hc).toProjData = LA.pd := rfl
  have hsm3 : (LA.K.withT (PI.sch3 ε₀ N _ hc).T hT3).Small (rhoN N) (etaN N) :=
    BlockConsts.Small.of_le_T LA.K hT3 hT3' _ hsm2
  have hA2σ : ‖(PI.sch2 ε₀ N _ hc).μ ((PI.sch2 ε₀ N _ hc).Tn (PI.sch2 ε₀ N _ hc).nf) -
      (PI.sch2 ε₀ N _ hc).q ((PI.sch2 ε₀ N _ hc).psi (PI.sch2 ε₀ N _ hc).nf)‖ ≤ rhoN N / 2 :=
    hA2out
  have h03 : ‖(PI.sch3 ε₀ N _ hc).μ (PI.sch3 ε₀ N _ hc).t0 -
      (PI.sch3 ε₀ N _ hc).q (PI.sch3 ε₀ N _ hc).a0‖ ≤ (PI.sch3 ε₀ N _ hc).σ :=
    hA2σ.trans (by show rhoN N / 2 ≤ LA.pd.σ; linarith)
  have B3 : StopBounds Dk ω (etaN N) (PI.sch3 ε₀ N _ hc) hT3 :=
    ⟨hS0_of_start LA _ hS3 h03, blkZ_bound_of_gridA SI hN _ (PI.ψ3n ε₀ N)
      (fun i _ => (PI.sch3_psi ε₀ N ω Dk.hpos hc i).symm) hA3⟩
  have Dt3 : Scheme.StoppedData (PI.sch3 ε₀ N _ hc) (LA.K.withT (PI.sch3 ε₀ N _ hc).T hT3)
      (etaN N) := (B3.toStopRes hN hxi (fun _ => rfl) (fun ψ => LA.pd_q ψ) hφ).toData
  have hS3psi0 : (PI.sch3 ε₀ N _ hc).psi 0 = (PI.sch2 ε₀ N _ hc).psi (PI.sch2 ε₀ N _ hc).nf := by
    rw [Scheme.psi_zero_eq]
    exact Scheme.proj_psi_fix (PI.sch2 ε₀ N _ hc) (n := (PI.sch2 ε₀ N _ hc).nf) (by omega) (hA2σ.trans (by
      show rhoN N / 2 ≤ LA.pd.σ; linarith))
  have h03' : ‖(PI.sch3 ε₀ N _ hc).nu 1 0‖ ≤ rhoN N := by
    rw [Scheme.nu_one_zero, hS3psi0]
    exact hA2σ.trans (by linarith)
  obtain ⟨hno3, hbd3⟩ := Scheme.scheme_bound (S := PI.sch3 ε₀ N _ hc) hsm3
    (by show 2 * LA.K.CL * rhoN N ≤ LA.pd.σ; exact hσ2) (Nat.le_add_left 1 _) h03' Dt3
    (fun n h1 hn hnf => hrec _ (LA.K.withT (PI.sch3 ε₀ N _ hc).T hT3) hS3 le_rfl le_rfl n h1 hn
      (by omega))
  -- the main scheme
  have hSM : (PI.schM ε₀ N _ hc).toProjData = LA.pd := rfl
  have hbd := (hbd3 (PI.sch3 ε₀ N _ hc).nf (Nat.le_add_left 1 _) le_rfl).1
  have hnu : (PI.sch3 ε₀ N _ hc).nu (PI.sch3 ε₀ N _ hc).nf 0 =
      (PI.schM ε₀ N _ hc).μ (PI.schM ε₀ N _ hc).t0 - (PI.schM ε₀ N _ hc).q (PI.schM ε₀ N _ hc).a0 := by
    rw [Scheme.nu_n_zero _ (by omega)]
    show muN (SI.sys N) _ ω - LA.pd.q _ = muN (SI.sys N) (t0 N) ω - LA.pd.q _
    rw [PI.sch3_Tn hlarge]
    rfl
  have h0M : ‖(PI.schM ε₀ N _ hc).μ (PI.schM ε₀ N _ hc).t0 -
      (PI.schM ε₀ N _ hc).q (PI.schM ε₀ N _ hc).a0‖ ≤ (PI.schM ε₀ N _ hc).σ := by
    rw [← hnu]
    exact hbd.trans hρσ
  have B : StopBounds Dk ω (etaN N) (PI.schM ε₀ N _ hc) (le_refl _) :=
    ⟨hS0_of_start LA _ hSM h0M, blkZ_bound_of_gridA SI hN _ (PI.ψn ε₀ N)
      (fun i _ => (PI.schM_psi ε₀ N ω Dk.hpos hφ hlarge i).symm) hA⟩
  exact ⟨B2, B3, B⟩

end Events

end Kuramoto
