module

public import KuramotoLean.PhaseExpansion

/-!
# Prop. 5.3 (`prop:muN_qbxiN`): `μ_{N,√N t} ≈ q_{ψ_0 + b(ξ_N) t}` (block E4)

Luçon–Poquet, arXiv:1505.00497, §5. Pathwise, on the event `Ω₂^N` (whose properties are
the hypotheses). Combines `scheme_bound` (Prop 5.1, E2: `‖ν_{n,t}‖ < 2 C_L ε`),
`phase_expansion_of_inputs` (Prop 5.2, E3) and the Lipschitz bound `ψ ↦ q_ψ` in `H^{-1}`
(`norm_rotH_q_sub_le`, from `norm_rotH_sub_le`).

Edge case: we need `m := ⌊√N (t - t_0^N)/T⌋ < n_f` (the paper ignores `t = t_f` exactly).
-/

@[expose] public section

noncomputable section

namespace Kuramoto

open Set

variable {P : Params}

/-- **Lipschitz continuity of `ψ ↦ q_ψ = R_ψ q_0` in `H^{-1}`**: `‖q_ψ - q_ψ'‖ ≤ ‖∂_θ q_0‖ |ψ-ψ'|`
(here `‖b0‖ = ‖∂_θ q_0‖_{-1}`). -/
lemma norm_rotH_q_sub_le {D : ProfileData P} (Q : SmoothQ D) (ψ ψ' : ℝ) :
    ‖rotH P ψ Q.q0 - rotH P ψ' Q.q0‖ ≤ ‖Q.b0‖ * |ψ - ψ'| := by
  have h := norm_rotH_sub_le P ψ ψ' Q.q0 (Complex.I • Q.b0) (fun k n => by
    have := Q.hb0 k n
    show Complex.I * WithLp.ofLp Q.b0 k n = _
    rw [this, ← mul_assoc]
    have : Complex.I * -(Complex.I * (freq n : ℂ)) = freq n := by
      rw [mul_neg, ← mul_assoc, Complex.I_mul_I]; ring
    rw [this])
  have e : ‖Complex.I • Q.b0‖ = ‖Q.b0‖ := by rw [norm_smul]; simp
  rw [e, mul_comm] at h
  exact h

open Scheme in
/-- **Prop. 5.3**: on the event, for every `t ∈ [t_0^N, ·]` whose block index is `< n_f`,
`‖μ_{N,√N t} - q_{ψ_0 + b(ξ_N) t}‖_{-1} ≤ C N^{-1/4+2ζ}`, with `C` independent of `N`, `t`
and the sample point (`B = b(ξ_N)`, `ψ_0 = S.psi 0`, `μ_{N,s} = S.μ s`). -/
theorem prop53 {δ : ℝ} {D : ProfileData P} (I : LinearInputs P δ D) (Q : SmoothQ I.prof)
    (S : Scheme (Hd P)) (K : BlockConsts) {Cp Cb C0 tf N ζ B β t0N t ε η : ℝ}
    (hε : ε = N ^ (-1 / 2 + 2 * ζ)) (hη : η = N ^ (-1 / 2 + ζ))
    (hs : K.Small ε η) (hN : 1 ≤ N) (hζ0 : 0 ≤ ζ) (hζ : ζ ≤ 1 / 8)
    (Dt : StoppedData S K η)
    -- E2 inputs (Prop 5.1)
    (hσ : 2 * K.CL * ε ≤ S.σ) (hnf1 : 1 ≤ S.nf) (h0 : ‖S.nu 1 0‖ ≤ ε)
    -- re-centring inputs (`hrec_of_inputs`)
    (hq : ∀ ψ, S.q ψ = rotH P ψ Q.q0)
    (hCP : I.prof.CPs ≤ K.CP)
    (hCrec : I.prof.LPs * S.Cproj + 3 * I.prof.CPs * ‖Q.c0‖ * S.Cproj ^ 2 ≤ K.Crec)
    -- E3 inputs (Prop 5.2)
    (hp : ∀ ψ u, S.p ψ u = -(I.prof.pCLM (-1) ψ u))
    (hS0id : ∀ n, 1 ≤ n → n ≤ S.nf → ∀ τ ∈ Icc (0 : ℝ) S.T, ∀ u,
      Dt.S0 n τ u = I.T (-1) (S.psi (n - 1)) τ u)
    (hUid : ∀ n, 1 ≤ n → n ≤ S.nf → ∀ τ ∈ Icc (0 : ℝ) S.T, ∀ u,
      Dt.U n τ u = I.T (-1) (S.psi (n - 1)) τ u)
    (hUint : ∀ n, 1 ≤ n → n ≤ S.nf →
      IntervalIntegrable (fun s => Dt.U n (S.T - s) (Dt.D n)) MeasureTheory.volume 0 S.T)
    (hβdef : ∀ n, 1 ≤ n → n ≤ S.nf → S.p (S.psi (n - 1)) (Dt.D n) = β)
    (hCp : 0 ≤ Cp) (hF : Scheme.FirstOrder S.toProjData Cp)
    (hDoob : S.nτ = S.nf + 1 → ∀ m, m ≤ S.nf →
      |∑ i ∈ Finset.range m, S.p (S.psi i) (Dt.Z (i + 1) S.T)| ≤ N ^ (-1 / 4 + 2 * ζ))
    (hnf : (S.nf : ℝ) * S.T ≤ Real.sqrt N * tf) (htf : 0 ≤ tf)
    (hβ : β = B / Real.sqrt N) (hB : |B| ≤ Cb * N ^ ζ) (hCb : 0 ≤ Cb)
    (ht0N : 0 ≤ t0N) (ht0 : t0N ≤ C0 * N ^ (-1 / 2 : ℝ) * Real.log N) (hC0 : 0 ≤ C0)
    (ht0def : S.t0 = Real.sqrt N * t0N)
    {t : ℝ} (ht : t0N ≤ t) (hm : ⌊Real.sqrt N * (t - t0N) / S.T⌋₊ < S.nf) :
    ‖S.μ (Real.sqrt N * t) - S.q (S.psi 0 + B * t)‖ ≤
      (2 * K.CL + ‖Q.b0‖ * (1 + tf / S.T * (Cp * (4 * K.CL ^ 2) +
        ‖I.prof.v0 1‖ * (K.CL * (S.T + 2 * Real.sqrt S.T) * (K.CR * (4 * K.CL ^ 2 + 2 * K.CL))))
        + S.T * Cb + 4 * Cb * C0)) * N ^ (-1 / 4 + 2 * ζ) := by
  have hCL : 0 ≤ K.CL := by linarith [K.one_le_CL]
  have hrec := hrec_of_inputs I Q S K hq hp hCP hCrec
  obtain ⟨hno, hbd⟩ := scheme_bound hs hσ hnf1 h0 Dt hrec
  have hν : ∀ n, 1 ≤ n → n ≤ S.nf → ∀ s ∈ Icc (0 : ℝ) S.T, ‖S.nu n s‖ < 2 * K.CL * ε :=
    fun n h1 h2 => (hbd n h1 h2).2
  have hph := phase_expansion_of_inputs I S K hε hη hs hN hζ0 hζ Dt hno hσ hν hp hS0id hUid hUint
    hβdef hCp hF hDoob hnf htf hβ hB hCb ht0N ht0 hC0 ht hm.le
  set m := ⌊Real.sqrt N * (t - t0N) / S.T⌋₊ with hmdef
  have hT := S.T_pos
  have hN0 : 0 < N := by linarith
  have hsq : 0 ≤ Real.sqrt N * (t - t0N) := by
    have := Real.sqrt_nonneg N; nlinarith
  -- position inside the block
  set s := Real.sqrt N * (t - t0N) - m * S.T with hsdef
  have hs0 : 0 ≤ s := by
    have := S.floor_blocks_le _ hsq; rw [← hmdef] at this; linarith
  have hsT : s ≤ S.T := by
    have := S.lt_floor_blocks (Real.sqrt N * (t - t0N)); rw [← hmdef] at this; linarith
  have hsI : s ∈ Icc (0 : ℝ) S.T := ⟨hs0, hsT⟩
  have htime : Real.sqrt N * t = S.Tn m + s := by
    unfold Scheme.Tn; rw [ht0def, hsdef]; ring
  have hnτ : m + 1 ≤ S.nτ := by omega
  have hnτ' : m + 1 < S.nτ := by omega
  have hnu : S.nu (m + 1) s = S.μ (S.Tn m + s) - S.q (S.psi m) := by
    have e := nu_unstopped S (n := m + 1) (by omega) hnτ' hsI
    have e2 := psi_pred_eq S (n := m + 1) (by omega) hnτ
    simp only [Nat.add_sub_cancel] at e e2
    rw [e, e2]
  have hν1 := hν (m + 1) (by omega) (by omega) s hsI
  have hrate : 2 * K.CL * ε ≤ 2 * K.CL * N ^ (-1 / 4 + 2 * ζ) := by
    rw [hε]; exact mul_le_mul_of_nonneg_left (rpow_mono_exp hN (by linarith)) (by positivity)
  have hlip := norm_rotH_q_sub_le Q (S.psi m) (S.psi 0 + B * t)
  rw [← hq, ← hq] at hlip
  have e3 : S.μ (Real.sqrt N * t) - S.q (S.psi 0 + B * t) =
      S.nu (m + 1) s + (S.q (S.psi m) - S.q (S.psi 0 + B * t)) := by
    rw [hnu, htime]; abel
  rw [e3]
  rw [show S.psi m - S.psi 0 - B * t = S.psi m - (S.psi 0 + B * t) by ring] at hph
  refine (norm_add_le _ _).trans ?_
  have h2 := hlip.trans (mul_le_mul_of_nonneg_left hph (norm_nonneg _))
  exact le_trans (add_le_add (hν1.le.trans hrate) h2) (le_of_eq (by ring))

end Kuramoto
