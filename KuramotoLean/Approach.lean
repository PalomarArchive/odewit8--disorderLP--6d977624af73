module

public import KuramotoLean.SchemeBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Approaching the manifold (block E5): steps 2 and 3 of §6

Luçon–Poquet, arXiv:1505.00497, §6 (`sec:approach`), used for Prop. `prop:approach_M`.
We reuse the abstract `Scheme` / `StoppedData` machinery of E1–E2 (`SchemeBounds.lean`).

* **Step 1 (block E6, PDE limit for measure-valued data) is deferred.** Its output is the explicit
  hypothesis `hstep1 : ‖μ(t0) - q_{θ0}‖ ≤ ε₀` (here `t0 = s₁`, and `θ0` is any phase with that
  property; if `dist(μ_{s₁}, M) ≤ ε₀` then such a `θ0` exists).
* **Step 2** (`halving_bound`, `halving_phase`, `approach_step2`): the scheme with `h_{n+1} = h_n/2`,
  `ñ_f = inf {n : h_n ≤ ρ}` (`ρ = N^{-1/2+2ζ}`), `ñ_f = O(log N)` (`nfTilde_le`), and the total phase
  shift `|ψ_0² - θ0| ≤ C ε₀`.
* **Step 3** (`approach_step3`): the scheme on `[s₂, s₃]` with constant `ε = ρ`, giving the phase
  shift `≤ m C ρ`, `m = O(log N)`.

**Paper issues handled.**
1. `‖ν_{1,0}‖ ≤ h_1 = 2ε₀` in the paper needs `‖q_ψ - q_{θ0}‖ ≤ ‖μ - q_{θ0}‖`; in general one only has
   `‖μ - q_{ψ_0¹}‖ ≤ (1 + C_q C_proj) ε₀` (`C_q` the Lipschitz constant of `ψ ↦ q_ψ`). We take
   `h_1 = (1 + C_q C_proj) ε₀`.
2. The halving step needs more than `e^{-γT} ≤ 1/(4 C_L C_P)` plus `Small`: the paper's
   "`≤ 3/(8 C_P) h_n`, `≤ h_n/2` for `ε₀` small" is the extra smallness `HalfSmall`.
3. The bound `|ψ_0 - θ_0| ≤ Cε` for *every* ε forces `s₁ = s₁(ε₀)` (and it depends on `p_0`): `θ_0`
   is fixed by `p_0` but the time at which `‖p_{s₁} - q_{θ_0}‖ ≤ ε₀` holds depends on `ε₀`. Here
   `t0` is that time, supplied by the caller, and `θ0` enters only through `hstep1`, `proj (q θ0) = θ0`.
4. Indexing: the paper's `s₂ = T̃_{ñ_f}` is the end of block `ñ_f`; the bound there is
   `‖ν_{ñ_f+1,0}‖ ≤ h_{ñ_f+1}`, obtained by the recentring step for `n = ñ_f` too.
-/

@[expose] public section

noncomputable section

namespace Kuramoto

open Set

/-! ### The halving sequence and `ñ_f` -/

/-- `h_n = h_1 / 2^{n-1}`. -/
def halve (h1 : ℝ) (n : ℕ) : ℝ := h1 * (1 / 2 : ℝ) ^ (n - 1)

lemma halve_succ (h1 : ℝ) {n : ℕ} (hn : 1 ≤ n) : halve h1 (n + 1) = halve h1 n / 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp [halve, pow_succ]; ring

lemma halve_pos {h1 : ℝ} (h : 0 < h1) (n : ℕ) : 0 < halve h1 n := by
  unfold halve; positivity

lemma halve_le {h1 : ℝ} (h : 0 ≤ h1) {n : ℕ} (hn : 1 ≤ n) : halve h1 n ≤ h1 := by
  unfold halve
  have : (1 / 2 : ℝ) ^ (n - 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  nlinarith

lemma sum_halve_le {h1 : ℝ} (h : 0 ≤ h1) (m : ℕ) :
    ∑ i ∈ Finset.range m, halve h1 (i + 1) ≤ 2 * h1 := by
  have : ∀ m, ∑ i ∈ Finset.range m, halve h1 (i + 1) = 2 * h1 - 2 * halve h1 (m + 1) := by
    intro m
    induction m with
    | zero => simp [halve]
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, halve_succ h1 (by omega : 1 ≤ m + 1)]; ring
  rw [this]; have := halve_pos (lt_of_le_of_lt le_rfl (by linarith : (0:ℝ) < h1 + 1)) 0
  have h2 : 0 ≤ halve h1 (m + 1) := by unfold halve; positivity
  linarith

/-- `ñ_f = inf {n ≥ 1 : h_n ≤ ρ}`. -/
def nfTilde (h1 ρ : ℝ) : ℕ := sInf {n : ℕ | 1 ≤ n ∧ halve h1 n ≤ ρ}

lemma nfTilde_spec {h1 ρ : ℝ} (h : 0 < h1) (hρ : 0 < ρ) :
    1 ≤ nfTilde h1 ρ ∧ halve h1 (nfTilde h1 ρ) ≤ ρ := by
  have hne : {n : ℕ | 1 ≤ n ∧ halve h1 n ≤ ρ}.Nonempty := by
    refine ⟨⌈Real.logb 2 (h1 / ρ)⌉₊ + 1, by omega, ?_⟩
    simp only [halve, Nat.add_sub_cancel]
    have h2 : h1 / ρ ≤ (2 : ℝ) ^ ⌈Real.logb 2 (h1 / ρ)⌉₊ := by
      calc h1 / ρ = (2 : ℝ) ^ (Real.logb 2 (h1 / ρ)) :=
            (Real.rpow_logb (by norm_num) (by norm_num) (by positivity)).symm
        _ ≤ (2 : ℝ) ^ ((⌈Real.logb 2 (h1 / ρ)⌉₊ : ℕ) : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
        _ = _ := Real.rpow_natCast _ _
    rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ hρ] at h2
    linarith
  exact Nat.sInf_mem hne

/-- `ñ_f = O(log N)`: `ñ_f ≤ ⌈log₂ (h_1/ρ)⌉ + 1`; for `ρ = N^{-1/2+2ζ}` this is
`(1/2 - 2ζ) log₂ N + log₂ h_1 + 2`. -/
lemma nfTilde_le {h1 ρ : ℝ} (h : 0 < h1) (hρ : 0 < ρ) :
    nfTilde h1 ρ ≤ ⌈Real.logb 2 (h1 / ρ)⌉₊ + 1 := by
  apply Nat.sInf_le
  refine ⟨by omega, ?_⟩
  simp only [halve, Nat.add_sub_cancel]
  have h2 : h1 / ρ ≤ (2 : ℝ) ^ ⌈Real.logb 2 (h1 / ρ)⌉₊ := by
    calc h1 / ρ = (2 : ℝ) ^ (Real.logb 2 (h1 / ρ)) :=
          (Real.rpow_logb (by norm_num) (by norm_num) (by positivity)).symm
      _ ≤ (2 : ℝ) ^ ((⌈Real.logb 2 (h1 / ρ)⌉₊ : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
      _ = _ := Real.rpow_natCast _ _
  rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  rw [div_le_iff₀ hρ] at h2
  linarith

/-- For `n < ñ_f`, `h_n > ρ` (minimality). -/
lemma lt_halve_of_lt_nfTilde {h1 ρ : ℝ} {n : ℕ} (h1n : 1 ≤ n) (hn : n < nfTilde h1 ρ) :
    ρ < halve h1 n := by
  by_contra hc
  exact Nat.notMem_of_lt_sInf hn ⟨h1n, not_lt.1 hc⟩

/-! ### Extra smallness for halving -/

namespace BlockConsts

/-- The smallness needed to *halve*: `Small`, plus `Q ≤ ε/(8 C_P)` (so that `‖ν_T‖ ≤ 3ε/(8C_P)`),
and `C_rec (3ε/(8C_P) + ε)² ≤ ε/8` (so that `‖ν_{n+1,0}‖ ≤ ε/2`). Both hold for `N` large and
`ε ≤ ε₀` small (the paper's "when `ε₀` is small enough"). -/
structure HalfSmall (K : BlockConsts) (ε η : ℝ) : Prop extends K.Small ε η where
  Q3 : K.Q ε η ≤ ε / (8 * K.CP)
  recentre_half : K.Crec * (3 * ε / (8 * K.CP) + ε) ^ 2 ≤ ε / 8

end BlockConsts

namespace MildBlockOn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : BlockConsts} {η ε θ : ℝ}

/-- End of a full block with `HalfSmall`: `‖ν_T‖ ≤ 3ε/(8 C_P)`. -/
theorem norm_end_le_half (B : MildBlockOn E K η θ) (hθ : θ = K.T) (hs : K.HalfSmall ε η)
    (h0 : ‖B.ν 0‖ ≤ ε) : ‖B.ν K.T‖ ≤ 3 * ε / (8 * K.CP) := by
  have hT : K.T ∈ Icc 0 θ := by
    rw [hθ]; exact ⟨by linarith [K.one_le_T], le_rfl⟩
  have hb := B.norm_le_of_sup hs.η_nonneg hs.ε_pos.le hs.r h0 hT
    (fun s hs' => (B.norm_lt hs.toSmall h0 s ⟨hs'.1, hs'.2.trans hT.2⟩).le)
  have hCL : 0 < K.CL := by linarith [K.one_le_CL]
  have hCP := K.CP_pos
  have h1 : K.CL * Real.exp (-(K.γ * K.T)) ≤ 1 / (4 * K.CP) := by
    have := K.hyp_bound_T
    calc K.CL * Real.exp (-(K.γ * K.T)) ≤ K.CL * (1 / (4 * K.CL * K.CP)) := by gcongr
      _ = 1 / (4 * K.CP) := by field_simp
  have h2 : K.CL * Real.exp (-(K.γ * K.T)) * ε ≤ ε / (4 * K.CP) := by
    have := hs.ε_pos
    calc _ ≤ 1 / (4 * K.CP) * ε := by gcongr
      _ = _ := by ring
  have := hs.Q3
  have : ε / (4 * K.CP) + ε / (8 * K.CP) = 3 * ε / (8 * K.CP) := by field_simp; ring
  linarith

end MildBlockOn

/-! ### Step 2: the halving scheme -/

namespace Scheme

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Scheme E}

lemma one_le_nτ (S : Scheme E) : 1 ≤ S.nτ := by
  unfold Scheme.nτ
  split_ifs with h
  · simpa [Scheme.nτ, h] using (nτ_spec S h).1.1
  · omega

/-- **Step 2 of §6** (halving), pathwise. With `h_n = halve h1 n`, hypotheses:
`hs`: `HalfSmall (h_n) η` for `1 ≤ n ≤ ñ_f` (`N` large, `ε₀` small; `η = N^{-1/2+ζ}`);
`hσ`: `2 C_L h_1 ≤ σ`; `h0`: `‖ν_{1,0}‖ ≤ h_1` (output of step 1, see `start_of_step1`);
`Dt`: stopped mild equations and bounds on `A~^N`; `hrec`: the recentring step
`‖ν_{n+1,0}‖ ≤ C_P‖ν_{n,T}‖ + C_rec(‖ν_{n,T}‖+‖ν_{n,0}‖)²` for `n ≤ n_f`, `n+1 ≤ n_τ`.
Conclusion: no stopping, `‖ν_{n,0}‖ ≤ h_n` for `1 ≤ n ≤ n_f + 1`, and for `n ≤ n_f`,
`‖ν_{n,t}‖ < 2C_L h_n` on `[0,T]` and `‖ν_{n,T}‖ ≤ 3h_n/(8C_P)`. -/
theorem halving_bound {K : BlockConsts} {η h1 : ℝ} (h1pos : 0 < h1)
    (hs : ∀ n, 1 ≤ n → n ≤ S.nf → K.HalfSmall (halve h1 n) η)
    (hσ : 2 * K.CL * h1 ≤ S.σ) (hnf : 1 ≤ S.nf) (h0 : ‖S.nu 1 0‖ ≤ h1)
    (Dt : StoppedData S K η)
    (hrec : ∀ n, 1 ≤ n → n + 1 ≤ S.nτ → n ≤ S.nf → ‖S.nu (n + 1) 0‖ ≤
      K.CP * ‖S.nu n S.T‖ + K.Crec * (‖S.nu n S.T‖ + ‖S.nu n 0‖) ^ 2) :
    S.nτ = S.nf + 1 ∧ ∀ n, 1 ≤ n → n ≤ S.nf + 1 → ‖S.nu n 0‖ ≤ halve h1 n ∧
      (n ≤ S.nf → (∀ t ∈ Icc (0 : ℝ) S.T, ‖S.nu n t‖ < 2 * K.CL * halve h1 n) ∧
        ‖S.nu n S.T‖ ≤ 3 * halve h1 n / (8 * K.CP)) := by
  have hCP := K.CP_pos
  have hCL1 := K.one_le_CL
  have start : ∀ n, 1 ≤ n → n ≤ S.nτ → n ≤ S.nf + 1 → ‖S.nu n 0‖ ≤ halve h1 n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => intro _ _; simpa [halve] using h0
    | succ n hn ih =>
      intro h1' h2
      have h0n := ih (by omega) (by omega)
      have hnτ : n < S.nτ := by omega
      have hnf' : n ≤ S.nf := by omega
      let B := Dt.block hn hnf'
      have hθ : S.tauN n = K.T := by simp [tauN, hnτ, Dt.hT]
      have hend0 := MildBlockOn.norm_end_le_half B hθ (hs n hn hnf') h0n
      have hend : ‖S.nu n S.T‖ ≤ 3 * halve h1 n / (8 * K.CP) := by
        have := hend0; rw [Dt.hT] at this; exact this
      have hr := hrec n hn h1' hnf'
      have hb0 := norm_nonneg (S.nu n S.T)
      have hq := (hs n hn hnf').recentre_half
      have hCrec := K.Crec_nonneg
      have hsq : K.Crec * (‖S.nu n S.T‖ + ‖S.nu n 0‖) ^ 2 ≤
          K.Crec * (3 * halve h1 n / (8 * K.CP) + halve h1 n) ^ 2 := by
        gcongr
      have hP : K.CP * (3 * halve h1 n / (8 * K.CP)) = 3 * halve h1 n / 8 := by
        field_simp
      have hP' : K.CP * ‖S.nu n S.T‖ ≤ K.CP * (3 * halve h1 n / (8 * K.CP)) := by
        gcongr
      rw [halve_succ h1 hn]
      linarith
  have hno : S.nτ = S.nf + 1 := by
    by_contra hne
    have hex : ∃ n, S.BlockBad n := by
      by_contra hx; exact hne (nτ_noStop S hx)
    obtain ⟨h1', h2⟩ := nτ_pos_le S hex
    have h0n := start S.nτ h1' le_rfl (by omega)
    let B := Dt.block h1' h2
    obtain ⟨hτ0, hτb, -⟩ := τ_spec S hex
    have ht : S.tauN S.nτ = S.τ := by simp [tauN]
    have hlt := MildBlockOn.norm_lt B (hs _ h1' h2).toSmall h0n S.τ ⟨hτ0.1, ht.ge⟩
    have e := norm_nu_tau (S := S) (h := hex)
    have : S.σ ≤ ‖S.nu S.nτ S.τ‖ := by rw [e]; exact hτb
    have hle : 2 * K.CL * halve h1 S.nτ ≤ S.σ := by
      have := halve_le h1pos.le h1'
      nlinarith
    exact absurd (lt_of_lt_of_le hlt hle) (not_lt.2 this)
  refine ⟨hno, fun n h1' h2 => ⟨start n h1' (by omega) h2, fun hn => ?_⟩⟩
  let B := Dt.block h1' hn
  have hnτ : n < S.nτ := by omega
  have hθ : S.tauN n = S.T := by simp [tauN, hnτ]
  have h0n := start n h1' (by omega) h2
  refine ⟨fun t ht => ?_, ?_⟩
  · exact MildBlockOn.norm_lt B (hs n h1' hn).toSmall h0n t (by rw [hθ]; exact ht)
  · have := MildBlockOn.norm_end_le_half B (by rw [hθ, ← Dt.hT]) (hs n h1' hn) h0n
    rwa [← Dt.hT]

/-- **Total phase shift of step 2**: for `m ≤ n_f`, `|ψ_m - ψ_0| ≤ C_proj (1 + 3/(8C_P)) · 2h_1`.
(`psi_jump_le` on each block, and the geometric sum `∑ h_n ≤ 2h_1`.) Same hypotheses as
`halving_bound`. -/
theorem halving_phase {K : BlockConsts} {η h1 : ℝ} (h1pos : 0 < h1)
    (hs : ∀ n, 1 ≤ n → n ≤ S.nf → K.HalfSmall (halve h1 n) η)
    (hσ : 2 * K.CL * h1 ≤ S.σ) (hnf : 1 ≤ S.nf) (h0 : ‖S.nu 1 0‖ ≤ h1)
    (Dt : StoppedData S K η)
    (hrec : ∀ n, 1 ≤ n → n + 1 ≤ S.nτ → n ≤ S.nf → ‖S.nu (n + 1) 0‖ ≤
      K.CP * ‖S.nu n S.T‖ + K.Crec * (‖S.nu n S.T‖ + ‖S.nu n 0‖) ^ 2) :
    ∀ m, m ≤ S.nf →
      |S.psi m - S.psi 0| ≤ S.Cproj * (1 + 3 / (8 * K.CP)) * (2 * h1) := by
  obtain ⟨hno, hb⟩ := halving_bound h1pos hs hσ hnf h0 Dt hrec
  have hCP := K.CP_pos
  have hCL1 := K.one_le_CL
  have hCproj := S.Cproj_nonneg
  have hσ1 : h1 ≤ S.σ := by nlinarith
  have claim : ∀ m, m ≤ S.nf → |S.psi m - S.psi 0| ≤
      S.Cproj * (1 + 3 / (8 * K.CP)) * ∑ i ∈ Finset.range m, halve h1 (i + 1) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have h1' : 1 ≤ m + 1 := by omega
      obtain ⟨h0b, htb, hTb⟩ : ‖S.nu (m + 1) 0‖ ≤ halve h1 (m + 1) ∧
          (∀ t ∈ Icc (0 : ℝ) S.T, ‖S.nu (m + 1) t‖ < 2 * K.CL * halve h1 (m + 1)) ∧
          ‖S.nu (m + 1) S.T‖ ≤ 3 * halve h1 (m + 1) / (8 * K.CP) := by
        have := hb (m + 1) h1' (by omega)
        exact ⟨this.1, (this.2 hm).1, (this.2 hm).2⟩
      have hh := halve_le h1pos.le h1'
      have hhp := halve_pos h1pos (m + 1)
      have hTm : ‖S.nu (m + 1) S.T‖ ≤ S.σ := by
        have := htb S.T ⟨S.T_pos.le, le_rfl⟩
        have : 2 * K.CL * halve h1 (m + 1) ≤ S.σ := by nlinarith
        linarith
      have hj := psi_jump_le S (n := m + 1) h1' (by omega) (h0b.trans (hh.trans hσ1)) hTm
      simp only [Nat.add_sub_cancel] at hj
      have h3 : ‖S.nu (m + 1) S.T‖ + ‖S.nu (m + 1) 0‖ ≤
          (1 + 3 / (8 * K.CP)) * halve h1 (m + 1) := by
        have : 3 * halve h1 (m + 1) / (8 * K.CP) = 3 / (8 * K.CP) * halve h1 (m + 1) := by ring
        nlinarith
      have h4 : |S.psi (m + 1) - S.psi m| ≤
          S.Cproj * (1 + 3 / (8 * K.CP)) * halve h1 (m + 1) := by
        refine hj.trans ?_
        rw [mul_assoc]; gcongr
      rw [Finset.sum_range_succ, mul_add]
      have := ih (by omega)
      calc |S.psi (m + 1) - S.psi 0| = |(S.psi (m + 1) - S.psi m) + (S.psi m - S.psi 0)| := by
            ring_nf
        _ ≤ _ := (abs_add_le _ _).trans (by linarith)
  intro m hm
  refine (claim m hm).trans ?_
  have : 0 ≤ S.Cproj * (1 + 3 / (8 * K.CP)) := by positivity
  exact mul_le_mul_of_nonneg_left (sum_halve_le h1pos.le m) this

/-- **Step 1 → step 2** (the deferred step 1 enters only here): if `‖μ(t0) - q_{θ0}‖ ≤ ε₀ ≤ σ`,
`proj (q θ0) = θ0` and `ψ ↦ q_ψ` is `C_q`-Lipschitz, then `|ψ_0 - θ0| ≤ C_proj ε₀` and
`‖ν_{1,0}‖ ≤ (1 + C_q C_proj) ε₀`. (Here `t0 = s₁`.) -/
theorem start_of_step1 {Cq ε0 θ0 : ℝ} (hCq : 0 ≤ Cq)
    (hq : ∀ ψ ψ', ‖S.q ψ - S.q ψ'‖ ≤ Cq * |ψ - ψ'|) (ha0 : S.a0 = θ0) (hproj : S.proj θ0 (S.q θ0) = θ0)
    (hε0 : ε0 ≤ S.σ) (hstep1 : ‖S.μ S.t0 - S.q θ0‖ ≤ ε0) :
    |S.psi 0 - θ0| ≤ S.Cproj * ε0 ∧ ‖S.nu 1 0‖ ≤ (1 + Cq * S.Cproj) * ε0 := by
  have hn1 := one_le_nτ S
  have hpsi : S.psi 0 = S.proj θ0 (S.μ S.t0) := by
    have := psi_pred_eq S (n := 1) le_rfl hn1
    simp only [Nat.sub_self] at this
    rw [this, gam_zero, ha0]
  have hlip := S.proj_lip θ0 (S.μ S.t0) (S.q θ0) (hstep1.trans hε0) (by simpa using S.σ_pos.le)
  rw [hproj] at hlip
  have h1 : |S.psi 0 - θ0| ≤ S.Cproj * ε0 := by
    rw [hpsi]
    exact hlip.trans (mul_le_mul_of_nonneg_left hstep1 S.Cproj_nonneg)
  refine ⟨h1, ?_⟩
  have e : S.nu 1 0 = S.μ S.t0 - S.q (S.psi 0) := by
    have := nu_zero S 1
    rw [min_eq_left hn1] at this
    simpa [Tn_zero] using this
  rw [e]
  calc ‖S.μ S.t0 - S.q (S.psi 0)‖ = ‖(S.μ S.t0 - S.q θ0) + (S.q θ0 - S.q (S.psi 0))‖ := by
        congr 1; abel
    _ ≤ ‖S.μ S.t0 - S.q θ0‖ + ‖S.q θ0 - S.q (S.psi 0)‖ := norm_add_le _ _
    _ ≤ ε0 + Cq * (S.Cproj * ε0) := by
        have := hq θ0 (S.psi 0)
        have h2 : Cq * |θ0 - S.psi 0| ≤ Cq * (S.Cproj * ε0) := by
          rw [abs_sub_comm]; exact mul_le_mul_of_nonneg_left h1 hCq
        linarith
    _ = _ := by ring

/-- **Step 2 of §6, final statement.** Assume the hypotheses of `halving_bound` with
`h_1 = (1 + C_q C_proj) ε₀`, where `h0` is replaced by the step-1 output `hstep1`, and moreover
`h_{ñ_f} ≤ ρ` for `n_f = ñ_f` (i.e. `n_f = nfTilde h1 ρ`, `ρ = N^{-1/2+2ζ}`). Then, with
`s₂ = T_{n_f} = s₁ + n_f T` and `ψ_0² = ψ_{n_f} = proj μ(s₂)`:
* no stopping;
* `‖μ(s₂) - q_{ψ_0²}‖ ≤ ρ/2`;
* `|ψ_0² - θ0| ≤ C_proj ε₀ + C_proj(1 + 3/(8C_P)) · 2h_1 ≤ C' ε₀`. -/
theorem approach_step2 {K : BlockConsts} {η ε0 θ0 Cq ρ : ℝ} (hε0 : 0 < ε0) (hCq : 0 ≤ Cq)
    (hq : ∀ ψ ψ', ‖S.q ψ - S.q ψ'‖ ≤ Cq * |ψ - ψ'|) (ha0 : S.a0 = θ0) (hproj : S.proj θ0 (S.q θ0) = θ0)
    (hs : ∀ n, 1 ≤ n → n ≤ S.nf → K.HalfSmall (halve ((1 + Cq * S.Cproj) * ε0) n) η)
    (hσ : 2 * K.CL * ((1 + Cq * S.Cproj) * ε0) ≤ S.σ) (hnf : 1 ≤ S.nf)
    (hstep1 : ‖S.μ S.t0 - S.q θ0‖ ≤ ε0)
    (hρ : halve ((1 + Cq * S.Cproj) * ε0) S.nf ≤ ρ)
    (Dt : StoppedData S K η)
    (hrec : ∀ n, 1 ≤ n → n + 1 ≤ S.nτ → n ≤ S.nf → ‖S.nu (n + 1) 0‖ ≤
      K.CP * ‖S.nu n S.T‖ + K.Crec * (‖S.nu n S.T‖ + ‖S.nu n 0‖) ^ 2) :
    S.nτ = S.nf + 1 ∧ ‖S.μ (S.Tn S.nf) - S.q (S.psi S.nf)‖ ≤ ρ / 2 ∧
      |S.psi S.nf - θ0| ≤ S.Cproj * ε0 +
        S.Cproj * (1 + 3 / (8 * K.CP)) * (2 * ((1 + Cq * S.Cproj) * ε0)) := by
  have hCL1 := K.one_le_CL
  have hCproj := S.Cproj_nonneg
  have h1pos : 0 < (1 + Cq * S.Cproj) * ε0 := by positivity
  have hσε : ε0 ≤ S.σ := by
    have : ε0 ≤ (1 + Cq * S.Cproj) * ε0 := by nlinarith [mul_nonneg hCq hCproj]
    nlinarith
  obtain ⟨hpsi0, h0⟩ := start_of_step1 hCq hq ha0 hproj hσε hstep1
  obtain ⟨hno, hb⟩ := halving_bound h1pos hs hσ hnf h0 Dt hrec
  have hph := halving_phase h1pos hs hσ hnf h0 Dt hrec S.nf le_rfl
  refine ⟨hno, ?_, ?_⟩
  · have h1 := (hb (S.nf + 1) (by omega) le_rfl).1
    have e : S.nu (S.nf + 1) 0 = S.μ (S.Tn S.nf) - S.q (S.psi S.nf) := by
      have := nu_zero S (S.nf + 1)
      rw [hno, min_self] at this
      simpa using this
    rw [e, halve_succ _ hnf] at h1
    linarith
  · have : |S.psi S.nf - θ0| ≤ |S.psi S.nf - S.psi 0| + |S.psi 0 - θ0| := by
      calc _ = |(S.psi S.nf - S.psi 0) + (S.psi 0 - θ0)| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    linarith

/-! ### Step 3: constant-`ε` scheme from `s₂` on -/

/-- **Step 3 of §6**: on `[s₂, s₃]` apply Prop. 5.1 (`scheme_bound`) with `ε = ρ = N^{-1/2+2ζ}`,
starting from `‖ν_{1,0}‖ ≤ ρ` (the output of step 2, with `t0 = s₂`). Conclusion: no stopping and
the phase shift over `m ≤ n_f` blocks is `|ψ_m - ψ_0| ≤ m C_proj (1 + 1/(2C_P)) ρ`; with
`m = n_f = O(log N)` blocks and `ρ = N^{-1/2+2ζ}` this is `O(N^{-1/2+2ζ} log N)`. -/
theorem approach_step3 {K : BlockConsts} {η ε : ℝ} (hs : K.Small ε η)
    (hσ : 2 * K.CL * ε ≤ S.σ) (hnf : 1 ≤ S.nf) (h0 : ‖S.nu 1 0‖ ≤ ε)
    (Dt : StoppedData S K η)
    (hrec : ∀ n, 1 ≤ n → n + 1 ≤ S.nτ → n + 1 ≤ S.nf → ‖S.nu (n + 1) 0‖ ≤
      K.CP * ‖S.nu n S.T‖ + K.Crec * (‖S.nu n S.T‖ + ‖S.nu n 0‖) ^ 2) :
    S.nτ = S.nf + 1 ∧ ∀ m, m ≤ S.nf →
      |S.psi m - S.psi 0| ≤ m * (S.Cproj * (1 + 1 / (2 * K.CP)) * ε) := by
  obtain ⟨hno, hb⟩ := scheme_bound hs hσ hnf h0 Dt hrec
  have hCP := K.CP_pos
  have hCL1 := K.one_le_CL
  have hCproj := S.Cproj_nonneg
  have hε := hs.ε_pos
  have hσ1 : ε ≤ S.σ := by nlinarith
  refine ⟨hno, ?_⟩
  intro m
  induction m with
  | zero => intro _; simp
  | succ m ih =>
    intro hm
    have h1' : 1 ≤ m + 1 := by omega
    obtain ⟨h0b, htb⟩ := hb (m + 1) h1' hm
    have hnτ : m + 1 < S.nτ := by omega
    let B := Dt.block h1' hm
    have hθ : S.tauN (m + 1) = K.T := by simp [tauN, hnτ, Dt.hT]
    have hend := MildBlockOn.norm_end_le B hθ hs h0b
    have hTm : ‖S.nu (m + 1) S.T‖ ≤ S.σ := by
      have := htb S.T ⟨S.T_pos.le, le_rfl⟩
      linarith
    have hj := psi_jump_le S (n := m + 1) h1' (by omega) (h0b.trans hσ1) hTm
    simp only [Nat.add_sub_cancel] at hj
    have h3 : ‖S.nu (m + 1) S.T‖ + ‖S.nu (m + 1) 0‖ ≤ (1 + 1 / (2 * K.CP)) * ε := by
      have e : ε / (2 * K.CP) = 1 / (2 * K.CP) * ε := by ring
      have hend' : ‖S.nu (m + 1) S.T‖ ≤ ε / (2 * K.CP) := by
        have := hend; rw [← Dt.hT]; exact this
      nlinarith
    have h4 : |S.psi (m + 1) - S.psi m| ≤ S.Cproj * (1 + 1 / (2 * K.CP)) * ε := by
      refine hj.trans ?_
      rw [mul_assoc]; gcongr
    have := ih (by omega)
    calc |S.psi (m + 1) - S.psi 0| = |(S.psi (m + 1) - S.psi m) + (S.psi m - S.psi 0)| := by
          ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (by push_cast; nlinarith)

end Scheme

end Kuramoto
