module

public import KuramotoLean.Scheme

/-!
# Prop. 5.1 for the whole scheme and the phase expansion of Prop. 5.2 (blocks E2, E3)

Luçon–Poquet, arXiv:1505.00497, §5: `prop:bound_nu` (Prop. 5.1) and `prop:expansion_psi`
(Prop. 5.2). Everything is pathwise: the probabilistic events `Ω₁^N = A^N ∩ B^N` and `Ω₂^N` only
enter through hypotheses that hold on the event.

## E2
* `MildBlockOn`: a variant of `MildBlock` on `[0, θ]`, `θ ≤ T`, for the stopped block `n_τ`
  (where the mild equation holds with `t ∧ τ^n`, i.e. only for `t ≤ τ`). The bootstrap only
  needs `t ≤ θ`, so `norm_le_of_sup`, `norm_lt`, `norm_end_le` carry over verbatim.
* `StoppedData`: the per-block mild equations `eq:mild_nu_n` (stopped form) and the bounds
  (2.16), (2.17), `eq:bound_D`, `eq:bound_R_psi_n`, `eq:AN`.
* `Scheme.scheme_bound`: `n_τ = n_f + 1` (the stopping never happens) and
  `sup_{n,t} ‖ν_{n,t}‖ < 2 C_L N^{-1/2+2ζ}`.

## E3
* `FirstOrder`: `lem:first order projM`.
* `Scheme.phase_increment`: `ψ_n - ψ_{n-1} = p_{ψ_{n-1}}(ν_{n,T}) + O(‖ν_{n,T}‖²)`.
* `Scheme.phase_sum`: the telescoping step, with the decomposition `decom ppsinu` and the Doob
  bound `eq:bound proba Omega 2` as hypotheses.
* `phase_linear`: from the number of blocks to the linear drift `b(ξ_N) s`.
-/

@[expose] public section

noncomputable section

namespace Kuramoto

open Set

/-! ### The stopped block: `MildBlock` on `[0, θ]` -/

/-- Variant of `MildBlock` on `[0,θ]`, `0 ≤ θ ≤ T`: the mild equation, the continuity and the
noise bound are only required for `t ≤ θ` (the linear/`D`/`R` bounds are as before). -/
structure MildBlockOn (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : BlockConsts) (η θ : ℝ) where
  ν : ℝ → E
  S0 : ℝ → E → E
  U : ℝ → E → E
  W : ℝ → E → E
  D : E
  R : E → E
  Z : ℝ → E
  θ_nonneg : 0 ≤ θ
  θ_le : θ ≤ K.T
  cont : ContinuousOn ν (Icc 0 θ)
  mild : ∀ t ∈ Icc 0 θ, ν t =
    S0 t (ν 0) + (∫ s in (0:ℝ)..t, U (t - s) D) - (∫ s in (0:ℝ)..t, W (t - s) (R (ν s))) + Z t
  hS0 : ∀ t ∈ Icc 0 K.T, ‖S0 t (ν 0)‖ ≤ K.CL * Real.exp (-(K.γ * t)) * ‖ν 0‖
  hU : ∀ τ ∈ Icc 0 K.T, ∀ u, ‖U τ u‖ ≤ 2 * K.CL * ‖u‖
  hW : ∀ τ ∈ Ioc 0 K.T, ∀ u, ‖W τ u‖ ≤ K.CL * (1 + τ ^ (-(1/2:ℝ))) * ‖u‖
  hD : ‖D‖ ≤ K.CD * η
  hR : ∀ u, ‖u‖ ≤ K.r0 → ‖R u‖ ≤ K.CR * (‖u‖ ^ 2 + η * ‖u‖)
  hZ : ∀ t ∈ Icc 0 θ, ‖Z t‖ ≤ Real.sqrt K.T * η

namespace MildBlockOn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : BlockConsts} {η ε θ : ℝ}

/-- `eq:est_nu_nt` on `[0,θ]` (same proof as `MildBlock.norm_le_of_sup`). -/
lemma norm_le_of_sup (B : MildBlockOn E K η θ) (hη : 0 ≤ η) (hε : 0 ≤ ε)
    (hr : 2 * K.CL * ε ≤ K.r0) (h0 : ‖B.ν 0‖ ≤ ε) {t : ℝ} (ht : t ∈ Icc 0 θ)
    (hsup : ∀ s ∈ Icc 0 t, ‖B.ν s‖ ≤ 2 * K.CL * ε) :
    ‖B.ν t‖ ≤ K.CL * Real.exp (-(K.γ * t)) * ε + K.Q ε η := by
  have ht' : t ∈ Icc 0 K.T := ⟨ht.1, ht.2.trans B.θ_le⟩
  have hCL : 0 < K.CL := by linarith [K.one_le_CL]
  have hT0 : 0 ≤ K.T := by linarith [K.one_le_T]
  set ρ := K.CR * ((2 * K.CL * ε) ^ 2 + η * (2 * K.CL * ε)) with hρ
  have hρ0 : 0 ≤ ρ := by have := K.CR_nonneg; positivity
  have hRb : ∀ s ∈ Ioc 0 t, ‖B.R (B.ν s)‖ ≤ ρ := by
    intro s hs
    have hs' : ‖B.ν s‖ ≤ 2 * K.CL * ε := hsup s ⟨hs.1.le, hs.2⟩
    refine (B.hR _ (hs'.trans hr)).trans ?_
    have := K.CR_nonneg
    have h1 := norm_nonneg (B.ν s)
    rw [hρ]
    gcongr
  have h1 : ‖B.S0 t (B.ν 0)‖ ≤ K.CL * Real.exp (-(K.γ * t)) * ε :=
    (B.hS0 t ht').trans (by gcongr)
  have h2 := norm_integral_forcing_le B.U (CL := K.CL) ht.1 B.D (fun τ hτ => B.hU τ
    ⟨hτ.1, hτ.2.trans ht'.2⟩ _)
  have h3 := norm_integral_smoothing_le B.W (CL := K.CL) hCL.le ht.1
    (fun τ hτ u => B.hW τ ⟨hτ.1, hτ.2.trans ht'.2⟩ u) (fun s => B.R (B.ν s)) hRb
  have h4 := B.hZ t ht
  have hsq : Real.sqrt t ≤ Real.sqrt K.T := Real.sqrt_le_sqrt ht'.2
  have hD := B.hD
  have hcd := K.CD_nonneg
  rw [B.mild t ht]
  have key := norm_add4_le (B.S0 t (B.ν 0)) (∫ s in (0:ℝ)..t, B.U (t - s) B.D)
    (∫ s in (0:ℝ)..t, B.W (t - s) (B.R (B.ν s))) (B.Z t)
  have e2 : 2 * K.CL * ‖B.D‖ * t ≤ (2 * K.T * K.CL * K.CD) * η := by
    calc 2 * K.CL * ‖B.D‖ * t ≤ 2 * K.CL * (K.CD * η) * K.T := by
          have := K.CD_nonneg
          exact mul_le_mul (mul_le_mul_of_nonneg_left B.hD (by positivity)) ht'.2 ht.1
            (by positivity)
      _ = _ := by ring
  have e3 : K.CL * (t + 2 * Real.sqrt t) * ρ ≤ K.CL * (K.T + 2 * Real.sqrt K.T) * ρ := by
    gcongr; exact ht'.2
  simp only [BlockConsts.Q]
  rw [← hρ]
  linarith

/-- The `t*` bootstrap on `[0,θ]`: `‖ν_t‖ < 2 C_L ε` for `t ≤ θ`. -/
theorem norm_lt (B : MildBlockOn E K η θ) (hs : K.Small ε η) (h0 : ‖B.ν 0‖ ≤ ε) :
    ∀ t ∈ Icc 0 θ, ‖B.ν t‖ < 2 * K.CL * ε := by
  have hCL := K.one_le_CL
  refine bootstrap (f := fun t => ‖B.ν t‖) (T := θ) (B.cont.norm) ?_ ?_
  · have := hs.ε_pos
    calc ‖B.ν 0‖ ≤ ε := h0
      _ < 2 * K.CL * ε := by nlinarith
  · intro t ht hsup
    have hb := B.norm_le_of_sup hs.η_nonneg hs.ε_pos.le hs.r h0 ht hsup
    have hexp : Real.exp (-(K.γ * t)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have := K.γ_nonneg; have := ht.1
      nlinarith
    have := hs.Q1
    have := hs.ε_pos
    have h2 : K.CL * Real.exp (-(K.γ * t)) * ε ≤ K.CL * ε := by
      have : 0 ≤ K.CL * ε := by positivity
      calc _ ≤ K.CL * 1 * ε := by gcongr
        _ = _ := by ring
    show ‖B.ν t‖ < _
    nlinarith

/-- End of a full block (`θ = T`): `‖ν_T‖ ≤ ε/(2 C_P)`. -/
theorem norm_end_le (B : MildBlockOn E K η θ) (hθ : θ = K.T) (hs : K.Small ε η)
    (h0 : ‖B.ν 0‖ ≤ ε) : ‖B.ν K.T‖ ≤ ε / (2 * K.CP) := by
  have hT : K.T ∈ Icc 0 θ := by
    rw [hθ]; exact ⟨by linarith [K.one_le_T], le_rfl⟩
  have hb := B.norm_le_of_sup hs.η_nonneg hs.ε_pos.le hs.r h0 hT
    (fun s hs' => (B.norm_lt hs h0 s ⟨hs'.1, hs'.2.trans hT.2⟩).le)
  have hCL : 0 < K.CL := by linarith [K.one_le_CL]
  have h1 : K.CL * Real.exp (-(K.γ * K.T)) ≤ 1 / (4 * K.CP) := by
    have := K.hyp_bound_T
    have := K.CP_pos
    calc K.CL * Real.exp (-(K.γ * K.T)) ≤ K.CL * (1 / (4 * K.CL * K.CP)) := by gcongr
      _ = 1 / (4 * K.CP) := by field_simp
  have h2 : K.CL * Real.exp (-(K.γ * K.T)) * ε ≤ ε / (4 * K.CP) := by
    have := hs.ε_pos
    calc _ ≤ 1 / (4 * K.CP) * ε := by gcongr
      _ = _ := by ring
  have := hs.Q2
  have : ε / (4 * K.CP) + ε / (4 * K.CP) = ε / (2 * K.CP) := by
    have := K.CP_pos; field_simp; ring
  linarith

end MildBlockOn

/-- The re-centring step of Prop. 5.1 (arithmetic): `‖ν_{n+1,0}‖ ≤ ε`. -/
lemma recentre_step {K : BlockConsts} {η ε a b c : ℝ} (hs : K.Small ε η) (ha : a ≤ ε)
    (hb : 0 ≤ a) (hb' : b ≤ ε / (2 * K.CP)) (hb0 : 0 ≤ b)
    (hrec : c ≤ K.CP * b + K.Crec * (b + a) ^ 2) : c ≤ ε := by
  have hCP := K.CP_pos
  have hc := K.Crec_nonneg
  have hsq : K.Crec * (b + a) ^ 2 ≤ K.Crec * (ε / (2 * K.CP) + ε) ^ 2 := by gcongr
  have := hs.recentre
  have hP : K.CP * (ε / (2 * K.CP)) = ε / 2 := by field_simp
  have hP' : K.CP * b ≤ K.CP * (ε / (2 * K.CP)) := by gcongr
  have e : K.Crec * (ε / (2 * K.CP) + ε) ^ 2 = K.Crec * (ε + ε / (2 * K.CP)) ^ 2 := by ring
  linarith

/-! ### E2: the whole scheme -/

namespace Scheme

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (S : Scheme E)

/-- The per-block data and hypotheses of Prop. 5.1, valid pathwise on `Ω₁^N = A^N ∩ B^N`
(`η = N^{-1/2+ζ}`):
* `mild`: the stopped mild equation `eq:mild_nu_n`;
* `hS0`, `hU`: (2.16) (`ineq:L 1`); `hW`: (2.17) (`ineq:L 2`);
* `hD`: `eq:bound_D`; `hR`: `eq:R` / `eq:bound_R_psi_n`;
* `hZ`: the noise bound of the event `A^N` (`eq:AN`), for the stopped noise `Z_{n,t∧τ^n}`. -/
structure StoppedData (K : BlockConsts) (η : ℝ) where
  S0 : ℕ → ℝ → E → E
  U : ℕ → ℝ → E → E
  W : ℕ → ℝ → E → E
  D : ℕ → E
  R : ℕ → E → E
  Z : ℕ → ℝ → E
  hT : K.T = S.T
  mild : ∀ n, 1 ≤ n → n ≤ S.nf → S.MildStopped n (S0 n) (U n) (W n) (D n) (R n) (Z n)
  hS0 : ∀ n, 1 ≤ n → n ≤ S.nf → ∀ t ∈ Icc 0 K.T,
    ‖S0 n t (S.nu n 0)‖ ≤ K.CL * Real.exp (-(K.γ * t)) * ‖S.nu n 0‖
  hU : ∀ n, 1 ≤ n → n ≤ S.nf → ∀ τ ∈ Icc 0 K.T, ∀ u, ‖U n τ u‖ ≤ 2 * K.CL * ‖u‖
  hW : ∀ n, 1 ≤ n → n ≤ S.nf → ∀ τ ∈ Ioc 0 K.T, ∀ u,
    ‖W n τ u‖ ≤ K.CL * (1 + τ ^ (-(1/2:ℝ))) * ‖u‖
  hD : ∀ n, 1 ≤ n → n ≤ S.nf → ‖D n‖ ≤ K.CD * η
  hR : ∀ n, 1 ≤ n → n ≤ S.nf → ∀ u, ‖u‖ ≤ K.r0 → ‖R n u‖ ≤ K.CR * (‖u‖ ^ 2 + η * ‖u‖)
  hZ : ∀ n, 1 ≤ n → n ≤ S.nf → ∀ t ∈ Icc 0 K.T, ‖Z n t‖ ≤ Real.sqrt K.T * η

variable {S}

/-- The stopped mild equation holds in unstopped form on `[0, τ^n]`. -/
lemma mild_of_stopped_on {n : ℕ} {S0 U W : ℝ → E → E} {D : E} {R : E → E} {Z : ℝ → E}
    (h : S.MildStopped n S0 U W D R Z) :
    ∀ t ∈ Icc (0 : ℝ) (S.tauN n), S.nu n t =
      S0 t (S.nu n 0) + (∫ s in (0 : ℝ)..t, U (t - s) D)
        - (∫ s in (0 : ℝ)..t, W (t - s) (R (S.nu n s))) + Z t := by
  intro t ht
  have := h t ⟨ht.1, ht.2.trans (tauN_le S n)⟩
  rwa [min_eq_left ht.2] at this

/-- The block `n` of the scheme as a `MildBlockOn` on `[0, τ^n]`. -/
def StoppedData.block {K : BlockConsts} {η : ℝ} (Dt : StoppedData S K η) {n : ℕ} (h1 : 1 ≤ n)
    (hn : n ≤ S.nf) : MildBlockOn E K η (S.tauN n) where
  ν := S.nu n
  S0 := Dt.S0 n
  U := Dt.U n
  W := Dt.W n
  D := Dt.D n
  R := Dt.R n
  Z := Dt.Z n
  θ_nonneg := tauN_nonneg S n
  θ_le := Dt.hT ▸ tauN_le S n
  cont := (continuous_nu S n).continuousOn
  mild := mild_of_stopped_on (Dt.mild n h1 hn)
  hS0 := Dt.hS0 n h1 hn
  hU := Dt.hU n h1 hn
  hW := Dt.hW n h1 hn
  hD := Dt.hD n h1 hn
  hR := Dt.hR n h1 hn
  hZ := fun t ht => Dt.hZ n h1 hn t ⟨ht.1, ht.2.trans (Dt.hT ▸ tauN_le S n)⟩

lemma norm_nu_tau {h : ∃ n, S.BlockBad n} :
    ‖S.nu S.nτ S.τ‖ = S.dev S.nτ S.τ := by
  have h1 : 1 ≤ S.nτ := (nτ_pos_le S h).1
  have ht : S.tauN S.nτ = S.τ := by simp [tauN]
  unfold Scheme.nu Scheme.dev
  rw [min_self, psi_pred_eq S h1 le_rfl, ht, min_self]

/-- **Prop. 5.1 (`prop:bound_nu`) for the whole scheme**, pathwise on the event where the
hypotheses hold.

Hypotheses: `hs` ("`N` large", `eventually_small`); `hσ`: `2 C_L N^{-1/2+2ζ} ≤ σ` (true for `N`
large since `σ` is fixed); `h0`: `‖ν_{1,0}‖ ≤ N^{-1/2+2ζ}` (event `B^N`); `Dt`: the stopped mild
equations and bounds (event `A^N`); `hrec`: the re-centring step `decomp_nu0` +
`eq:bound_delta_psi` (smoothness of `proj_M`, `ψ ↦ P^s_ψ`, `lem:existence projM`), whenever
`n+1 ≤ n_τ`. Conclusion: no stopping (`n_τ = n_f + 1`) and the uniform bound. -/
theorem scheme_bound {K : BlockConsts} {η ε : ℝ} (hs : K.Small ε η)
    (hσ : 2 * K.CL * ε ≤ S.σ) (hnf : 1 ≤ S.nf) (h0 : ‖S.nu 1 0‖ ≤ ε)
    (Dt : StoppedData S K η)
    (hrec : ∀ n, 1 ≤ n → n + 1 ≤ S.nτ → n + 1 ≤ S.nf → ‖S.nu (n + 1) 0‖ ≤
      K.CP * ‖S.nu n S.T‖ + K.Crec * (‖S.nu n S.T‖ + ‖S.nu n 0‖) ^ 2) :
    S.nτ = S.nf + 1 ∧ ∀ n, 1 ≤ n → n ≤ S.nf →
      ‖S.nu n 0‖ ≤ ε ∧ ∀ t ∈ Icc (0 : ℝ) S.T, ‖S.nu n t‖ < 2 * K.CL * ε := by
  -- Step 1: the start bound, as long as `n ≤ n_τ`.
  have start : ∀ n, 1 ≤ n → n ≤ S.nτ → n ≤ S.nf → ‖S.nu n 0‖ ≤ ε := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => intro _ _; exact h0
    | succ n hn ih =>
      intro h1 h2
      have h0n := ih (by omega) (by omega)
      have hnτ : n < S.nτ := by omega
      have hnf' : n ≤ S.nf := by omega
      let B := Dt.block hn hnf'
      have hθ : S.tauN n = K.T := by simp [tauN, hnτ, Dt.hT]
      have hend := MildBlockOn.norm_end_le B hθ hs h0n
      exact recentre_step hs h0n (norm_nonneg _)
        (by rw [Dt.hT] at hend; exact hend) (norm_nonneg _) (by
          have := hrec n hn h1 h2
          exact this)
  -- Step 2: no stopping.
  have hno : S.nτ = S.nf + 1 := by
    by_contra hne
    have hex : ∃ n, S.BlockBad n := by
      by_contra hx; exact hne (nτ_noStop S hx)
    obtain ⟨h1, h2⟩ := nτ_pos_le S hex
    have h0n := start S.nτ h1 le_rfl h2
    let B := Dt.block h1 h2
    obtain ⟨hτ0, hτb, -⟩ := τ_spec S hex
    have ht : S.tauN S.nτ = S.τ := by simp [tauN]
    have hlt := MildBlockOn.norm_lt B hs h0n S.τ ⟨hτ0.1, ht.ge⟩
    have e := norm_nu_tau (S := S) (h := hex)
    have : S.σ ≤ ‖S.nu S.nτ S.τ‖ := by rw [e]; exact hτb
    exact absurd (lt_of_lt_of_le hlt hσ) (not_lt.2 this)
  refine ⟨hno, fun n h1 h2 => ⟨start n h1 (by omega) h2, fun t ht => ?_⟩⟩
  let B := Dt.block h1 h2
  have hnτ : n < S.nτ := by omega
  have hθ : S.tauN n = S.T := by simp [tauN, hnτ]
  exact MildBlockOn.norm_lt B hs (start n h1 (by omega) h2) t (by rw [hθ]; exact ht)

/-! ### E3: the phase expansion -/

/-- `lem:first order projM` for the abstract projection: for `‖h‖ ≤ σ`,
`proj_M(q_ψ + h) = ψ + p_ψ(h) + O(‖h‖²)`, projecting with the hint `ψ`.
(Phases are real lifts of `𝕋`, see `ProjData.proj`.) -/
def FirstOrder (P : ProjData E) (Cp : ℝ) : Prop :=
  ∀ ψ h, ‖h‖ ≤ P.σ → |P.proj ψ (P.q ψ + h) - ψ - P.p ψ h| ≤ Cp * ‖h‖ ^ 2

/-- Phase increment of one block: `ψ_n - ψ_{n-1} = p_{ψ_{n-1}}(ν_{n,T}) + O(‖ν_{n,T}‖²)`,
for `1 ≤ n`, `n + 1 ≤ n_τ`, `‖ν_{n,T}‖ ≤ σ`. -/
theorem phase_increment {Cp : ℝ} (hF : FirstOrder S.toProjData Cp) {n : ℕ} (h1 : 1 ≤ n)
    (hn : n + 1 ≤ S.nτ) (hT : ‖S.nu n S.T‖ ≤ S.σ) :
    |S.psi n - S.psi (n - 1) - S.p (S.psi (n - 1)) (S.nu n S.T)| ≤ Cp * ‖S.nu n S.T‖ ^ 2 := by
  have hTm : S.T ∈ Icc (0 : ℝ) S.T := ⟨S.T_pos.le, le_rfl⟩
  have hnτ : n < S.nτ := by omega
  have e2 : S.Tn (n - 1) + S.T = S.Tn n := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp [Tn_succ]
  have e4 : S.psi n = S.gam n := by
    have := psi_pred_eq S (n := n + 1) (by omega) hn
    simpa using this
  have hA : S.nu n S.T = S.μ (S.Tn n) - S.q (S.gam (n - 1)) := by
    rw [nu_unstopped S h1 hnτ hTm, e2]
  have hμ : S.μ (S.Tn n) = S.q (S.gam (n - 1)) + S.nu n S.T := by rw [hA]; abel
  have := hF (S.gam (n - 1)) (S.nu n S.T) hT
  rw [e4, psi_pred_eq S h1 hnτ.le, gam_eq_proj S h1]
  rw [← hμ] at this
  exact this

/-- **Telescoping step of Prop. 5.2.** Assume no stopping (`n_τ = n_f + 1`, from
`scheme_bound`) and `‖ν_{n,T}‖ ≤ ρ ≤ σ`. Hypotheses:
* `hF`: `lem:first order projM`;
* `hdec`: `decom ppsinu`: with `β = p_{ψ_{n-1}}(D_{ψ_{n-1}}) = N^{-1/2} b(ξ_N)` (rotation
  invariance) and `z_n = p_{ψ_{n-1}}(Z_{n,T})`:
  `|p_{ψ_{n-1}}(ν_{n,T}) - Tβ - z_n| ≤ Er` with `Er = O(N^{-1+4ζ})`;
* `hDoob`: `eq:bound proba Omega 2` on `Ω₂^N`: `|∑_{n ≤ m} z_n| ≤ Dz = N^{-1/4+2ζ}`.
Conclusion: `|ψ_m - ψ_0 - m T β| ≤ Dz + m (C_p ρ² + Er)` for `m ≤ n_f`. -/
theorem phase_sum {Cp ρ Er Dz β : ℝ} (hCp : 0 ≤ Cp) (hF : FirstOrder S.toProjData Cp)
    (hno : S.nτ = S.nf + 1)
    (hρ : ρ ≤ S.σ) (hν : ∀ n, 1 ≤ n → n ≤ S.nf → ‖S.nu n S.T‖ ≤ ρ) (z : ℕ → ℝ)
    (hdec : ∀ n, 1 ≤ n → n ≤ S.nf →
      |S.p (S.psi (n - 1)) (S.nu n S.T) - S.T * β - z n| ≤ Er)
    (hDoob : ∀ m, m ≤ S.nf → |∑ i ∈ Finset.range m, z (i + 1)| ≤ Dz) :
    ∀ m, m ≤ S.nf →
      |S.psi m - S.psi 0 - m * S.T * β| ≤ Dz + m * (Cp * ρ ^ 2 + Er) := by
  -- per-block error
  have step : ∀ m, m + 1 ≤ S.nf →
      |S.psi (m + 1) - S.psi m - S.T * β - z (m + 1)| ≤ Cp * ρ ^ 2 + Er := by
    intro m hm
    have h1 : 1 ≤ m + 1 := by omega
    have hνm := hν (m + 1) h1 hm
    have hinc := phase_increment hF h1 (by omega : m + 1 + 1 ≤ S.nτ)
      (hνm.trans hρ)
    simp only [Nat.add_sub_cancel] at hinc
    have hd := hdec (m + 1) h1 hm
    simp only [Nat.add_sub_cancel] at hd
    have hsq : Cp * ‖S.nu (m + 1) S.T‖ ^ 2 ≤ Cp * ρ ^ 2 := by
      have := norm_nonneg (S.nu (m + 1) S.T)
      gcongr
    have : S.psi (m + 1) - S.psi m - S.T * β - z (m + 1) =
        (S.psi (m + 1) - S.psi m - S.p (S.psi m) (S.nu (m + 1) S.T)) +
        (S.p (S.psi m) (S.nu (m + 1) S.T) - S.T * β - z (m + 1)) := by ring
    rw [this]
    exact (abs_add_le _ _).trans (by linarith)
  have claim : ∀ m, m ≤ S.nf →
      |S.psi m - S.psi 0 - m * S.T * β - ∑ i ∈ Finset.range m, z (i + 1)| ≤
        m * (Cp * ρ ^ 2 + Er) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have h1 := ih (by omega)
      have h2 := step m hm
      have : S.psi (m + 1) - S.psi 0 - ((m + 1 : ℕ) : ℝ) * S.T * β -
          ∑ i ∈ Finset.range (m + 1), z (i + 1) =
          (S.psi m - S.psi 0 - m * S.T * β - ∑ i ∈ Finset.range m, z (i + 1)) +
          (S.psi (m + 1) - S.psi m - S.T * β - z (m + 1)) := by
        rw [Finset.sum_range_succ]; push_cast; ring
      rw [this]
      refine (abs_add_le _ _).trans ?_
      push_cast
      linarith
  intro m hm
  have h1 := claim m hm
  have h2 := hDoob m hm
  have : S.psi m - S.psi 0 - m * S.T * β =
      (S.psi m - S.psi 0 - m * S.T * β - ∑ i ∈ Finset.range m, z (i + 1)) +
        ∑ i ∈ Finset.range m, z (i + 1) := by ring
  rw [this]
  exact (abs_add_le _ _).trans (by linarith)

end Scheme

/-- From blocks to time: with `Nh = N^{1/2} > 0`, `β = B / Nh` (`B = b(ξ_N)`), `s = t - t_0^N ≥ 0`
and `m = ⌊Nh s / T⌋₊` (this is `n_t`), `|m T β - B s| ≤ T |B| / Nh`. -/
lemma phase_linear {T Nh B s : ℝ} (hT : 0 < T) (hNh : 0 < Nh) (hs : 0 ≤ s) :
    |(⌊Nh * s / T⌋₊ : ℝ) * T * (B / Nh) - B * s| ≤ T * |B| / Nh := by
  set m : ℝ := (⌊Nh * s / T⌋₊ : ℝ) with hm
  have hx : 0 ≤ Nh * s / T := by positivity
  have h1 : m ≤ Nh * s / T := Nat.floor_le hx
  have h2 : Nh * s / T < m + 1 := Nat.lt_floor_add_one _
  have h1' : m * T ≤ Nh * s := by rwa [le_div_iff₀ hT] at h1
  have h2' : Nh * s < (m + 1) * T := by rwa [div_lt_iff₀ hT] at h2
  have e : m * T * (B / Nh) - B * s = B * (m * T - Nh * s) / Nh := by field_simp
  rw [e, abs_div, abs_mul, abs_of_pos hNh, div_le_div_iff_of_pos_right hNh]
  have : |m * T - Nh * s| ≤ T := by
    rw [abs_le]; constructor <;> nlinarith
  calc |B| * |m * T - Nh * s| ≤ |B| * T := by gcongr
    _ = T * |B| := by ring

end Kuramoto
