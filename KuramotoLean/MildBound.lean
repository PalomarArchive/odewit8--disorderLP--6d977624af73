module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# The `t*` bootstrap for the mild equation (block E2)

Luçon–Poquet, arXiv:1505.00497, §2.6 and §5, Prop. 5.1 (`prop:bound_nu`).

Everything is stated in an abstract normed space `E` (later `Hd P` at level `-1`), so that the
argument does not depend on how `D`, `R`, `Z` are constructed.

* `bootstrap`: the `t*` argument (continuity + infimum of the bad set).
* `MildBlock`: the data and hypotheses of one block `n`: the mild equation `eq:mild_nu_n`
  with the linear bounds (2.16) (`hS0`, `hU`) and (2.17) (`hW`), the bound on `D` (`eq:bound_D`),
  on `R` (`eq:bound_R_psi_n`) and on the noise (`eq:AN`, `eq:noise_Znt`).
* `MildBlock.norm_le_of_sup` is `eq:est_nu_nt`, derived from the mild equation.
* `MildBlock.norm_lt_of_start`: `sup ‖ν_{n,t}‖ < 2 C_L N^{-1/2+2ζ}`.
* `MildBlock.norm_end_le`: `‖ν_{n,T}‖ ≤ N^{-1/2+2ζ}/(2 C_P)` under `eq:hyp_bound_T`.
* `eventually_small`: the smallness conditions hold for `N` large (`0 < ζ < 1/4`).
* `blocks_bound`: induction over the blocks, with the re-centring step abstracted.
-/

@[expose] public section

noncomputable section

namespace Kuramoto

open Set MeasureTheory intervalIntegral Filter Topology

/-! ### The `t*` argument -/

/-- The `t*` argument of [LP, proof of Prop. 5.1]. `f` is continuous on `[0,T]` with `f 0 < M`;
if, whenever `f ≤ M` on `[0,t]`, one has `f t < M`, then `f < M` on all of `[0,T]`. Proof:
otherwise let `t* = inf {t : M ≤ f t}`; `t* > 0`, `f ≤ M` on `[0,t*]` by continuity, so
`f t* < M`, contradiction. -/
lemma bootstrap {f : ℝ → ℝ} {T M : ℝ} (hf : ContinuousOn f (Icc 0 T)) (h0 : f 0 < M)
    (H : ∀ t ∈ Icc 0 T, (∀ s ∈ Icc 0 t, f s ≤ M) → f t < M) :
    ∀ t ∈ Icc 0 T, f t < M := by
  by_contra hcon
  push Not at hcon
  set B : Set ℝ := {t | t ∈ Icc 0 T ∧ M ≤ f t} with hB
  have hCc : IsClosed {t | t ∈ Icc (0:ℝ) T ∧ f t ≤ M} := by
    show IsClosed (Icc (0:ℝ) T ∩ {x | f x ≤ M})
    have := hf.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Iic (a := M))
    simp only [Set.preimage] at this
    exact this
  have hBc : IsClosed B := by
    show IsClosed (Icc (0:ℝ) T ∩ {x | M ≤ f x})
    have := hf.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Ici (a := M))
    simp only [Set.preimage] at this
    exact this
  obtain ⟨t₀, ht₀, hMt₀⟩ := hcon
  have hne : B.Nonempty := ⟨t₀, ht₀, hMt₀⟩
  have hbdd : BddBelow B := ⟨0, fun x hx => hx.1.1⟩
  set ts := sInf B with hts
  have hmem : ts ∈ B := hBc.csInf_mem hne hbdd
  have hlow : ∀ s ∈ Icc 0 T, s < ts → f s < M := by
    intro s hs hlt
    by_contra h
    push Not at h
    exact absurd (csInf_le hbdd ⟨hs, h⟩) (not_le.2 hlt)
  have hts0 : 0 < ts := by
    rcases hmem.1.1.eq_or_lt with h | h
    · have := hmem.2
      rw [← h] at this
      exact absurd h0 (not_lt.2 this)
    · exact h
  have hle : ∀ s ∈ Icc 0 ts, f s ≤ M := by
    intro s hs
    rcases hs.2.eq_or_lt with h | h
    · subst h
      have hcl : ts ∈ closure (Ico 0 ts) := by
        rw [closure_Ico hts0.ne]; exact ⟨hts0.le, le_rfl⟩
      have hsub : Ico 0 ts ⊆ {t | t ∈ Icc (0:ℝ) T ∧ f t ≤ M} := fun x hx =>
        ⟨⟨hx.1, hx.2.le.trans hmem.1.2⟩, (hlow x ⟨hx.1, hx.2.le.trans hmem.1.2⟩ hx.2).le⟩
      exact (closure_minimal hsub hCc hcl).2
    · exact (hlow s ⟨hs.1, h.le.trans hmem.1.2⟩ h).le
  exact absurd (H ts hmem.1 hle) (not_lt.2 hmem.2)

/-! ### Integral estimates -/

lemma intervalIntegrable_sub_rpow (t : ℝ) :
    IntervalIntegrable (fun s : ℝ => (t - s) ^ (-(1/2:ℝ))) volume 0 t :=
  by simpa using (intervalIntegrable_rpow' (r := -(1/2:ℝ)) (a := t) (b := 0)
    (by norm_num)).comp_sub_left t

lemma integral_sub_rpow {t : ℝ} :
    ∫ s in (0:ℝ)..t, (t - s) ^ (-(1/2:ℝ)) = 2 * Real.sqrt t := by
  rw [intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ (-(1/2:ℝ))) t, sub_self, sub_zero,
    integral_rpow (Or.inl (by norm_num))]
  rw [Real.sqrt_eq_rpow, Real.zero_rpow (by norm_num)]
  norm_num
  ring

/-- Smoothing integral: with `‖W τ u‖ ≤ C_L (1 + τ^{-1/2}) ‖u‖` (the bound (2.17) of [LP]),
`‖∫_0^t W(t-s) f(s) ds‖ ≤ C_L (t + 2√t) sup‖f‖`. -/
lemma norm_integral_smoothing_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (W : ℝ → E → E) {CL t ρ : ℝ} (hCL : 0 ≤ CL) (ht : 0 ≤ t)
    (hW : ∀ τ ∈ Ioc 0 t, ∀ u, ‖W τ u‖ ≤ CL * (1 + τ ^ (-(1/2:ℝ))) * ‖u‖)
    (f : ℝ → E) (hf : ∀ s ∈ Ioc 0 t, ‖f s‖ ≤ ρ) :
    ‖∫ s in (0:ℝ)..t, W (t - s) (f s)‖ ≤ CL * (t + 2 * Real.sqrt t) * ρ := by
  have hint : IntervalIntegrable (fun s : ℝ => CL * (1 + (t - s) ^ (-(1/2:ℝ))) * ρ) volume 0 t :=
    ((intervalIntegrable_const.add (intervalIntegrable_sub_rpow t)).const_mul CL).mul_const ρ
  have hle := intervalIntegral.norm_integral_le_of_norm_le (f := fun s => W (t - s) (f s)) ht ?_ hint
  · refine hle.trans (le_of_eq ?_)
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add intervalIntegrable_const (intervalIntegrable_sub_rpow t),
      integral_sub_rpow]
    simp
  · filter_upwards [(Set.countable_singleton t).ae_notMem volume] with s hs hs'
    have hst : s < t := lt_of_le_of_ne hs'.2 (by simpa using hs)
    have hρ := (norm_nonneg _).trans (hf s hs')
    refine (hW (t - s) ⟨by linarith, by linarith [hs'.1]⟩ _).trans ?_
    have : 0 ≤ CL * (1 + (t - s) ^ (-(1/2:ℝ))) :=
      mul_nonneg hCL (by positivity)
    exact mul_le_mul_of_nonneg_left (hf s hs') this

/-- Forcing integral: with `‖U τ u‖ ≤ 2 C_L ‖u‖` on `[0,t]`, `‖∫_0^t U(t-s) D ds‖ ≤ 2 t C_L ‖D‖`. -/
lemma norm_integral_forcing_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : ℝ → E → E) {CL t : ℝ} (ht : 0 ≤ t) (D : E)
    (hU : ∀ τ ∈ Icc 0 t, ‖U τ D‖ ≤ 2 * CL * ‖D‖) :
    ‖∫ s in (0:ℝ)..t, U (t - s) D‖ ≤ 2 * CL * ‖D‖ * t := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := t) (C := 2 * CL * ‖D‖) (f := fun s => U (t - s) D) (fun s hs => by
      rw [Set.uIoc_of_le ht] at hs
      exact hU _ ⟨by linarith [hs.2], by linarith [hs.1]⟩)
  simpa [abs_of_nonneg ht] using this

lemma norm_add4_le {E : Type*} [NormedAddCommGroup E] (a b c d : E) :
    ‖a + b - c + d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ :=
  calc _ ≤ ‖a + b - c‖ + ‖d‖ := norm_add_le _ _
    _ ≤ (‖a + b‖ + ‖c‖) + ‖d‖ := by gcongr; exact norm_sub_le _ _
    _ ≤ ((‖a‖ + ‖b‖) + ‖c‖) + ‖d‖ := by gcongr; exact norm_add_le _ _

/-! ### One block -/

/-- The constants of [LP, §2.6, §5], independent of `N` and of the block. `CL`, `γ`: (2.16);
`CD`: `eq:bound_D`; `CR`, `r0`: `eq:bound_R_psi_n` (valid for `‖u‖ ≤ r0`); `CP`: norm of the
projection `P^s`; `Crec`: re-centring constant (smoothness of `proj_M`, `P^s_ψ`); `T`:
the block length, `eq:hyp_bound_T`. -/
structure BlockConsts where
  CL : ℝ
  γ : ℝ
  CD : ℝ
  CR : ℝ
  CP : ℝ
  Crec : ℝ
  T : ℝ
  r0 : ℝ
  one_le_CL : 1 ≤ CL
  r0_pos : 0 < r0
  γ_nonneg : 0 ≤ γ
  CD_nonneg : 0 ≤ CD
  CR_nonneg : 0 ≤ CR
  CP_pos : 0 < CP
  Crec_nonneg : 0 ≤ Crec
  one_le_T : 1 ≤ T
  /-- `eq:hyp_bound_T`: `e^{-γ T} ≤ 1/(4 C_L C_P)`. -/
  hyp_bound_T : Real.exp (-(γ * T)) ≤ 1 / (4 * CL * CP)

namespace BlockConsts

variable (K : BlockConsts)

/-- The `N`-dependent error terms in `eq:est_nu_nt` after inserting `eq:bound_D`,
`eq:bound_R_psi_n` and the noise bound, for `ε = N^{-1/2+2ζ}`, `η = N^{-1/2+ζ}` and
`‖ν‖ ≤ 2 C_L ε`. -/
def Q (ε η : ℝ) : ℝ :=
  (2 * K.T * K.CL * K.CD + Real.sqrt K.T) * η +
    K.CL * (K.T + 2 * Real.sqrt K.T) * (K.CR * ((2 * K.CL * ε) ^ 2 + η * (2 * K.CL * ε)))

/-- The smallness conditions ("`N` large enough"). -/
structure Small (ε η : ℝ) : Prop where
  ε_pos : 0 < ε
  η_nonneg : 0 ≤ η
  r : 2 * K.CL * ε ≤ K.r0
  Q1 : K.Q ε η ≤ K.CL * ε / 2
  Q2 : K.Q ε η ≤ ε / (4 * K.CP)
  recentre : K.Crec * (ε + ε / (2 * K.CP)) ^ 2 ≤ ε / 2

/-- The same constants with a longer block length `T' ≥ T` (the decay condition
`eq:hyp_bound_T` persists since `γ ≥ 0`). -/
def withT (K : BlockConsts) (T' : ℝ) (h : K.T ≤ T') : BlockConsts where
  CL := K.CL
  γ := K.γ
  CD := K.CD
  CR := K.CR
  CP := K.CP
  Crec := K.Crec
  T := T'
  r0 := K.r0
  one_le_CL := K.one_le_CL
  r0_pos := K.r0_pos
  γ_nonneg := K.γ_nonneg
  CD_nonneg := K.CD_nonneg
  CR_nonneg := K.CR_nonneg
  CP_pos := K.CP_pos
  Crec_nonneg := K.Crec_nonneg
  one_le_T := K.one_le_T.trans h
  hyp_bound_T := (Real.exp_le_exp.2 (by
    have := mul_le_mul_of_nonneg_left h K.γ_nonneg
    linarith)).trans K.hyp_bound_T

/-- `Q` is monotone in the block length. -/
lemma Q_withT_mono (K : BlockConsts) {T1 T2 : ℝ} (h1 : K.T ≤ T1) (h12 : T1 ≤ T2) (h2 : K.T ≤ T2)
    {ε η : ℝ} (hε : 0 ≤ ε) (hη : 0 ≤ η) :
    (K.withT T1 h1).Q ε η ≤ (K.withT T2 h2).Q ε η := by
  have hT1 : 0 ≤ T1 := by linarith [K.one_le_T]
  have hCL : 0 ≤ K.CL := by linarith [K.one_le_CL]
  have hs : Real.sqrt T1 ≤ Real.sqrt T2 := Real.sqrt_le_sqrt h12
  have hρ : 0 ≤ K.CR * ((2 * K.CL * ε) ^ 2 + η * (2 * K.CL * ε)) := by
    have := K.CR_nonneg; positivity
  have hs0 := Real.sqrt_nonneg T1
  simp only [Q, withT]
  have a1 : (2 * T1 * K.CL * K.CD + Real.sqrt T1) * η ≤ (2 * T2 * K.CL * K.CD + Real.sqrt T2) * η := by
    have := K.CD_nonneg
    refine mul_le_mul_of_nonneg_right ?_ hη
    have : 2 * T1 * K.CL * K.CD ≤ 2 * T2 * K.CL * K.CD := by gcongr
    linarith
  have a2 : K.CL * (T1 + 2 * Real.sqrt T1) * (K.CR * ((2 * K.CL * ε) ^ 2 + η * (2 * K.CL * ε))) ≤
      K.CL * (T2 + 2 * Real.sqrt T2) * (K.CR * ((2 * K.CL * ε) ^ 2 + η * (2 * K.CL * ε))) := by
    refine mul_le_mul_of_nonneg_right ?_ hρ
    refine mul_le_mul_of_nonneg_left ?_ hCL
    linarith
  linarith

/-- `Small` for a long block implies `Small` for a shorter one (same constants). -/
lemma Small.of_le_T (K : BlockConsts) {T1 T2 : ℝ} (h1 : K.T ≤ T1) (h12 : T1 ≤ T2) (h2 : K.T ≤ T2)
    {ε η : ℝ} (hs : (K.withT T2 h2).Small ε η) : (K.withT T1 h1).Small ε η where
  ε_pos := hs.ε_pos
  η_nonneg := hs.η_nonneg
  r := hs.r
  Q1 := (Q_withT_mono K h1 h12 h2 hs.ε_pos.le hs.η_nonneg).trans hs.Q1
  Q2 := (Q_withT_mono K h1 h12 h2 hs.ε_pos.le hs.η_nonneg).trans hs.Q2
  recentre := hs.recentre

end BlockConsts

/-- The data and hypotheses of one block `n` of the scheme, in an abstract normed space `E`:
the mild equation `eq:mild_nu_n` for `ν = ν_{n,·}` on `[0,T]`,
`ν_t = S₀(t) ν_0 + ∫_0^t U(t-s) D ds - ∫_0^t W(t-s) R(ν_s) ds + Z_t`,
with the linear bounds (2.16) (`hS0`, `hU`) and (2.17) (`hW`), the bound `eq:bound_D` on `D`,
the bound `eq:bound_R_psi_n` on `R`, and the noise bound `eq:AN` on `Z`;
`η = N^{-1/2+ζ}`. -/
structure MildBlock (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : BlockConsts) (η : ℝ) where
  ν : ℝ → E
  S0 : ℝ → E → E
  U : ℝ → E → E
  W : ℝ → E → E
  D : E
  R : E → E
  Z : ℝ → E
  cont : ContinuousOn ν (Icc 0 K.T)
  mild : ∀ t ∈ Icc 0 K.T, ν t =
    S0 t (ν 0) + (∫ s in (0:ℝ)..t, U (t - s) D) - (∫ s in (0:ℝ)..t, W (t - s) (R (ν s))) + Z t
  hS0 : ∀ t ∈ Icc 0 K.T, ‖S0 t (ν 0)‖ ≤ K.CL * Real.exp (-(K.γ * t)) * ‖ν 0‖
  hU : ∀ τ ∈ Icc 0 K.T, ∀ u, ‖U τ u‖ ≤ 2 * K.CL * ‖u‖
  hW : ∀ τ ∈ Ioc 0 K.T, ∀ u, ‖W τ u‖ ≤ K.CL * (1 + τ ^ (-(1/2:ℝ))) * ‖u‖
  hD : ‖D‖ ≤ K.CD * η
  hR : ∀ u, ‖u‖ ≤ K.r0 → ‖R u‖ ≤ K.CR * (‖u‖ ^ 2 + η * ‖u‖)
  hZ : ∀ t ∈ Icc 0 K.T, ‖Z t‖ ≤ Real.sqrt K.T * η

namespace MildBlock

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : BlockConsts} {η ε : ℝ}

/-- `eq:est_nu_nt`: from the mild equation, as long as `‖ν_s‖ ≤ 2 C_L ε` on `[0,t]`,
`‖ν_t‖ ≤ C_L e^{-γ t} ε + Q`. -/
lemma norm_le_of_sup (B : MildBlock E K η) (hη : 0 ≤ η) (hε : 0 ≤ ε)
    (hr : 2 * K.CL * ε ≤ K.r0) (h0 : ‖B.ν 0‖ ≤ ε) {t : ℝ} (ht : t ∈ Icc 0 K.T)
    (hsup : ∀ s ∈ Icc 0 t, ‖B.ν s‖ ≤ 2 * K.CL * ε) :
    ‖B.ν t‖ ≤ K.CL * Real.exp (-(K.γ * t)) * ε + K.Q ε η := by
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
    (B.hS0 t ht).trans (by gcongr)
  have h2 := norm_integral_forcing_le B.U (CL := K.CL) ht.1 B.D (fun τ hτ => B.hU τ
    ⟨hτ.1, hτ.2.trans ht.2⟩ _)
  have h3 := norm_integral_smoothing_le B.W (CL := K.CL) hCL.le ht.1
    (fun τ hτ u => B.hW τ ⟨hτ.1, hτ.2.trans ht.2⟩ u) (fun s => B.R (B.ν s)) hRb
  have h4 := B.hZ t ht
  have hsq : Real.sqrt t ≤ Real.sqrt K.T := Real.sqrt_le_sqrt ht.2
  have hD := B.hD
  have hcd := K.CD_nonneg
  rw [B.mild t ht]
  have key := norm_add4_le (B.S0 t (B.ν 0)) (∫ s in (0:ℝ)..t, B.U (t - s) B.D)
    (∫ s in (0:ℝ)..t, B.W (t - s) (B.R (B.ν s))) (B.Z t)
  have e2 : 2 * K.CL * ‖B.D‖ * t ≤ (2 * K.T * K.CL * K.CD) * η := by
    calc 2 * K.CL * ‖B.D‖ * t ≤ 2 * K.CL * (K.CD * η) * K.T := by
          have := K.CD_nonneg
          exact mul_le_mul (mul_le_mul_of_nonneg_left B.hD (by positivity)) ht.2 ht.1
            (by positivity)
      _ = _ := by ring
  have e3 : K.CL * (t + 2 * Real.sqrt t) * ρ ≤ K.CL * (K.T + 2 * Real.sqrt K.T) * ρ := by
    gcongr; exact ht.2
  simp only [BlockConsts.Q]
  rw [← hρ]
  linarith

/-- The `t*` bootstrap, [LP, Prop. 5.1] for one block: if `‖ν_0‖ ≤ ε` and the smallness
conditions hold, then `‖ν_t‖ < 2 C_L ε` for all `t ∈ [0,T]` (hence `t* = T`). -/
theorem norm_lt (B : MildBlock E K η) (hs : K.Small ε η) (h0 : ‖B.ν 0‖ ≤ ε) :
    ∀ t ∈ Icc 0 K.T, ‖B.ν t‖ < 2 * K.CL * ε := by
  have hCL := K.one_le_CL
  refine bootstrap (f := fun t => ‖B.ν t‖) (B.cont.norm) ?_ ?_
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

/-- End of the block: with the choice `eq:hyp_bound_T` of `T`,
`‖ν_T‖ ≤ ε / (2 C_P)`, i.e. `‖P^s ν_T‖ ≤ ε/2`. -/
theorem norm_end_le (B : MildBlock E K η) (hs : K.Small ε η) (h0 : ‖B.ν 0‖ ≤ ε) :
    ‖B.ν K.T‖ ≤ ε / (2 * K.CP) := by
  have hT : K.T ∈ Icc 0 K.T := ⟨by linarith [K.one_le_T], le_rfl⟩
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

end MildBlock

/-! ### Induction over the blocks -/

/-- Induction over the blocks `n = 0, …, nf-1` of [LP, proof of Prop. 5.1]. Block `n` is a
`MildBlock` with state `ν_{n,·}`. The hypothesis `hrec` abstracts the re-centring step
(`decomp_nu0`, `eq:bound_delta_psi`): from `P^s_{ψ_n} ν_{n+1,0} = ν_{n+1,0}` one gets
`‖ν_{n+1,0}‖ ≤ ‖P^s_{ψ_{n-1}} ν_{n,T}‖ + C |ψ_n - ψ_{n-1}| (|ψ_n - ψ_{n-1}| + ‖ν_{n,T}‖)`, and
`|ψ_n - ψ_{n-1}| ≤ C (‖ν_{n,T}‖ + ‖ν_{n,0}‖)` (smoothness of `proj_M`, Lemma `lem:existence projM`),
i.e. `‖ν_{n+1,0}‖ ≤ C_P ‖ν_{n,T}‖ + C_rec (‖ν_{n,T}‖ + ‖ν_{n,0}‖)²`.
Conclusion: `sup_n sup_t ‖ν_{n,t}‖ < 2 C_L N^{-1/2+2ζ}`. -/
theorem blocks_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : BlockConsts}
    {η ε : ℝ} (hs : K.Small ε η) (nf : ℕ) (B : ℕ → MildBlock E K η)
    (h0 : 0 < nf → ‖(B 0).ν 0‖ ≤ ε)
    (hrec : ∀ n, n + 1 < nf → ‖(B (n + 1)).ν 0‖ ≤
      K.CP * ‖(B n).ν K.T‖ + K.Crec * (‖(B n).ν K.T‖ + ‖(B n).ν 0‖) ^ 2) :
    ∀ n < nf, ‖(B n).ν 0‖ ≤ ε ∧ ∀ t ∈ Icc 0 K.T, ‖(B n).ν t‖ < 2 * K.CL * ε := by
  have hstart : ∀ n < nf, ‖(B n).ν 0‖ ≤ ε := by
    intro n
    induction n with
    | zero => exact h0
    | succ n ih =>
      intro hn
      have hn' : n < nf := by omega
      have h1 := ih hn'
      have h2 := (B n).norm_end_le hs h1
      have h3 := hrec n hn
      have hCP := K.CP_pos
      have hc := K.Crec_nonneg
      have hsq : K.Crec * (‖(B n).ν K.T‖ + ‖(B n).ν 0‖) ^ 2 ≤ K.Crec * (ε / (2 * K.CP) + ε) ^ 2 := by
        gcongr
      have := hs.recentre
      have hP : K.CP * (ε / (2 * K.CP)) = ε / 2 := by field_simp
      have hP' : K.CP * ‖(B n).ν K.T‖ ≤ K.CP * (ε / (2 * K.CP)) := by gcongr
      have e : K.Crec * (ε / (2 * K.CP) + ε) ^ 2 = K.Crec * (ε + ε / (2 * K.CP)) ^ 2 := by ring
      linarith
  exact fun n hn => ⟨hstart n hn, (B n).norm_lt hs (hstart n hn)⟩

/-! ### "`N` large enough" -/

/-- For `0 < ζ < 1/4`, the smallness conditions hold for `ε = N^{-1/2+2ζ}`, `η = N^{-1/2+ζ}`
and `N` large enough (depending only on the constants, `T` and `ζ`). -/
theorem eventually_small (K : BlockConsts) {ζ : ℝ} (hζ0 : 0 < ζ) (hζ1 : ζ < 1/4) :
    ∀ᶠ N : ℝ in atTop, K.Small (N ^ (-1/2 + 2 * ζ)) (N ^ (-1/2 + ζ)) := by
  have hCL : 0 < K.CL := by linarith [K.one_le_CL]
  have hT0 : 0 ≤ K.T := by linarith [K.one_le_T]
  have hCP := K.CP_pos
  have hr0 := K.r0_pos
  have hε : Tendsto (fun N : ℝ => N ^ (-1/2 + 2 * ζ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (y := 1/2 - 2 * ζ) (by linarith)).congr
      (fun x => by congr 1; ring)
  have hη : Tendsto (fun N : ℝ => N ^ (-1/2 + ζ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (y := 1/2 - ζ) (by linarith)).congr
      (fun x => by congr 1; ring)
  have hz : Tendsto (fun N : ℝ => N ^ (-ζ)) atTop (𝓝 0) := tendsto_rpow_neg_atTop hζ0
  set a := 2 * K.T * K.CL * K.CD + Real.sqrt K.T with ha
  set b := K.CL * (K.T + 2 * Real.sqrt K.T) * K.CR with hb
  set m := min (K.CL / 2) (1 / (4 * K.CP)) with hm
  have hm0 : 0 < m := lt_min (by positivity) (by positivity)
  have hg : Tendsto (fun N : ℝ => a * N ^ (-ζ) +
      b * (4 * K.CL ^ 2 * N ^ (-1/2 + 2 * ζ) + 2 * K.CL * N ^ (-1/2 + ζ))) atTop (𝓝 0) := by
    have := (hz.const_mul a).add (((hε.const_mul (4 * K.CL ^ 2)).add
      (hη.const_mul (2 * K.CL))).const_mul b)
    simpa using this
  have hh : Tendsto (fun N : ℝ => K.Crec * (1 + 1 / (2 * K.CP)) ^ 2 * N ^ (-1/2 + 2 * ζ))
      atTop (𝓝 0) := by simpa using hε.const_mul (K.Crec * (1 + 1 / (2 * K.CP)) ^ 2)
  have e1 := (tendsto_order.1 hg).2 m hm0
  have e2 := (tendsto_order.1 hh).2 (1/2) (by norm_num)
  have e3 := (tendsto_order.1 hε).2 (K.r0 / (2 * K.CL)) (by positivity)
  filter_upwards [e1, e2, e3, eventually_gt_atTop 0] with N h1 h2 h3 hN
  have hεN : 0 < N ^ (-1/2 + 2 * ζ) := Real.rpow_pos_of_pos hN _
  have hηN : 0 < N ^ (-1/2 + ζ) := Real.rpow_pos_of_pos hN _
  have hηε : N ^ (-1/2 + ζ) = N ^ (-1/2 + 2 * ζ) * N ^ (-ζ) := by
    rw [← Real.rpow_add hN]; congr 1; ring
  set ε := N ^ (-1/2 + 2 * ζ) with hεdef
  set η := N ^ (-1/2 + ζ) with hηdef
  have hQ : K.Q ε η = ε * (a * N ^ (-ζ) + b * (4 * K.CL ^ 2 * ε + 2 * K.CL * η)) := by
    simp only [BlockConsts.Q, ha, hb]
    rw [hηε]; ring
  have hm1 : m ≤ K.CL / 2 := min_le_left _ _
  have hm2 : m ≤ 1 / (4 * K.CP) := min_le_right _ _
  refine ⟨hεN, hηN.le, ?_, ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ (by positivity)] at h3
    linarith
  · rw [hQ]
    nlinarith
  · rw [hQ]
    have : ε * (a * N ^ (-ζ) + b * (4 * K.CL ^ 2 * ε + 2 * K.CL * η)) ≤ ε * (1 / (4 * K.CP)) :=
      mul_le_mul_of_nonneg_left (h1.le.trans hm2) hεN.le
    calc _ ≤ _ := this
      _ = _ := by ring
  · have : K.Crec * (ε + ε / (2 * K.CP)) ^ 2 =
        ε * (K.Crec * (1 + 1 / (2 * K.CP)) ^ 2 * ε) := by ring
    rw [this]
    nlinarith

end Kuramoto
