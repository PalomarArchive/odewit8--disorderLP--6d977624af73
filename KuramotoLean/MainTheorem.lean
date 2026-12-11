module

public import KuramotoLean.Prop53
public import KuramotoLean.Projection
public import KuramotoLean.Approach
public import KuramotoLean.SmallArith
public import KuramotoLean.Doob
public import KuramotoLean.NoiseHilbert
public import KuramotoLean.BlockNoise
public import KuramotoLean.Basis
public import KuramotoLean.Drift
public import KuramotoLean.Lemma71
public import KuramotoLean.AppendixE
public import KuramotoLean.T2.CoshRestart
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Theorem 2.3 (`th:main`), assembly (block E7)

Luçon–Poquet, arXiv:1505.00497, Thm 2.3 and §2.6.
-/

@[expose] public section

noncomputable section

namespace Kuramoto

open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal

variable {P : Params}

namespace Scheme

variable {δ : ℝ} {D : ProfileData P} (I : LinearInputs P δ D) (Q : SmoothQ I.prof) (S : Scheme (Hd P))

theorem hrec_of_inputs' (K : BlockConsts)
    (hq : ∀ ψ, S.q ψ = rotH P ψ Q.q0) (hp : ∀ ψ u, S.p ψ u = -(I.prof.pCLM (-1) ψ u))
    (hCP : I.prof.CPs ≤ K.CP)
    (hCrec : I.prof.LPs * S.Cproj + 3 * I.prof.CPs * ‖Q.c0‖ * S.Cproj ^ 2 ≤ K.Crec) :
    ∀ n, 1 ≤ n → n + 1 ≤ S.nτ → n ≤ S.nf → ‖S.nu (n + 1) 0‖ ≤
      K.CP * ‖S.nu n S.T‖ + K.Crec * (‖S.nu n S.T‖ + ‖S.nu n 0‖) ^ 2 := by
  intro n h1 hn hnf
  have hnτ : n < S.nτ := by omega
  have hTm : S.T ∈ Icc (0 : ℝ) S.T := ⟨S.T_pos.le, le_rfl⟩
  have h0m : (0 : ℝ) ∈ Icc (0 : ℝ) S.T := ⟨le_rfl, S.T_pos.le⟩
  have hT := (norm_nu_lt S h1 (by omega) hnτ hTm).le
  have h0 := (norm_nu_lt S h1 (by omega) hnτ h0m).le
  have hj := psi_jump_le S h1 hn h0 hT
  have hrc := nu_recentre S h1 hn
  have key := Ps_nu_succ_zero I S hp h1 hn hT
  rw [hq, hq] at hrc
  have hb := Ps_recentre I.prof Q (S.psi n) (S.psi (n - 1)) (S.nu n S.T)
  have hν' : S.nu (n + 1) 0 = I.prof.Ps (-1) (S.psi n)
      (rotH P (S.psi (n - 1)) Q.q0 + S.nu n S.T - rotH P (S.psi n) Q.q0) := by
    rw [← hrc, key]
  rw [hν']
  set a := ‖S.nu n 0‖
  set b := ‖S.nu n S.T‖
  have ha : 0 ≤ a := norm_nonneg _
  have hb0 : 0 ≤ b := norm_nonneg _
  have hΔ : |S.psi n - S.psi (n - 1)| ≤ S.Cproj * (b + a) := hj
  have hL := I.prof.LPs_nonneg
  have hc := I.prof.CPs_nonneg
  have hC := S.Cproj_nonneg
  have hD0 := abs_nonneg (S.psi n - S.psi (n - 1))
  have s1 : I.prof.LPs * |S.psi n - S.psi (n - 1)| * b ≤ I.prof.LPs * S.Cproj * (a + b) ^ 2 := by
    calc _ ≤ I.prof.LPs * (S.Cproj * (b + a)) * b := by gcongr
      _ ≤ I.prof.LPs * (S.Cproj * (b + a)) * (a + b) := by gcongr; linarith
      _ = _ := by ring
  have s2 : 3 * I.prof.CPs * ‖Q.c0‖ * |S.psi n - S.psi (n - 1)| ^ 2 ≤
      3 * I.prof.CPs * ‖Q.c0‖ * S.Cproj ^ 2 * (a + b) ^ 2 := by
    have : |S.psi n - S.psi (n - 1)| ^ 2 ≤ (S.Cproj * (b + a)) ^ 2 := pow_le_pow_left₀ hD0 hΔ 2
    calc _ ≤ 3 * I.prof.CPs * ‖Q.c0‖ * (S.Cproj * (b + a)) ^ 2 := by gcongr
      _ = _ := by ring
  have s3 : I.prof.CPs * b ≤ K.CP * b := by gcongr
  have s4 : K.Crec * (b + a) ^ 2 ≥ (I.prof.LPs * S.Cproj + 3 * I.prof.CPs * ‖Q.c0‖ * S.Cproj ^ 2) *
      (a + b) ^ 2 := by
    rw [add_comm b a]; gcongr
  nlinarith



/-- `ψ_0 = proj_{a_0} μ(t_0)`. -/
lemma psi_zero_eq (S : Scheme (Hd P)) : S.psi 0 = S.proj S.a0 (S.μ S.t0) := by
  have := psi_pred_eq S (n := 1) le_rfl (one_le_nτ S)
  simp only [Nat.sub_self] at this
  rw [this, gam_zero]

/-- Re-projecting `μ(T_n)` with the hint `ψ_n` returns `ψ_n` (unstopped block `n`, `μ(T_n)` in the
tube around `q_{ψ_n}`). -/
lemma proj_psi_fix (S : Scheme (Hd P)) {n : ℕ} (hn : n + 1 ≤ S.nτ)
    (h : ‖S.μ (S.Tn n) - S.q (S.psi n)‖ ≤ S.σ) :
    S.proj (S.psi n) (S.μ (S.Tn n)) = S.psi n := by
  have e : S.psi n = S.gam n := by
    have := psi_pred_eq S (n := n + 1) (by omega) hn
    simpa using this
  rw [e] at h ⊢
  exact gam_fix S n h

/-- `ν_{1,0} = μ(t_0) - q_{ψ_0}`. -/
lemma nu_one_zero (S : Scheme (Hd P)) : S.nu 1 0 = S.μ S.t0 - S.q (S.psi 0) := by
  have := nu_zero S 1
  rw [min_eq_left (one_le_nτ S)] at this
  simpa [Tn_zero] using this

/-- `ν_{n,0} = μ(T_{n-1}) - q_{ψ_{n-1}}` for an unstopped block. -/
lemma nu_n_zero (S : Scheme (Hd P)) {n : ℕ} (hn : n ≤ S.nτ) :
    S.nu n 0 = S.μ (S.Tn (n - 1)) - S.q (S.psi (n - 1)) := by
  rw [nu_zero, min_eq_left hn]

end Scheme

/-! ### Empirical measures as elements of `Hd` -/

section Emp

variable {δ : ℝ} {w : ℕ → Idx P.d} {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ]

open Classical in
/-- `μ_{N,s}(ω) ∈ H^{-1}_d` (`0` if some class is empty, which never happens for large `N`). -/
def muN (S : ParticleSystem P δ w N μ) (s : ℝ) (ω : Ω) : Hd P :=
  if h : ∀ k, 0 < classCount P w N k then
    (empiricalVec (P := P) (w := w) (N := N) (S.φ s.toNNReal ω) h).toHd P neg_one_lt else 0

end Emp

/-! ### `LinearTheory` (C2–C4, C5, C6, C7, B3) -/

/-- **The smooth profile `q_0`, concretely** (no free data): `q_0 = funH(-1)(q)`,
`b_0 = -funH(-1)(∂_θ q) = -∂_θ q_0`, `c_0 = funH(-1)(∂_θ² q)`, with `c = -1`
(`b_0 = c • dq(-1)`). -/
def LinearInputsFor.Q {δ r : ℝ} {hr : SelfCons P δ r} {V : V0Data P δ r} (I : LinearInputsFor P δ r hr V) : SmoothQ I.prof where
  q0 := funH P (-1) (qvec P δ (2 * P.K * r)) (smoothPer_qvec δ _)
  b0 := funH P (-1) (fun k θ => (-1 : ℝ) * _root_.deriv (qvec P δ (2 * P.K * r) k) θ)
    (fun k => SPer.const_mul (-1) (smoothPer_dqvec (P := P) δ (2 * P.K * r) k))
  c0 := funH P (-1) (fun k => _root_.deriv (_root_.deriv (qvec P δ (2 * P.K * r) k)))
    (fun k => SPer.deriv (smoothPer_dqvec (P := P) δ (2 * P.K * r) k))
  c := -1
  hb0 := fun k n => by
    have hq := smoothPer_qvec (P := P) δ (2 * P.K * r)
    have hd := smoothPer_dqvec (P := P) δ (2 * P.K * r)
    erw [funH_apply (fun k => SPer.const_mul (-1) (hd k)) (-1) k n, funH_apply hq (-1) k n,
      fc_const_mul, fc_deriv (hq k)]
    simp only [freq]
    push_cast; ring
  hc0 := fun k n => by
    have hq := smoothPer_qvec (P := P) δ (2 * P.K * r)
    have hd := smoothPer_dqvec (P := P) δ (2 * P.K * r)
    erw [funH_apply (fun k => SPer.deriv (hd k)) (-1) k n,
      funH_apply (fun k => SPer.const_mul (-1) (hd k)) (-1) k n,
      fc_const_mul, fc_deriv (hd k)]
    simp only [freq]
    push_cast; ring
  b0_eq := by
    rw [I.dq_eq]
    exact (funH_smul (smoothPer_dqvec (P := P) δ (2 * P.K * r)) (-1) (-1)).trans
      (Complex.coe_smul _ _)

/-- `1 ≤ C_P^s = 1 + ‖v_0‖ ‖∂q‖`. -/
lemma ProfileData.one_le_CPs (D : ProfileData P) : 1 ≤ D.CPs := by
  unfold ProfileData.CPs
  have := mul_nonneg (norm_nonneg (D.v0 1)) (norm_nonneg (D.dq (-1)))
  linarith

namespace LinearInputsFor

variable {δ r : ℝ} {hr : SelfCons P δ r} {V : V0Data P δ r} (I : LinearInputsFor P δ r hr V)

/-- The constant `C_L` of the block estimates, *constructed* from the T1 constants: it dominates
`C_L` of (2.16), `C_adj(1/2, 0)`, and half the norm bound `max 1 C_L * C_P + (C_P - 1)` of `e^{tL}`. -/
def blockCL : ℝ :=
  max (max 1 I.CL) (max (I.Cadj (1 / 2) 0) ((max 1 I.CL * I.prof.CPs + (I.prof.CPs - 1)) / 2))

/-- The constant of `eq:bound_D`. -/
def blockCD (_I : LinearInputsFor P δ r hr V) : ℝ :=
  max 0 (4 * Nonlin.CJ P * ‖funH P (-1) (qvec P δ (2 * P.K * r)) (smoothPer_qvec δ _)‖ *
    Nonlin.CQ P 0 (qvec P δ (2 * P.K * r)) (smoothPer_qvec δ _))

/-- The constant of `eq:bound_R_psi_n`. -/
def blockCR (_I : LinearInputsFor P δ r hr V) : ℝ :=
  max 0 (4 * Nonlin.CJ P * (‖funH P (-1) (qvec P δ (2 * P.K * r)) (smoothPer_qvec δ _)‖ +
    Nonlin.CQ P (-1) (qvec P δ (2 * P.K * r)) (smoothPer_qvec δ _) + 1))

/-- The constant `C_rec`. -/
def blockCrec : ℝ :=
  max 0 (I.prof.LPs * (2 * ‖I.prof.v0 1‖) + 3 * I.prof.CPs * ‖I.Q.c0‖ * (2 * ‖I.prof.v0 1‖) ^ 2)

lemma one_le_blockCL : 1 ≤ I.blockCL := (le_max_left 1 I.CL).trans (le_max_left _ _)

/-- The block length: `T` with `e^{-γ_L T} ≤ 1/(4 C_L C_P)` (`eq:hyp_bound_T`), `T ≥ 1`. -/
def blockT : ℝ := max 1 (Real.log (4 * I.blockCL * I.prof.CPs) / I.γL)

/-- **The constants `C_L, γ, C_D, C_R, C_P, C_rec, T, r_0` of the block estimates, constructed from
the T1 data** (no free choice): `C_P = C_P^s`, `γ = γ_L`, `T = max 1 (log (4 C_L C_P) / γ_L)`. -/
def blockConsts : BlockConsts where
  CL := I.blockCL
  γ := I.γL
  CD := I.blockCD
  CR := I.blockCR
  CP := I.prof.CPs
  Crec := I.blockCrec
  T := I.blockT
  r0 := 1
  one_le_CL := I.one_le_blockCL
  r0_pos := one_pos
  γ_nonneg := I.γL_pos.le
  CD_nonneg := le_max_left _ _
  CR_nonneg := le_max_left _ _
  CP_pos := lt_of_lt_of_le one_pos I.prof.one_le_CPs
  Crec_nonneg := le_max_left _ _
  one_le_T := le_max_left _ _
  hyp_bound_T := by
    have hCP := I.prof.one_le_CPs
    have hCL := I.one_le_blockCL
    have hx : 0 < 4 * I.blockCL * I.prof.CPs := by positivity
    have hg := I.γL_pos
    have h1 : Real.log (4 * I.blockCL * I.prof.CPs) ≤ I.γL * I.blockT := by
      have : Real.log (4 * I.blockCL * I.prof.CPs) / I.γL ≤ I.blockT := le_max_right _ _
      rw [div_le_iff₀ hg] at this; linarith
    calc Real.exp (-(I.γL * I.blockT)) ≤ Real.exp (-Real.log (4 * I.blockCL * I.prof.CPs)) :=
          Real.exp_le_exp.2 (by linarith)
      _ = 1 / (4 * I.blockCL * I.prof.CPs) := by rw [Real.exp_neg, Real.exp_log hx, one_div]

end LinearInputsFor

/-- **Linear theory at a fixed `δ`** (paper: §2.3, §2.5, Appendices B, C).
Fields:
* `I` — `LinearInputsFor`: the semigroup estimates (2.16), (2.17)=(B.14), (B.15), (B.10)–(B.12)
  [C2–C4], their link with `L_δ`, `L*_δ`, `∂q`, `v_0` [C1/C4];
* `adj` — `AdjSup`: smoothness of `e^{tL*}h` and the increment bound on `∂_θ e^{tL*}h` [C4, D5];
* `Q` — `SmoothQ`: `q_0 ∈ H^{-1}` with two more derivatives, `∂_ψ q_ψ = R_ψ b_0` [B4, C5];
* `pd` — `ProjData`: `q_ψ`, `p_ψ`, `proj_M`, `σ`, `C_proj` (Lemma 2.8) [C6];
* `K` — `BlockConsts`: `C_L, γ, C_D, C_R, C_P, C_rec, T, r_0`, with `e^{-γ T} ≤ 1/(4 C_L C_P)`
  (`eq:hyp_bound_T`) [C2–C4];
* `Cp`, `firstOrder` — `Scheme.FirstOrder`: Lemma C.1, first-order expansion of `proj_M` [C6];
* `pd_q`, `pd_p`, `hCP`, `hCrec` — `q_ψ = R_ψ q_0`, `p_ψ = -Re ⟨R_ψ v_0, ·⟩`, and the constants
  `C_P`, `C_rec` dominate those of the smoothness estimates [C5];

The "`ε₀` small, `N` large" conditions (`Small`, `HalfSmall` of the paper's §6 and `σ`-conditions)
are not a field: they follow from `K`, `‖b_0‖`, `C_proj`, `σ` alone (`small_of_consts`). -/
structure LinearAt (P : Params) (δ r : ℝ) (hr : SelfCons P δ r) where
  /-- **T1**: the kernel vector of `L*` (unnormalised; `v_0` and the profile data are built from it). -/
  V : V0Data P δ r
  I : LinearInputsFor P δ r hr V
  adj : Moments.AdjSup I
  /-- **T1 trust boundary** ([21], Henry): strong continuity of `τ ↦ e^{τ L_0} u` on `[0,∞)`. -/
  Tcont : ∀ u : Hd P, ContinuousOn (fun τ : ℝ => I.T (-1) 0 τ u) (Ici 0)

namespace LinearAt

variable {δ r : ℝ} {hr : SelfCons P δ r} (LA : LinearAt P δ r hr)

/-- The block constants, constructed from the T1 data `LA.I` (`LinearInputsFor.blockConsts`). -/
abbrev K : BlockConsts := LA.I.blockConsts

theorem hCP : LA.I.prof.CPs ≤ LA.K.CP := le_rfl

theorem hCL : LA.I.Cadj (1 / 2) 0 ≤ LA.K.CL :=
  (le_max_left _ _).trans (le_max_right _ _)

theorem hCrec0 : LA.I.prof.LPs * (2 * ‖LA.I.prof.v0 1‖) +
    3 * LA.I.prof.CPs * ‖LA.I.Q.c0‖ * (2 * ‖LA.I.prof.v0 1‖) ^ 2 ≤ LA.K.Crec :=
  le_max_right _ _

theorem hCL1 : LA.I.CL ≤ LA.K.CL := (le_max_right 1 LA.I.CL).trans (le_max_left _ _)

theorem hγ1 : LA.K.γ ≤ LA.I.γL := le_rfl

theorem hCU : max 1 LA.I.CL * LA.I.prof.CPs + (LA.I.prof.CPs - 1) ≤ 2 * LA.K.CL := by
  have : (max 1 LA.I.CL * LA.I.prof.CPs + (LA.I.prof.CPs - 1)) / 2 ≤ LA.K.CL :=
    (le_max_right _ _).trans (le_max_right _ _)
  linarith

theorem hCD : 4 * Nonlin.CJ P * ‖funH P (-1) (qvec P δ (2 * P.K * r)) (smoothPer_qvec δ _)‖ *
    Nonlin.CQ P 0 (qvec P δ (2 * P.K * r)) (smoothPer_qvec δ _) ≤ LA.K.CD := le_max_right _ _

theorem hCR : 4 * Nonlin.CJ P * (‖funH P (-1) (qvec P δ (2 * P.K * r)) (smoothPer_qvec δ _)‖ +
    Nonlin.CQ P (-1) (qvec P δ (2 * P.K * r)) (smoothPer_qvec δ _) + 1) ≤ LA.K.CR := le_max_right _ _

/-- The smooth profile data, built from `I` (`LinearInputsFor.Q`). -/
abbrev Q : SmoothQ LA.I.prof := LA.I.Q

theorem Qc : LA.Q.c = -1 := rfl

/-- The projection data of Lemma 2.8, *constructed* (`Projection.lean`): `q_ψ = R_ψ q_0`,
`p_ψ = -pCLM(-1) ψ`, hint-based `proj_M`, `σ`, `C_proj = 2‖v_0‖`. -/
def pd : ProjData (Hd P) := projData LA.I.prof LA.Q LA.Qc

/-- The constant of the first-order expansion of `proj_M` (Lemma C.1). -/
def Cp : ℝ := ProjCon.Cp1 LA.I.prof LA.Q

theorem Cp_nonneg : 0 ≤ LA.Cp := ProjCon.Cp1_nonneg _ _

/-- The constants of `K` for blocks of length `2T`: the block bounds of step 3 (block length
`T̂ ∈ [T, 2T]`) hold uniformly with these constants. -/
def K2 : BlockConsts := LA.K.withT (2 * LA.K.T) (by linarith [LA.K.one_le_T])

/-- `ñ_f`: the number of blocks of step 2. -/
def n2 (ε₀ : ℝ) (N : ℕ) : ℕ :=
  nfTilde ((1 + ‖LA.Q.b0‖ * LA.pd.Cproj) * ε₀) (rhoN N)

theorem small_of_K2 {ε η : ℝ} (h : LA.K2.Small ε η) : LA.K.Small ε η :=
  BlockConsts.Small.of_le_T LA.K (le_refl _) (by linarith [LA.K.one_le_T]) _ h

/-- Lemma C.1: `proj_M(q_ψ + h) = ψ + p_ψ(h) + O(‖h‖²)`. -/
theorem firstOrder : Scheme.FirstOrder LA.pd LA.Cp := projData_firstOrder _ _ _

theorem pd_q (ψ : ℝ) : LA.pd.q ψ = rotH P ψ LA.Q.q0 := rfl

/-- `proj_M(q_a) = a` (Lemma 2.8). -/
theorem pd_proj_q (a : ℝ) : LA.pd.proj a (LA.pd.q a) = a := projData_proj_q _ _ LA.Qc a

theorem pd_p (ψ : ℝ) (u : Hd P) : LA.pd.p ψ u = -(LA.I.prof.pCLM (-1) ψ u) := rfl

theorem pd_proj_eq : LA.pd.proj = projFn LA.I.prof LA.Q := rfl

/-- `(a, y) ↦ proj_a(Φ y)` is Borel for a continuous parametrisation `Φ` (`Projection.lean`). -/
theorem measurable_pd_proj {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y] {Φ : Y → Hd P} (hΦ : Continuous Φ) :
    Measurable fun p : ℝ × Y => LA.pd.proj p.1 (Φ p.2) := by
  rw [pd_proj_eq]; exact measurable_projFn_comp _ _ LA.Qc hΦ

theorem continuous_pd_q : Continuous LA.pd.q := by
  have : LA.pd.q = fun ψ => rotH P ψ LA.Q.q0 := funext LA.pd_q
  rw [this]
  refine (LipschitzWith.of_dist_le_mul (K := ‖LA.Q.b0‖₊) fun x y => ?_).continuous
  rw [dist_eq_norm, Real.dist_eq, coe_nnnorm]
  exact norm_rotH_q_sub_le LA.Q x y

theorem hCrec : LA.I.prof.LPs * LA.pd.Cproj + 3 * LA.I.prof.CPs * ‖LA.Q.c0‖ * LA.pd.Cproj ^ 2 ≤
    LA.K.Crec := LA.hCrec0

attribute [irreducible] pd Cp

end LinearAt

/-- The data `(r₀, r_δ, δ₀, C₀)` of the stationary branch [LP, Lemma D.1]. -/
structure BranchData (P : Params) where
  r₀ : ℝ
  rδ : ℝ → ℝ
  δ₀ : ℝ
  C₀ : ℝ

/-- The branch properties of `exists_branch_C2`: `δ₀ > 0`, `r₀ > 0` is the fixed point
`r₀ = Ψ(2Kr₀)`, `r_0 = r₀` at `δ = 0`, and `|r_δ - r₀| ≤ C₀ δ²` on `(-δ₀, δ₀)` [B3]. -/
def IsBranch (P : Params) (B : BranchData P) : Prop :=
  0 < B.δ₀ ∧ 0 < B.r₀ ∧ B.r₀ = Ψ (2 * P.K * B.r₀) ∧ B.rδ 0 = B.r₀ ∧
    (∀ δ ∈ Ioo (-B.δ₀) B.δ₀, SelfCons P δ (B.rδ δ)) ∧
    ∀ δ ∈ Ioo (-B.δ₀) B.δ₀, |B.rδ δ - B.r₀| ≤ B.C₀ * δ ^ 2

theorem exists_isBranch (P : Params) (hK : 1 < P.K) : ∃ B : BranchData P, IsBranch P B := by
  obtain ⟨r₀, hr₀, hfix, δ₀, hδ₀, rδ, h0, -, hsc, -, C₀, hC₀⟩ := exists_branch_C2 P hK
  exact ⟨⟨r₀, rδ, δ₀, C₀⟩, hδ₀, hr₀, hfix, h0, fun δ hδ => (hsc δ hδ).2, hC₀⟩

/-- The stationary branch used by the linear theory: a choice from `exists_isBranch`. -/
noncomputable def stBranch (P : Params) (hK : 1 < P.K) : BranchData P :=
  Classical.choose (exists_isBranch P hK)

/-- The chosen branch satisfies `IsBranch` (proved, not assumed). -/
theorem stBranch_spec (P : Params) (hK : 1 < P.K) : IsBranch P (stBranch P hK) :=
  Classical.choose_spec (exists_isBranch P hK)

/-- The branch value solves the self-consistency equation, for `|δ| < δ₀`. -/
theorem stBranch_selfCons (P : Params) (hK : 1 < P.K) (δ : ℝ) (h1 : -(stBranch P hK).δ₀ < δ)
    (h2 : δ < (stBranch P hK).δ₀) : SelfCons P δ ((stBranch P hK).rδ δ) :=
  (stBranch_spec P hK).2.2.2.2.1 δ ⟨h1, h2⟩

/-- **`LinearTheory`**: the linear theory for all small `δ`.
* `hK` — the standing assumption `K > 1` (a source premise, a parameter; it fixes the branch `stBranch P hK`);
* `δ₁`, `lin δ` — the per-`δ` data `LinearAt P δ (r_δ)` for `|δ| < δ₁` on the branch `r_δ` of
  `stBranch` [C2–C6]; the branch properties `r₀_pos`, `r₀_fix`, `rδ_zero`, `branch_bound` are
  theorems (`stBranch_spec`);
* `v0_lip` — `‖v_0(δ) - v_0(0)‖_1 ≤ C_v |δ|` [C7, consequence of C2–C4];
* `ker0` — T1: `ker L₀*` mod constants is 1-D; `P0Explicit` (`p_0(∂U) = p0formula U`) is then a theorem
  (`p0Explicit_of_ker`). -/
structure LinearTheory (P : Params) (hK : 1 < P.K) where
  δ₁ : ℝ
  δ₁_pos : 0 < δ₁
  δ₁_le : δ₁ ≤ (stBranch P hK).δ₀
  lin : ∀ δ : ℝ, (h : |δ| < δ₁) →
    LinearAt P δ ((stBranch P hK).rδ δ) (stBranch_selfCons P hK δ
      (by have := abs_lt.1 h; linarith) (by have := abs_lt.1 h; linarith))
  Cv : ℝ
  Cv_nonneg : 0 ≤ Cv
  v0_lip : ∀ δ (h : |δ| < δ₁), ‖(lin δ h).I.prof.v0 1 - (lin 0 (by simpa using δ₁_pos)).I.prof.v0 1‖ ≤
    Cv * |δ|
  /-- **T1 trust boundary** ([21], LP Prop. A_self_adjoint): `ker L₀*` modulo constants is 1-D. -/
  ker0 : Ladj0Ker1 P (stBranch P hK).r₀

/-! ### The events and the stochastic inputs -/

/-- The number of blocks `n_f = ⌊√N (t_f + 1 - t_0^N)/T⌋`, with `√N t_0^N = t0 N`
(we use `t_f + 1` so that every `t ≤ t_f` lies in a block `< n_f`). -/
def nfN (T tf : ℝ) (t0 : ℕ → ℝ) (N : ℕ) : ℕ := ⌊(Real.sqrt N * (tf + 1) - t0 N) / T⌋₊

/-- The noise `Z_{n,T}` tested against `p_{ψ_{n-1}}`: `z_n = p_{ψ_{n-1}}(Z_{n,T})` [LP, (5.17)]. -/
def zN {Ω : Type*} {δ r : ℝ} {hr : SelfCons P δ r} (LA : LinearAt P δ r hr) (ψn : ℕ → Ω → ℝ) (Zn : ℕ → ℝ → Ω → Hd P)
    (j : ℕ) (ω : Ω) : ℝ :=
  -(LA.I.prof.pCLM (-1) (ψn (j - 1) ω) (Zn j LA.K.T ω))

/-- **The block noise `Z_{n,t}`** of [LP, `eq:noise_Znt`], defined from the particle system:
the stochastic convolution of block `n` restarts at `T_{n-1} = t0N + (n-1) T` and is taken in the
frame of the phase `ψ_{n-1}` (`blockNoiseA`, Fourier coordinates `Z_{n,t}(h_l)`). -/
def ZnOf {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {δ r : ℝ} {hr : SelfCons P δ r} {V : V0Data P δ r}
    {w : ℕ → Idx P.d} {N : ℕ} {I : LinearInputsFor P δ r hr V} (A : Moments.AdjSmooth I)
    (S : ParticleSystem P δ w N μ) (t0N T : ℝ) (ψn : ℕ → Ω → ℝ) (n : ℕ) (t : ℝ) (ω : Ω) : Hd P :=
  blockNoiseA A S (t0N + ((n - 1 : ℕ) : ℝ) * T) (ψn (n - 1) ω) ω t

/-- The bad noise event of Prop. 4.1 for one block (the event whose probability
`prop41_Z` bounds). -/
def noiseEv {δ r : ℝ} {hr : SelfCons P δ r} {V : V0Data P δ r} {w : ℕ → Idx P.d} {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {I : LinearInputsFor P δ r hr V} (A : Moments.AdjSup I)
    (S : ParticleSystem P δ w N μ) (h : ℕ → Idx P.d → ℝ → ℝ) (T : ℝ) : Set Ω :=
  {ω | ∃ t ∈ Icc (0 : ℝ) T, ENNReal.ofReal ((Real.sqrt (T / N) * (N : ℝ) ^ zeta) ^ 2) <
        ⨆ k : ℕ, ENNReal.ofReal (∑ l ∈ Finset.range k,
          Moments.Zproc A.toAdjSmooth S (h l) t.toNNReal ω ^ 2)}

/-- **`StochasticInputs`** (paper §3–§5): the particle systems and the start times.
* `sys` — the particle systems `(N ↦ (B^i_j, φ^i_j))` [D1, proved: `ParticleSystem`];
* the Itô interface of `sys N` (`StochasticInputs.ito`, the augmented natural filtration), the
  restarted systems (`sysR`, `sysR_B`, `sysR_φ`), their Itô interfaces (`itoR`, `itoR_ℱ`) and vector
  (Pinelis) forms (`itoVecR`) are all *constructed* (T2, proved: `T2/*.lean`), not assumed;
* the Fourier basis of `H^1_d` is `stdBasis` (`Basis.lean`: `stdBasis_hon`, `stdBasis_htot`), and
  the pathwise continuity of every coordinate `t ↦ Z_t(h_l)` is `ae_continuous_Zproc` (both proved);
* the phases `ψ_{n-1}` of §2.6 are *not* a field: they are a parameter `ψ` (a family
  `ℕ → ℕ → Ω → ℝ`, `ψ N i` measurable for `𝒢 N i`), concretely the scheme phases `PDEInput.ψn`; the
  noises `Z_{n,t}` are *defined* from `sys` and `ψ` (`ZnOf`, `StochasticInputs.Zn`);
* `𝒢 N i = ℱ_{t0 N + i T}` (defined), and the facts `hz`, `hL2`, `hcen`, `hvar` of D6 are theorems
  (`Conditioning.lean`);
* `t0_eq` — the start times: `√N t_0^N = t0 N = C0 log N`. -/
structure StochasticInputs {Ω : Type*} [m : MeasurableSpace Ω] {δ r : ℝ} {hr : SelfCons P δ r} (w : ℕ → Idx P.d)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (LA : LinearAt P δ r hr) (tf : ℝ) (t0 : ℕ → ℝ)
    (C0 : ℝ) where
  sys : ∀ N : ℕ, ParticleSystem P δ w N μ
  /-- The start times are `√N t_0^N = t0 N = C0 log N` (a definition, not an estimate). -/
  t0_eq : ∀ N : ℕ, t0 N = C0 * Real.log N
  C0_nonneg : 0 ≤ C0
  tf_nonneg : 0 ≤ tf

namespace StochasticInputs

variable {Ω : Type*} [m : MeasurableSpace Ω] {δ r : ℝ} {hr : SelfCons P δ r} {w : ℕ → Idx P.d} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {LA : LinearAt P δ r hr} {tf : ℝ} {t0 : ℕ → ℝ} {C0 : ℝ}
  (SI : StochasticInputs w μ LA tf t0 C0)

/-- The Itô interface of `sys N` (augmented natural filtration; T2, proved). -/
def ito (N : ℕ) : Ito.ItoInterface (SI.sys N) := Ito.aug (SI.sys N)

/-- The system restarted at the deterministic time `a ≥ 0` and shifted by an `ℱ_a`-measurable phase. -/
def sysR (N : ℕ) (a : ℝ) (ψ : Ω → ℝ) (ha : 0 ≤ a) (hψ : Measurable[(SI.ito N).ℱ a.toNNReal] ψ) :
    ParticleSystem P δ w N μ :=
  restart (SI.sys N) a ψ ha hψ

theorem sysR_B (N : ℕ) (a : ℝ) (ψ : Ω → ℝ) (ha : 0 ≤ a) (hψ : Measurable[(SI.ito N).ℱ a.toNNReal] ψ)
    (j : Fin N) (t : ℝ≥0) (ω : Ω) : (SI.sysR N a ψ ha hψ).B j t ω =
      (SI.sys N).B j ((a + (t : ℝ)).toNNReal) ω - (SI.sys N).B j a.toNNReal ω :=
  restart_B (SI.sys N) j t ω

theorem sysR_φ (N : ℕ) (a : ℝ) (ψ : Ω → ℝ) (ha : 0 ≤ a) (hψ : Measurable[(SI.ito N).ℱ a.toNNReal] ψ)
    (s : ℝ≥0) (ω : Ω) : (SI.sysR N a ψ ha hψ).φ s ω = xsh (SI.sys N) a (ψ ω) ω s :=
  restart_φ (SI.sys N) s ω

/-- The Itô interface of the restarted system (shifted filtration `ℱ_{a+t}`; T2, proved). -/
def itoR (N : ℕ) (a : ℝ) (ψ : Ω → ℝ) (ha : 0 ≤ a) (hψ : Measurable[(SI.ito N).ℱ a.toNNReal] ψ) :
    Ito.ItoInterface (SI.sysR N a ψ ha hψ) :=
  Ito.ofFiltration _ (T2.FiltData.restart (SI.sys N) a ψ ha hψ)

theorem itoR_ℱ (N : ℕ) (a : ℝ) (ψ : Ω → ℝ) (ha : 0 ≤ a) (hψ : Measurable[(SI.ito N).ℱ a.toNNReal] ψ)
    (t : ℝ≥0) : (SI.itoR N a ψ ha hψ).ℱ t = (SI.ito N).ℱ ((a + (t : ℝ)).toNNReal) := rfl

theorem itoVecR (N : ℕ) (a : ℝ) (ψ : Ω → ℝ) (ha : 0 ≤ a) (hψ : Measurable[(SI.ito N).ℱ a.toNNReal] ψ) :
    Moments.ItoVec (SI.itoR N a ψ ha hψ) :=
  T2.itoVec_of_system _


include SI in
theorem t0_le (N : ℕ) : t0 N ≤ C0 * Real.log N := (SI.t0_eq N).le

include SI in
theorem t0_nonneg (N : ℕ) : 0 ≤ t0 N := by
  rw [SI.t0_eq N]; exact mul_nonneg SI.C0_nonneg (Real.log_natCast_nonneg N)

/-- `𝒢_i = ℱ_{T_i}` with `T_i = t0 N + i T`. -/
def 𝒢 (N : ℕ) : Filtration ℕ m where
  seq i := (SI.ito N).ℱ ((t0 N + (i : ℝ) * LA.K.T).toNNReal)
  mono' i j hij := (SI.ito N).ℱ.mono (Real.toNNReal_le_toNNReal (by
    have : (i : ℝ) ≤ j := by exact_mod_cast hij
    have := LA.K.one_le_T
    nlinarith))
  le' i := (SI.ito N).ℱ.le _

/-- The start `T_{n-1} = t0 N + (n-1) T` of block `n`. -/
def aN (_SI : StochasticInputs w μ LA tf t0 C0) (N n : ℕ) : ℝ := t0 N + ((n - 1 : ℕ) : ℝ) * LA.K.T

lemma aN_nonneg (N n : ℕ) : 0 ≤ SI.aN N n := by
  have := LA.K.one_le_T
  have := SI.t0_nonneg N
  unfold aN; positivity


/-- The system restarted at `T_{n-1}` with the phase `ψ_{n-1}` (`𝒢_{n-1}`-measurable). -/
def blockSys (ψ : ℕ → ℕ → Ω → ℝ) (hψ : ∀ N i, Measurable[SI.𝒢 N i] (ψ N i)) (N n : ℕ) : ParticleSystem P δ w N μ :=
  SI.sysR N (SI.aN N n) (ψ N (n - 1)) (SI.aN_nonneg N n) (hψ N (n - 1))

/-- Its Itô interface. -/
def blockIto (ψ : ℕ → ℕ → Ω → ℝ) (hψ : ∀ N i, Measurable[SI.𝒢 N i] (ψ N i)) (N n : ℕ) : Ito.ItoInterface (SI.blockSys ψ hψ N n) :=
  SI.itoR N (SI.aN N n) (ψ N (n - 1)) (SI.aN_nonneg N n) (hψ N (n - 1))

theorem blockIto_ℱ (ψ : ℕ → ℕ → Ω → ℝ) (hψ : ∀ N i, Measurable[SI.𝒢 N i] (ψ N i)) (N n : ℕ)
    (t : ℝ≥0) : (SI.blockIto ψ hψ N n).ℱ t = (SI.ito N).ℱ ((SI.aN N n + (t : ℝ)).toNNReal) :=
  SI.itoR_ℱ _ _ _ _ _ t

/-- Its vector form. -/
def blockVec (ψ : ℕ → ℕ → Ω → ℝ) (hψ : ∀ N i, Measurable[SI.𝒢 N i] (ψ N i)) (N n : ℕ) : Moments.ItoVec (SI.blockIto ψ hψ N n) :=
  SI.itoVecR N (SI.aN N n) (ψ N (n - 1)) (SI.aN_nonneg N n) (hψ N (n - 1))

/-- `Z_{n,t}` of the particle system `sys N`, restarted at `T_{n-1}` with phases `ψ` (`ZnOf`). -/
def Zn (ψ : ℕ → ℕ → Ω → ℝ) (N n : ℕ) (t : ℝ) (ω : Ω) : Hd P :=
  ZnOf LA.adj.toAdjSmooth (SI.sys N) (t0 N) LA.K.T (ψ N) n t ω

/-- `A^N` [LP, `eq:AN`]: no bad noise in any of the `n_f` blocks. -/
def Aev (ψ : ℕ → ℕ → Ω → ℝ) (N : ℕ) : Set Ω :=
  {ω | ∀ n, 1 ≤ n → n ≤ nfN LA.K.T tf t0 N → ∀ t ∈ Icc (0 : ℝ) LA.K.T,
    ‖SI.Zn ψ N n t ω‖ ≤ Real.sqrt (LA.K.T / N) * (N : ℝ) ^ zeta}

/-- `C^N`: the lifted angles have continuous paths (true almost surely, `ParticleSystem.solves`);
on it `s ↦ μ_{N,s}(ω)` is continuous (`continuous_muN_of_continuous_path`). -/
def Cev (N : ℕ) : Set Ω :=
  {ω | Continuous fun s : ℝ≥0 => (SI.sys N).φ s ω}

lemma measureReal_Cev_compl (N : ℕ) : μ.real (SI.Cev N)ᶜ = 0 := by
  have h : ∀ᵐ ω ∂μ, ω ∈ SI.Cev N := (SI.sys N).solves.mono fun ω hω => hω.1
  have h0 : μ (SI.Cev N)ᶜ = 0 := ae_iff.1 h
  simp [Measure.real, h0]

/-- The bad noise event of block `n`: `∃ t ≤ T, ‖Z_{n,t}‖ > √(T/N) N^ζ`. -/
def badEv (ψ : ℕ → ℕ → Ω → ℝ) (N n : ℕ) : Set Ω :=
  {ω | ∃ t ∈ Icc (0 : ℝ) LA.K.T, Real.sqrt (LA.K.T / N) * (N : ℝ) ^ zeta < ‖SI.Zn ψ N n t ω‖}

/-- **The generic block noise of a grid** `(a0, Tst, ψ)`: block `n` restarts at `a0 + (n-1) Tst` in
the frame of the phase `ψ (n-1)`. Used for the three schemes of §7 (steps 2, 3 and the main one). -/
def gridZ (N : ℕ) (a0 Tst : ℝ) (ψ : ℕ → Ω → ℝ) (n : ℕ) (t : ℝ) (ω : Ω) : Hd P :=
  blockNoiseA LA.adj.toAdjSmooth (SI.sys N) (a0 + ((n - 1 : ℕ) : ℝ) * Tst) (ψ (n - 1) ω) ω t

/-- The bad noise event of block `n` of the grid. -/
def gridBad (N : ℕ) (a0 Tst : ℝ) (ψ : ℕ → Ω → ℝ) (n : ℕ) : Set Ω :=
  {ω | ∃ t ∈ Icc (0 : ℝ) Tst, Real.sqrt (Tst / N) * (N : ℝ) ^ zeta < ‖SI.gridZ N a0 Tst ψ n t ω‖}

/-- **`Ã^N`**: no bad noise in any of the first `nf` blocks of the grid. -/
def gridA (N : ℕ) (a0 Tst : ℝ) (nf : ℕ) (ψ : ℕ → Ω → ℝ) : Set Ω :=
  {ω | ∀ n, 1 ≤ n → n ≤ nf → ∀ t ∈ Icc (0 : ℝ) Tst,
    ‖SI.gridZ N a0 Tst ψ n t ω‖ ≤ Real.sqrt (Tst / N) * (N : ℝ) ^ zeta}

lemma Aev_eq_gridA (ψ : ℕ → ℕ → Ω → ℝ) (N : ℕ) :
    SI.Aev ψ N = SI.gridA N (t0 N) LA.K.T (nfN LA.K.T tf t0 N) (ψ N) := rfl

/-- `Ω₂^N` [LP, (5.17)–(5.18)]: Doob's event. -/
def Ω2ev (ψ : ℕ → ℕ → Ω → ℝ) (N : ℕ) : Set Ω :=
  {ω | ∀ k ≤ nfN LA.K.T tf t0 N,
    |KuramotoLean.Doob.psum (zN LA (ψ N) (SI.Zn ψ N)) k ω| ≤ (N : ℝ) ^ (-1 / 4 + 2 * zeta)}

end StochasticInputs

/-- **`PDETheory`** (T3 trust boundary; LP Prop. 2.9 and §7 step 1, [21, Thm 2.2] with the stability of `M`
([21] Thm `th:M`)): the PDE/LLN input, stated for ALL initial data. There is `ε₀ᵀ > 0` such that for every
`p₀` with `dist(p₀, M) ≤ ε₀ᵀ` there are a phase `θ₀(p₀)` (the limit of the McKean–Vlasov solution from `p₀`
in `M_δ`, up to the phase) and, for every `ε₀ > 0`, a deterministic time `s₁(p₀, ε₀)` such that, for every
admissible disorder and every particle system with `μ_{N,0} → p₀` in probability,
`P(‖μ_{N,s₁} - q_{θ₀}‖ > ε₀) → 0`. -/
structure PDETheory.{u} {δ r : ℝ} {hr : SelfCons P δ r} (LA : LinearAt P δ r hr) where
  ε₀ : ℝ
  ε₀_pos : 0 < ε₀
  θ0 : Hd P → ℝ
  s₁ : Hd P → ℝ → ℝ
  s₁_nonneg : ∀ p0 ε, 0 ≤ s₁ p0 ε
  step1 : ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (w : ℕ → Idx P.d), Admissible P w → ∀ (S : ∀ N : ℕ, ParticleSystem P δ w N μ) (p0 : Hd P),
    (∃ ψ, ‖p0 - rotH P ψ LA.Q.q0‖ ≤ ε₀) →
    (∀ ε > 0, Tendsto (fun N : ℕ => μ.real {ω | ε ≤ ‖muN (S N) 0 ω - p0‖}) atTop (𝓝 0)) →
    ∀ ε₁ > 0, Tendsto (fun N : ℕ =>
      μ.real {ω | ε₁ < ‖muN (S N) (s₁ p0 ε₁) ω - rotH P (θ0 p0) LA.Q.q0‖}) atTop (𝓝 0)

/-- **`PDEInput`**: the output of `PDETheory` for a fixed `p₀` (paper §6 step 1), built in
`main_theorem` from the source premises `dist(p₀,M) ≤ ε₀` and `μ_{N,0} → p₀`:
* `θ0` — the phase `θ_0` (`proj_M(q_{θ_0}) = θ_0` is `LinearAt.pd_proj_q`, Lemma 2.8);
* `s₁`, `step1` — for every `ε₀ > 0`, a deterministic time `s₁(ε₀) ≥ 0` with
  `P(‖μ_{N,s₁} - q_{θ_0}‖ ≤ ε₀) → 1`. -/
structure PDEInput {Ω : Type*} [m : MeasurableSpace Ω] {δ r : ℝ} {hr : SelfCons P δ r} {w : ℕ → Idx P.d}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {LA : LinearAt P δ r hr} {tf : ℝ} {t0 : ℕ → ℝ}
    {C0 : ℝ} (SI : StochasticInputs w μ LA tf t0 C0) where
  θ0 : ℝ
  s₁ : ℝ → ℝ
  s₁_nonneg : ∀ ε₀, 0 ≤ s₁ ε₀
  step1 : ∀ ε₀ > 0, Tendsto (fun N : ℕ =>
    μ.real {ω | ε₀ < ‖muN (SI.sys N) (s₁ ε₀) ω - rotH P θ0 LA.Q.q0‖}) atTop (𝓝 0)

namespace PDEInput

variable {Ω : Type*} [m : MeasurableSpace Ω] {δ r : ℝ} {hr : SelfCons P δ r} {w : ℕ → Idx P.d} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {LA : LinearAt P δ r hr} {tf : ℝ} {t0 : ℕ → ℝ} {C0 : ℝ}
  {SI : StochasticInputs w μ LA tf t0 C0} (PI : PDEInput SI)

/-- `B^N`: at time `s₁(ε₀)` the empirical measure is `ε₀`-close to `q_{θ_0}`. -/
def Bev (ε₀ : ℝ) (N : ℕ) : Set Ω :=
  {ω | ‖muN (SI.sys N) (PI.s₁ ε₀) ω - rotH P PI.θ0 LA.Q.q0‖ ≤ ε₀}

end PDEInput

/-- **The pathwise realisation of the scheme at one sample point**:
three `Scheme`s (§6 step 2 from `s₁`; step 3; the main scheme from `t_0^N` on), their stopped
mild-equation data, and the identifications that connect them to the particle system:
* `hP*`, `hμ*` — they use `proj_M`, `q`, `p` of `LinearAt` and the path `s ↦ μ_{N,s}(ω)`;
* `ht2, ht3, ht, ht0, hnf2, hnf3, hnfS` — the time arithmetic of the gluing (`S3` starts where `S2`
  ends; the main scheme starts at the beginning of the last block of `S3`, where `‖ν_{n,0}‖ ≤ ρ`);
* `hS0id, hUid, hUint` — the semigroups of the stopped mild equation are `e^{tL_ψ}` [C2, D3];
* `hD` — the `D`-term of the mild equation is `D_{N,ψ,δ}` [A4, D3];
* `hψ`, `hZ` — the scheme's phase and noise are the random objects `ψ`, `Zn ψ` (`ψ` = the phases, `PDEInput.ψn`). -/
structure PathwiseData {Ω : Type*} [m : MeasurableSpace Ω] {δ r : ℝ} {hr : SelfCons P δ r} {w : ℕ → Idx P.d}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {LA : LinearAt P δ r hr} {tf : ℝ} {t0 : ℕ → ℝ}
    {C0 : ℝ} {SI : StochasticInputs w μ LA tf t0 C0} (PI : PDEInput SI) (ψ : ℕ → ℕ → Ω → ℝ) (ε₀ : ℝ) (N : ℕ)
    (ω : Ω) where
  S2 : Scheme (Hd P)
  S3 : Scheme (Hd P)
  S : Scheme (Hd P)
  /-- The step-3 block length `T̂ ∈ [T, 2T]` (LP §7, step 3). -/
  hT3 : LA.K.T ≤ S3.T
  hT3' : S3.T ≤ 2 * LA.K.T
  Dt2 : Scheme.StoppedData S2 LA.K (etaN N)
  Dt3 : Scheme.StoppedData S3 (LA.K.withT S3.T hT3) (etaN N)
  Dt : Scheme.StoppedData S LA.K (etaN N)
  hP2 : S2.toProjData = LA.pd
  hP3 : S3.toProjData = LA.pd
  hP : S.toProjData = LA.pd
  hμ2 : ∀ s, S2.μ s = muN (SI.sys N) s ω
  hμ3 : ∀ s, S3.μ s = muN (SI.sys N) s ω
  hμ : ∀ s, S.μ s = muN (SI.sys N) s ω
  ht2 : S2.t0 = PI.s₁ ε₀
  ht3 : S3.t0 = S2.Tn S2.nf
  ht : S.t0 = S3.Tn (S3.nf - 1)
  ht0 : S.t0 = t0 N
  hnf2 : S2.nf = nfTilde ((1 + ‖LA.Q.b0‖ * LA.pd.Cproj) * ε₀) (rhoN N)
  hnf3 : 1 ≤ S3.nf
  hnfS : S.nf = nfN LA.K.T tf t0 N
  /-- The phase hints of the three schemes: `θ_0` for the first, the last phase of the previous
  scheme for the others (so that the phases glue as real numbers). -/
  ha2 : S2.a0 = PI.θ0
  ha3 : S3.a0 = S2.psi S2.nf
  ha : S.a0 = S3.psi (S3.nf - 1)
  hS0id : ∀ n, 1 ≤ n → n ≤ S.nf → ∀ τ ∈ Icc (0 : ℝ) S.T, ∀ u,
    Dt.S0 n τ u = LA.I.T (-1) (S.psi (n - 1)) τ u
  hUid : ∀ n, 1 ≤ n → n ≤ S.nf → ∀ τ ∈ Icc (0 : ℝ) S.T, ∀ u,
    Dt.U n τ u = LA.I.T (-1) (S.psi (n - 1)) τ u
  hUint : ∀ n, 1 ≤ n → n ≤ S.nf →
    IntervalIntegrable (fun s => Dt.U n (S.T - s) (Dt.D n)) MeasureTheory.volume 0 S.T
  hD : ∀ n, 1 ≤ n → n ≤ S.nf → Dt.D n = Nonlin.DN P w N δ (2 * P.K * r) (S.psi (n - 1))
  hψ : ∀ i, i < S.nf → S.psi i = ψ N i ω
  hZ : ∀ n, 1 ≤ n → n ≤ S.nf → n ≤ S.nτ → Dt.Z n S.T = SI.Zn ψ N n S.T ω

/-! ### The pathwise assembly: Prop. 5.3 after §6 steps 2 and 3 -/

section Pathwise

variable {Ω : Type*} [m : MeasurableSpace Ω] {δ r : ℝ} {hr : SelfCons P δ r} {w : ℕ → Idx P.d} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {LA : LinearAt P δ r hr} {tf : ℝ} {t0 : ℕ → ℝ} {C0 : ℝ}
  {SI : StochasticInputs w μ LA tf t0 C0}

/-- The constant of Prop. 5.3 (with `t_f + 1`). -/
def C1 (LA : LinearAt P δ r hr) (tf Cb C0 : ℝ) : ℝ :=
  2 * LA.K.CL + ‖LA.Q.b0‖ * (1 + (tf + 1) / LA.K.T * (LA.Cp * (4 * LA.K.CL ^ 2) +
    ‖LA.I.prof.v0 1‖ * (LA.K.CL * (LA.K.T + 2 * Real.sqrt LA.K.T) *
      (LA.K.CR * (4 * LA.K.CL ^ 2 + 2 * LA.K.CL)))) + LA.K.T * Cb + 4 * Cb * C0)

/-- The error on the initial phase `|ψ_0 - θ_0|` after steps 2 and 3. -/
def phaseErr (LA : LinearAt P δ r hr) (C0 ε₀ : ℝ) (N : ℕ) : ℝ :=
  (C0 * Real.log N / LA.K.T) * (LA.pd.Cproj * (1 + 1 / (2 * LA.K.CP)) * rhoN N) +
    (LA.pd.Cproj * ε₀ + LA.pd.Cproj * (1 + 3 / (8 * LA.K.CP)) *
      (2 * ((1 + ‖LA.Q.b0‖ * LA.pd.Cproj) * ε₀)))

/-- The total error bound. -/
def totalErr (LA : LinearAt P δ r hr) (tf Cb C0 ε₀ : ℝ) (N : ℕ) : ℝ :=
  C1 LA tf Cb C0 * (N : ℝ) ^ (-1 / 4 + 2 * zeta) + ‖LA.Q.b0‖ * phaseErr LA C0 ε₀ N

/-- The linear form `b` at `δ` [LP, `eq:drift_b`]: `b(ξ) = -Re p_0(D_δ(ξ))`. -/
def bFun (LA : LinearAt P δ r hr) (ξ : Idx P.d → ℝ) : ℝ :=
  Nonlin.driftB LA.I.toLinearInputs (qvec P δ (2 * P.K * r)) (smoothPer_qvec δ _) ξ

/-- The drift `b(ξ_N)` at `δ`. -/
def bN (LA : LinearAt P δ r hr) (w : ℕ → Idx P.d) (N : ℕ) : ℝ := bFun LA (xi P w N)

set_option maxHeartbeats 800000 in
theorem pathwise_bound (PI : PDEInput SI) {ψ : ℕ → ℕ → Ω → ℝ} {ε₀ : ℝ} (hε₀ : 0 < ε₀) {N : ℕ} (hN1 : 1 ≤ N)
    (hsq : LA.K.T ≤ Real.sqrt N) (hsm2 : LA.K2.Small (rhoN N) (etaN N))
    (hH : ∀ n, 1 ≤ n → n ≤ nfTilde ((1 + ‖LA.Q.b0‖ * LA.pd.Cproj) * ε₀) (rhoN N) →
      LA.K.HalfSmall (halve ((1 + ‖LA.Q.b0‖ * LA.pd.Cproj) * ε₀) n) (etaN N))
    (hσ1 : 2 * LA.K.CL * ((1 + ‖LA.Q.b0‖ * LA.pd.Cproj) * ε₀) ≤ LA.pd.σ)
    (hσ2 : 2 * LA.K.CL * rhoN N ≤ LA.pd.σ)
    {Cb : ℝ} (hCb : 0 ≤ Cb) (hB : |bN LA w N| ≤ Cb * (N : ℝ) ^ zeta)
    {ω : Ω} (hω : ω ∈ SI.Ω2ev ψ N) (hBω : ω ∈ PI.Bev ε₀ N) (d : PathwiseData PI ψ ε₀ N ω)
    {t : ℝ} (ht : C0 * (N : ℝ) ^ (-1 / 2 : ℝ) * Real.log N ≤ t) (htf : t ≤ tf) :
    ‖muN (SI.sys N) (Real.sqrt N * t) ω -
        rotH P (PI.θ0 + bN LA w N * t) LA.Q.q0‖ ≤ totalErr LA tf Cb C0 ε₀ N := by
  obtain ⟨S2, S3, S, hT3, hT3', Dt2, Dt3, Dt, hP2, hP3, hP, hμ2, hμ3, hμ, ht2, ht3, hts, ht0, hnf2, hnf3,
    hnfS, ha2, ha3, ha, hS0id, hUid, hUint, hD, hψ, hZ⟩ := d
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hN1' : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hsm : LA.K.Small (rhoN N) (etaN N) := LA.small_of_K2 hsm2
  have hsm3 : (LA.K.withT S3.T hT3).Small (rhoN N) (etaN N) :=
    BlockConsts.Small.of_le_T LA.K hT3 hT3' _ hsm2
  have hρpos : 0 < rhoN N := Real.rpow_pos_of_pos hNpos _
  have hCL1 := LA.K.one_le_CL
  have hCP := LA.K.CP_pos
  have hCproj := LA.pd.Cproj_nonneg
  have hT1 := LA.K.one_le_T
  -- translating the scheme data
  have hqS : ∀ X : Scheme (Hd P), X.toProjData = LA.pd → ∀ ψ, X.q ψ = rotH P ψ LA.Q.q0 :=
    fun X hX ψ => (congrFun (congrArg ProjData.q hX) ψ).trans (LA.pd_q ψ)
  have hpS : ∀ X : Scheme (Hd P), X.toProjData = LA.pd →
      ∀ ψ u, X.p ψ u = -(LA.I.prof.pCLM (-1) ψ u) :=
    fun X hX ψ u => (congrFun (congrFun (congrArg ProjData.p hX) ψ) u).trans (LA.pd_p ψ u)
  have hCS : ∀ X : Scheme (Hd P), X.toProjData = LA.pd → X.Cproj = LA.pd.Cproj :=
    fun X hX => congrArg ProjData.Cproj hX
  have hσS : ∀ X : Scheme (Hd P), X.toProjData = LA.pd → X.σ = LA.pd.σ :=
    fun X hX => congrArg ProjData.σ hX
  have hrecS : ∀ (X : Scheme (Hd P)) (hX : X.toProjData = LA.pd),
      (∀ s, X.μ s = muN (SI.sys N) s ω) →
      ∀ n, 1 ≤ n → n + 1 ≤ X.nτ → n ≤ X.nf → ‖X.nu (n + 1) 0‖ ≤
        LA.K.CP * ‖X.nu n X.T‖ + LA.K.Crec * (‖X.nu n X.T‖ + ‖X.nu n 0‖) ^ 2 := by
    intro X hX hμX
    refine Scheme.hrec_of_inputs' LA.I.toLinearInputs LA.Q X LA.K (hqS X hX) (hpS X hX)
      LA.hCP (by rw [hCS X hX]; exact LA.hCrec)
  have hlipq : ∀ ψ ψ', ‖rotH P ψ LA.Q.q0 - rotH P ψ' LA.Q.q0‖ ≤ ‖LA.Q.b0‖ * |ψ - ψ'| :=
    fun ψ ψ' => norm_rotH_q_sub_le LA.Q ψ ψ'
  -- step 2
  have hh1 : 0 < (1 + ‖LA.Q.b0‖ * LA.pd.Cproj) * ε₀ := by positivity
  have hspec := nfTilde_spec hh1 hρpos
  have hC2 := hCS S2 hP2
  have hC3 := hCS S3 hP3
  have hCS' := hCS S hP
  obtain ⟨hno2, hA2, hph2⟩ := Scheme.approach_step2 (S := S2) (K := LA.K) (η := etaN N)
    (ε0 := ε₀) (θ0 := PI.θ0) (Cq := ‖LA.Q.b0‖) (ρ := rhoN N) hε₀ (norm_nonneg _)
    (fun ψ ψ' => by rw [hqS S2 hP2, hqS S2 hP2]; exact hlipq ψ ψ')
    ha2
    (by rw [show S2.proj = LA.pd.proj from congrArg ProjData.proj hP2,
        show S2.q = LA.pd.q from congrArg ProjData.q hP2]; exact LA.pd_proj_q _)
    (fun n h1 hn => by
      rw [hC2]; exact hH n h1 (by rw [← hnf2]; exact hn))
    (by rw [hC2, hσS S2 hP2]; exact hσ1)
    (by rw [hnf2]; exact hspec.1)
    (by rw [ht2, hμ2, hqS S2 hP2]; exact hBω)
    (by rw [hC2, hnf2]; exact hspec.2) Dt2 (hrecS S2 hP2 hμ2)
  -- gluing 2 → 3
  have hμ32 : S3.μ = S2.μ := funext fun s => (hμ3 s).trans (hμ2 s).symm
  have hμS3 : S.μ = S3.μ := funext fun s => (hμ s).trans (hμ3 s).symm
  have hpr32 : S3.proj = S2.proj :=
    (congrArg ProjData.proj hP3).trans (congrArg ProjData.proj hP2).symm
  have hprS3 : S.proj = S3.proj :=
    (congrArg ProjData.proj hP).trans (congrArg ProjData.proj hP3).symm
  have hq32 : S3.q = S2.q := (congrArg ProjData.q hP3).trans (congrArg ProjData.q hP2).symm
  have hqS3 : S.q = S3.q := (congrArg ProjData.q hP).trans (congrArg ProjData.q hP3).symm
  have hS3psi0 : S3.psi 0 = S2.psi S2.nf := by
    rw [Scheme.psi_zero_eq, ha3, ht3, hμ32, hpr32]
    refine Scheme.proj_psi_fix S2 (by omega) ?_
    have := hA2
    have hρσ : rhoN N ≤ S2.σ := by rw [hσS S2 hP2]; nlinarith
    linarith
  have h03 : ‖S3.nu 1 0‖ ≤ rhoN N := by
    rw [Scheme.nu_one_zero, hS3psi0, ht3, hμ32, hq32]
    linarith
  have hrec3 : ∀ n, 1 ≤ n → n + 1 ≤ S3.nτ → n + 1 ≤ S3.nf → ‖S3.nu (n + 1) 0‖ ≤
      (LA.K.withT S3.T hT3).CP * ‖S3.nu n S3.T‖ +
        (LA.K.withT S3.T hT3).Crec * (‖S3.nu n S3.T‖ + ‖S3.nu n 0‖) ^ 2 :=
    fun n h1 hn hnf => hrecS S3 hP3 hμ3 n h1 hn (by omega)
  have hσ3 : 2 * (LA.K.withT S3.T hT3).CL * rhoN N ≤ S3.σ := by rw [hσS S3 hP3]; exact hσ2
  obtain ⟨hno3, hph3⟩ := Scheme.approach_step3 (S := S3) hsm3 hσ3 hnf3 h03 Dt3 hrec3
  obtain ⟨-, hbd3⟩ := Scheme.scheme_bound hsm3 hσ3 hnf3 h03 Dt3 hrec3
  -- gluing 3 → main
  have hSpsi0 : S.psi 0 = S3.psi (S3.nf - 1) := by
    rw [Scheme.psi_zero_eq, ha, hts, hμS3, hprS3]
    refine Scheme.proj_psi_fix S3 (by omega) ?_
    have e : S3.nu S3.nf 0 = S3.μ (S3.Tn (S3.nf - 1)) - S3.q (S3.psi (S3.nf - 1)) :=
      Scheme.nu_n_zero S3 (by omega)
    have hb := (hbd3 S3.nf hnf3 le_rfl).1
    rw [e] at hb
    have hρσ : rhoN N ≤ S3.σ := by rw [hσS S3 hP3]; nlinarith
    linarith
  have h0S : ‖S.nu 1 0‖ ≤ rhoN N := by
    have e : S.nu 1 0 = S3.nu S3.nf 0 := by
      rw [Scheme.nu_one_zero, Scheme.nu_n_zero S3 (by omega), hSpsi0, hts, hμS3, hqS3]
    rw [e]; exact (hbd3 S3.nf hnf3 le_rfl).1
  -- the phase
  have hmT : ((S3.nf - 1 : ℕ) : ℝ) * LA.K.T ≤ t0 N := by
    have h1 : S.t0 = S3.t0 + ((S3.nf - 1 : ℕ) : ℝ) * S3.T := by rw [hts]; rfl
    have h2 : S3.t0 = PI.s₁ ε₀ + (S2.nf : ℝ) * S2.T := by rw [ht3, ← ht2]; rfl
    have h3 := PI.s₁_nonneg ε₀
    have h4 : (0 : ℝ) ≤ (S2.nf : ℝ) * S2.T := mul_nonneg (Nat.cast_nonneg _) S2.T_pos.le
    have h5 : ((S3.nf - 1 : ℕ) : ℝ) * LA.K.T ≤ ((S3.nf - 1 : ℕ) : ℝ) * S3.T :=
      mul_le_mul_of_nonneg_left hT3 (Nat.cast_nonneg _)
    linarith
  have hmlog : ((S3.nf - 1 : ℕ) : ℝ) ≤ C0 * Real.log N / LA.K.T := by
    rw [le_div_iff₀ (by linarith)]
    exact hmT.trans (SI.t0_le N)
  have hA3 : 0 ≤ LA.pd.Cproj * (1 + 1 / (2 * LA.K.CP)) * rhoN N := by positivity
  have hpsi3 := hph3 (S3.nf - 1) (by omega)
  rw [hC3] at hpsi3
  have hph : |S.psi 0 - PI.θ0| ≤ phaseErr LA C0 ε₀ N := by
    rw [hSpsi0]
    have e1 : |S3.psi (S3.nf - 1) - PI.θ0| ≤
        |S3.psi (S3.nf - 1) - S3.psi 0| + |S2.psi S2.nf - PI.θ0| := by
      rw [← hS3psi0]
      calc _ = |(S3.psi (S3.nf - 1) - S3.psi 0) + (S3.psi 0 - PI.θ0)| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    have e2 : |S3.psi (S3.nf - 1) - S3.psi 0| ≤
        (C0 * Real.log N / LA.K.T) * (LA.pd.Cproj * (1 + 1 / (2 * LA.K.CP)) * rhoN N) :=
      hpsi3.trans (mul_le_mul_of_nonneg_right hmlog hA3)
    have e3 := hph2
    rw [hC2] at e3
    unfold phaseErr
    linarith
  -- the main scheme (Prop. 5.3)
  have hsqN : Real.sqrt N ≠ 0 := (Real.sqrt_pos.2 hNpos).ne'
  have hsq0 : 0 < Real.sqrt N := Real.sqrt_pos.2 hNpos
  have hT0 : 0 < LA.K.T := by linarith
  have hST : LA.K.T = S.T := Dt.hT
  have ht0N : t0 N / Real.sqrt N ≤ C0 * (N : ℝ) ^ (-1 / 2 : ℝ) * Real.log N := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, Real.rpow_neg hNpos.le, ← Real.sqrt_eq_rpow,
      div_le_iff₀ hsq0]
    calc t0 N ≤ C0 * Real.log N := SI.t0_le N
      _ = _ := by field_simp
  have ht0nn : 0 ≤ t0 N / Real.sqrt N := div_nonneg (SI.t0_nonneg N) hsq0.le
  have hxe : (Real.sqrt N * (tf + 1) - t0 N) / LA.K.T =
      Real.sqrt N * (tf + 1 - t0 N / Real.sqrt N) / LA.K.T := by field_simp
  have hnfle : (S.nf : ℝ) * S.T ≤ Real.sqrt N * (tf + 1) := by
    rw [hnfS, ← hST]
    unfold nfN
    by_cases h : 0 ≤ (Real.sqrt N * (tf + 1) - t0 N) / LA.K.T
    · have := Nat.floor_le h
      rw [le_div_iff₀ hT0] at this
      linarith [SI.t0_nonneg N]
    · rw [Nat.floor_of_nonpos (not_le.1 h).le]
      simp only [Nat.cast_zero, zero_mul]
      have := SI.tf_nonneg
      positivity
  have hm : ⌊Real.sqrt N * (t - t0 N / Real.sqrt N) / S.T⌋₊ < S.nf := by
    rw [hnfS, ← hST]
    unfold nfN
    set y := Real.sqrt N * (t - t0 N / Real.sqrt N) / LA.K.T with hy
    have hy0 : 0 ≤ y := by
      rw [hy]; apply div_nonneg _ hT0.le
      exact mul_nonneg hsq0.le (by linarith)
    have hy1 : y + 1 ≤ (Real.sqrt N * (tf + 1) - t0 N) / LA.K.T := by
      rw [hxe, hy, ← sub_nonneg]
      have : Real.sqrt N * (tf + 1 - t0 N / Real.sqrt N) / LA.K.T -
          (Real.sqrt N * (t - t0 N / Real.sqrt N) / LA.K.T + 1) =
          (Real.sqrt N * (tf + 1 - t) - LA.K.T) / LA.K.T := by field_simp; ring
      rw [this]; apply div_nonneg _ hT0.le
      nlinarith
    calc ⌊y⌋₊ < ⌊y⌋₊ + 1 := Nat.lt_succ_self _
      _ = ⌊y + 1⌋₊ := (Nat.floor_add_one hy0).symm
      _ ≤ _ := Nat.floor_le_floor hy1
  have key := prop53 (δ := δ) LA.I.toLinearInputs LA.Q S LA.K (Cp := LA.Cp) (Cb := Cb) (C0 := C0)
    (tf := tf + 1) (N := (N : ℝ)) (ζ := zeta) (B := bN LA w N) (β := bN LA w N / Real.sqrt N)
    (t0N := t0 N / Real.sqrt N) (t := t) (ε := rhoN N) (η := etaN N)
    (hε := rfl) (hη := rfl) (hs := hsm) (hN := hN1') (hζ0 := by norm_num [zeta])
    (hζ := by norm_num [zeta]) Dt
    (hσ := by rw [hσS S hP]; exact hσ2) (hnf1 := by omega) (h0 := h0S)
    (hq := hqS S hP)
    (hCP := LA.hCP) (hCrec := by rw [hCS']; exact LA.hCrec) (hp := hpS S hP)
    (hS0id := hS0id) (hUid := hUid) (hUint := hUint)
    (hβdef := by
      intro n h1 hn
      rw [hpS S hP, hD n h1 hn]
      exact Nonlin.p_DN_eq_driftB LA.I.toLinearInputs w hN1 (2 * P.K * r) _)
    (hCp := LA.Cp_nonneg) (hF := by rw [hP]; exact LA.firstOrder)
    (hDoob := by
      intro hno k hk
      have h2 := hω k (by rw [← hnfS]; exact hk)
      have e : ∑ i ∈ Finset.range k, S.p (S.psi i) (Dt.Z (i + 1) S.T) =
          KuramotoLean.Doob.psum (zN LA (ψ N) (SI.Zn ψ N)) k ω := by
        unfold KuramotoLean.Doob.psum
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi' := Finset.mem_range.1 hi
        rw [hpS S hP, hψ i (by omega), hZ (i + 1) (by omega) (by omega) (by omega), ← hST]
        unfold zN
        simp
      rw [e]; exact h2)
    (hnf := hnfle) (htf := by linarith [SI.tf_nonneg]) (hβ := rfl) (hB := hB) (hCb := hCb)
    (ht0N := ht0nn) (ht0 := ht0N) (hC0 := SI.C0_nonneg)
    (ht0def := by rw [ht0]; field_simp)
    (ht := ht0N.trans ht) (hm := hm)
  rw [← hST] at key
  have hq0 := hlipq (S.psi 0 + bN LA w N * t) (PI.θ0 + bN LA w N * t)
  rw [show S.psi 0 + bN LA w N * t - (PI.θ0 + bN LA w N * t) = S.psi 0 - PI.θ0 by ring] at hq0
  rw [hqS S hP, hμ] at key
  have e : muN (SI.sys N) (Real.sqrt N * t) ω - rotH P (PI.θ0 + bN LA w N * t) LA.Q.q0 =
      (muN (SI.sys N) (Real.sqrt N * t) ω - rotH P (S.psi 0 + bN LA w N * t) LA.Q.q0) +
      (rotH P (S.psi 0 + bN LA w N * t) LA.Q.q0 - rotH P (PI.θ0 + bN LA w N * t) LA.Q.q0) := by
    abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have h5 := hq0.trans (mul_le_mul_of_nonneg_left hph (norm_nonneg _))
  unfold totalErr C1
  linarith

end Pathwise


/-! ### Analytic lemmas -/

lemma tendsto_natCast_rpow_neg {a : ℝ} (ha : 0 < a) :
    Tendsto (fun N : ℕ => (N : ℝ) ^ (-a)) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop ha).comp tendsto_natCast_atTop_atTop

lemma nfN_le {T tf : ℝ} {t0 : ℕ → ℝ} (hT : 0 < T) (htf : 0 ≤ tf) (N : ℕ) (h0 : 0 ≤ t0 N) :
    (nfN T tf t0 N : ℝ) ≤ Real.sqrt N * (tf + 1) / T := by
  unfold nfN
  have hs : 0 ≤ Real.sqrt N * (tf + 1) / T := by positivity
  by_cases h : 0 ≤ (Real.sqrt N * (tf + 1) - t0 N) / T
  · refine (Nat.floor_le h).trans ?_
    gcongr; linarith
  · rw [Nat.floor_of_nonpos (not_le.1 h).le]; simpa using hs

lemma abs_bFun_le {hr : SelfCons P δ r} (LA : LinearAt P δ r hr) (ξ : Idx P.d → ℝ) {M : ℝ} (hM : ∀ k, |ξ k| ≤ M) :
    |bFun LA ξ| ≤ (∑ k, |bFun LA (Pi.single k 1)|) * M := by
  have hq := smoothPer_qvec (P := P) δ (2 * P.K * r)
  have hsum : ∀ (s : Finset (Idx P.d)), Nonlin.driftB LA.I.toLinearInputs (qvec P δ (2 * P.K * r)) hq
      (fun k => ∑ j ∈ s, ξ j * (Pi.single j (1 : ℝ) : Idx P.d → ℝ) k) =
      ∑ j ∈ s, ξ j * bFun LA (Pi.single j 1) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have := Nonlin.driftB_smul LA.I.toLinearInputs hq 0 (fun _ => 0)
      simpa using this
    | insert a s ha ih =>
      have h1 := Nonlin.driftB_add LA.I.toLinearInputs hq
        (fun k => ξ a * (Pi.single a (1 : ℝ) : Idx P.d → ℝ) k)
        (fun k => ∑ j ∈ s, ξ j * (Pi.single j (1 : ℝ) : Idx P.d → ℝ) k)
      have h2 := Nonlin.driftB_smul LA.I.toLinearInputs hq (ξ a) (Pi.single a 1)
      simp only [Finset.sum_insert ha]
      rw [h1, ih, h2]; rfl
  have hξ : ξ = fun k => ∑ j ∈ Finset.univ, ξ j * (Pi.single j (1 : ℝ) : Idx P.d → ℝ) k := by
    funext k; simp [Pi.single_apply]
  have : bFun LA ξ = ∑ j, ξ j * bFun LA (Pi.single j 1) := by
    have h := hsum Finset.univ
    rw [← hξ] at h
    exact h
  rw [this]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (hM j) (abs_nonneg _)

lemma exists_classCount_ge (hw : Admissible P w) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, ∀ k, c * N ≤ classCount P w N k := by
  obtain ⟨k0, -, hk0⟩ := Finset.exists_min_image Finset.univ P.lam ⟨⟨(0 : ℤ), by simp⟩, Finset.mem_univ _⟩
  refine ⟨P.lam k0 / 2, by have := P.lam_pos k0; positivity, ?_⟩
  rw [Filter.eventually_all]
  intro k
  have h := (hw.1 k).eventually (lt_mem_nhds (show P.lam k / 2 < P.lam k by
    have := P.lam_pos k; linarith))
  filter_upwards [h, eventually_gt_atTop 0] with N hN hN0
  have hNp : (0 : ℝ) < N := by exact_mod_cast hN0
  have : P.lam k / 2 < (classCount P w N k : ℝ) / N := hN
  rw [lt_div_iff₀ hNp] at this
  have h2 := hk0 k (Finset.mem_univ _)
  nlinarith


/-! ### Probabilities of the bad events -/

section Prob

variable {Ω : Type*} [m : MeasurableSpace Ω] {δ r : ℝ} {hr : SelfCons P δ r} {w : ℕ → Idx P.d} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {LA : LinearAt P δ r hr} {tf : ℝ} {t0 : ℕ → ℝ} {C0 : ℝ}
  (SI : StochasticInputs w μ LA tf t0 C0)

end Prob


/-! ### The error bound is eventually small -/

lemma log_mul_rho_le {N : ℕ} (hN : 1 ≤ N) (hlog : Real.log N ≤ (N : ℝ) ^ (1 / 8 : ℝ)) :
    Real.log N * rhoN N ≤ (N : ℝ) ^ (-(1 / 8 : ℝ)) := by
  have hNp : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hρ : 0 < rhoN N := Real.rpow_pos_of_pos hNp _
  calc Real.log N * rhoN N ≤ (N : ℝ) ^ (1 / 8 : ℝ) * rhoN N := by gcongr
    _ = (N : ℝ) ^ (-(1 / 4 : ℝ)) := by
        unfold rhoN; rw [← Real.rpow_add hNp]; congr 1; norm_num [zeta]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)

lemma eventually_totalErr_le {hr : SelfCons P δ r} (LA : LinearAt P δ r hr) (tf Cb C0 : ℝ) (hC0 : 0 ≤ C0) {ε₀max : ℝ}
    (hmax : 0 < ε₀max) {ε : ℝ} (hε : 0 < ε) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ ε₀max ∧ ∀ᶠ N : ℕ in atTop, totalErr LA tf Cb C0 ε₀ N ≤ ε := by
  have hCP := LA.K.CP_pos
  have hCproj := LA.pd.Cproj_nonneg
  have hT : 0 < LA.K.T := by linarith [LA.K.one_le_T]
  set b0 := ‖LA.Q.b0‖ with hb0
  have hb : 0 ≤ b0 := norm_nonneg _
  set Cε : ℝ := b0 * (LA.pd.Cproj + LA.pd.Cproj * (1 + 3 / (8 * LA.K.CP)) *
    (2 * (1 + b0 * LA.pd.Cproj))) with hCε
  have hCε0 : 0 ≤ Cε := by positivity
  set ε₀ : ℝ := min ε₀max (ε / (2 * (Cε + 1))) with hε₀
  have hε₀pos : 0 < ε₀ := lt_min hmax (by positivity)
  have hCe : Cε * ε₀ ≤ ε / 2 := by
    have h1 : ε₀ ≤ ε / (2 * (Cε + 1)) := min_le_right _ _
    calc Cε * ε₀ ≤ Cε * (ε / (2 * (Cε + 1))) := by gcongr
      _ ≤ ε / 2 := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
  refine ⟨ε₀, hε₀pos, min_le_left _ _, ?_⟩
  set A : ℝ := LA.pd.Cproj * (1 + 1 / (2 * LA.K.CP)) with hA
  have hA0 : 0 ≤ A := by positivity
  set K1 : ℝ := b0 * (C0 / LA.K.T * A) with hK1
  have hK10 : 0 ≤ K1 := by positivity
  have hlog : ∀ᶠ N : ℕ in atTop, Real.log N ≤ (N : ℝ) ^ (1 / 8 : ℝ) := by
    have h := (isLittleO_log_rpow_atTop (r := 1 / 8) (by norm_num)).bound (c := 1)
      (by norm_num)
    have h2 := tendsto_natCast_atTop_atTop.eventually h
    filter_upwards [h2, eventually_ge_atTop 1] with N hN hN1
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    simpa [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hN0 _), one_mul] using
      (le_abs_self _).trans hN
  have hsmall : Tendsto (fun N : ℕ => (|C1 LA tf Cb C0| + K1) * (N : ℝ) ^ (-(1 / 8 : ℝ))) atTop
      (𝓝 0) := by
    simpa using (tendsto_natCast_rpow_neg (a := 1 / 8) (by norm_num)).const_mul
      (|C1 LA tf Cb C0| + K1)
  filter_upwards [hlog, (tendsto_order.1 hsmall).2 (ε / 2) (by positivity),
    eventually_ge_atTop 1] with N hl hs hN1
  have hNp : (0 : ℝ) < N := by exact_mod_cast hN1
  have hN1' : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hlm := log_mul_rho_le hN1 hl
  have e1 : (N : ℝ) ^ (-1 / 4 + 2 * zeta) = (N : ℝ) ^ (-(1 / 8 : ℝ)) := by
    congr 1; norm_num [zeta]
  have hx : 0 ≤ (N : ℝ) ^ (-(1 / 8 : ℝ)) := Real.rpow_nonneg hNp.le _
  have e2 : totalErr LA tf Cb C0 ε₀ N =
      (C1 LA tf Cb C0 * (N : ℝ) ^ (-1 / 4 + 2 * zeta) + K1 * (Real.log N * rhoN N)) + Cε * ε₀ := by
    unfold totalErr phaseErr
    rw [hCε, hK1, hA]; ring
  rw [e2, e1]
  have h3 : C1 LA tf Cb C0 * (N : ℝ) ^ (-(1 / 8 : ℝ)) ≤ |C1 LA tf Cb C0| * (N : ℝ) ^ (-(1 / 8 : ℝ)) :=
    mul_le_mul_of_nonneg_right (le_abs_self _) hx
  have h4 : K1 * (Real.log N * rhoN N) ≤ K1 * (N : ℝ) ^ (-(1 / 8 : ℝ)) :=
    mul_le_mul_of_nonneg_left hlm hK10
  nlinarith


/-! ### The dynamical part of Theorem 2.3 -/

section Dynamics

variable {Ω : Type*} [m : MeasurableSpace Ω] {δ r : ℝ} {hr : SelfCons P δ r} {w : ℕ → Idx P.d} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {LA : LinearAt P δ r hr} {tf : ℝ} {t0 : ℕ → ℝ} {C0 : ℝ}
  {SI : StochasticInputs w μ LA tf t0 C0}

/-- The smallness facts of `small_of_consts` (for `K` and for `K2`, block length `2T`) at `(ε₀, N)`. -/
def SmallAt (LA : LinearAt P δ r hr) (ε₀ : ℝ) (N : ℕ) : Prop :=
  LA.K2.Small (rhoN N) (etaN N) ∧
  (∀ n, 1 ≤ n → n ≤ LA.n2 ε₀ N →
    LA.K.HalfSmall (halve ((1 + ‖LA.Q.b0‖ * LA.pd.Cproj) * ε₀) n) (etaN N)) ∧
  2 * LA.K.CL * ((1 + ‖LA.Q.b0‖ * LA.pd.Cproj) * ε₀) ≤ LA.pd.σ ∧
  2 * LA.K.CL * rhoN N ≤ LA.pd.σ

/-- **Theorem 2.3, dynamical part, on an explicit good event.** For every `ε > 0` there is an event
`G N = Ω₂^N ∩ B^N ∩ C^N ∩ E^N` (`E^N` the noise events of the three schemes) such that, for `N` large,
on `G N` we have
`sup_{t ∈ [C0 N^{-1/2} log N, t_f]} ‖μ_{N,√N t} - q_{θ_0 + b(ξ_N) t}‖_{-1} ≤ ε`, and
`P((G N)ᶜ) → 0`. -/
theorem dynamics (PI : PDEInput SI) (ψ : ℝ → ℕ → ℕ → Ω → ℝ)
    (E : ℝ → ℕ → Set Ω) (hE : ∀ ε₀, 0 < ε₀ → Tendsto (fun N : ℕ => μ.real (E ε₀ N)ᶜ) atTop (𝓝 0))
    (hxi : ∀ᶠ N : ℕ in atTop, ∀ k, |xi P w N k| ≤ (N : ℝ) ^ zeta)
    (hΩ2 : ∀ ε₀, Tendsto (fun N : ℕ => μ.real (SI.Ω2ev (ψ ε₀) N)ᶜ) atTop (𝓝 0))
    (R : ∀ ε₀ : ℝ, 0 < ε₀ → ∀ᶠ N : ℕ in atTop, SmallAt LA ε₀ N →
      ∀ ω ∈ SI.Ω2ev (ψ ε₀) N ∩ PI.Bev ε₀ N ∩ SI.Cev N ∩ E ε₀ N,
        Nonempty (PathwiseData PI (ψ ε₀) ε₀ N ω)) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ G : ℕ → Set Ω, (∀ᶠ N : ℕ in atTop, ∀ ω ∈ G N,
      ∀ t ∈ Icc (C0 * (N : ℝ) ^ (-1 / 2 : ℝ) * Real.log N) tf,
        ‖muN (SI.sys N) (Real.sqrt N * t) ω - rotH P (PI.θ0 + bN LA w N * t) LA.Q.q0‖ ≤ ε) ∧
      Tendsto (fun N : ℕ => μ.real (G N)ᶜ) atTop (𝓝 0) := by
  obtain ⟨ε₁, hε₁, hsm⟩ := small_of_consts LA.K ‖LA.Q.b0‖ LA.pd.Cproj LA.pd.σ
    (norm_nonneg _) LA.pd.Cproj_nonneg LA.pd.σ_pos
  obtain ⟨ε₂, hε₂, hsm'⟩ := small_of_consts LA.K2 ‖LA.Q.b0‖ LA.pd.Cproj LA.pd.σ
    (norm_nonneg _) LA.pd.Cproj_nonneg LA.pd.σ_pos
  have hmax : 0 < min ε₁ ε₂ := lt_min hε₁ hε₂
  set Cb : ℝ := ∑ k, |bFun LA (Pi.single k 1)| with hCbdef
  have hCb : 0 ≤ Cb := Finset.sum_nonneg fun k _ => abs_nonneg _
  obtain ⟨ε₀, hε₀, hle, hev⟩ := eventually_totalErr_le LA tf Cb C0 SI.C0_nonneg hmax hε
  have hT : 0 < LA.K.T := by linarith [LA.K.one_le_T]
  have hsq : ∀ᶠ N : ℕ in atTop, LA.K.T ≤ Real.sqrt N := by
    filter_upwards [eventually_ge_atTop ⌈LA.K.T ^ 2⌉₊] with N hN
    have h1 : LA.K.T ^ 2 ≤ N := (Nat.le_ceil _).trans (by exact_mod_cast hN)
    calc LA.K.T = Real.sqrt (LA.K.T ^ 2) := (Real.sqrt_sq hT.le).symm
      _ ≤ _ := Real.sqrt_le_sqrt h1
  refine ⟨fun N => SI.Ω2ev (ψ ε₀) N ∩ PI.Bev ε₀ N ∩ SI.Cev N ∩ E ε₀ N, ?_, ?_⟩
  · filter_upwards [R ε₀ hε₀, hsm ε₀ hε₀ (hle.trans (min_le_left _ _)),
      hsm' ε₀ hε₀ (hle.trans (min_le_right _ _)), hev, hxi, hsq, eventually_ge_atTop 1] with
      N hR hS hS' hE' hx hq hN1 ω hω t ht
    obtain ⟨hsmall, hH, hσ1, hσ2⟩ := hS
    obtain ⟨d⟩ := hR ⟨hS'.1, hH, hσ1, hσ2⟩ ω hω
    have hB : |bN LA w N| ≤ Cb * (N : ℝ) ^ zeta := abs_bFun_le LA (xi P w N) hx
    exact (pathwise_bound PI hε₀ hN1 hq hS'.1 hH hσ1 hσ2 hCb hB hω.1.1.1 hω.1.1.2 d ht.1 ht.2).trans hE'
  · have hB : Tendsto (fun N : ℕ => μ.real (PI.Bev ε₀ N)ᶜ) atTop (𝓝 0) := by
      refine (PI.step1 ε₀ hε₀).congr fun N => ?_
      congr 1; ext ω; simp [PDEInput.Bev, not_le]
    have hC : Tendsto (fun N : ℕ => μ.real (SI.Cev N)ᶜ) atTop (𝓝 0) := by
      simp only [StochasticInputs.measureReal_Cev_compl]; exact tendsto_const_nhds
    have hsum := (((hΩ2 ε₀).add hB).add hC).add (hE ε₀ hε₀)
    rw [zero_add, add_zero, add_zero] at hsum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun N => measureReal_nonneg) fun N => ?_
    simp only [Set.compl_inter]
    exact (measureReal_union_le _ _).trans (add_le_add
      ((measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl)) le_rfl)

end Dynamics


/-! ### The drift `b`: linearity and the expansion in `δ` -/

/-- **`b` is a linear form** [LP, Thm 2.3]. -/
theorem bFun_linear {δ r : ℝ} {hr : SelfCons P δ r} (LA : LinearAt P δ r hr) :
    (∀ ξ ξ' : Idx P.d → ℝ, bFun LA (fun k => ξ k + ξ' k) = bFun LA ξ + bFun LA ξ') ∧
    (∀ (c : ℝ) (ξ : Idx P.d → ℝ), bFun LA (fun k => c * ξ k) = c * bFun LA ξ) :=
  ⟨fun ξ ξ' => Nonlin.driftB_add LA.I.toLinearInputs (smoothPer_qvec δ _) ξ ξ',
   fun c ξ => Nonlin.driftB_smul LA.I.toLinearInputs (smoothPer_qvec δ _) c ξ⟩

/-- **`b(ξ) = δ ∑ ξᵏ ωᵏ + O(δ²)`** [LP, Prop. 2.5/7.3, F3], from `prop_exp_b`. -/
theorem b_expansion (hK : 1 < P.K) (L : LinearTheory P hK) :
    ∃ δ₂ : ℝ, 0 < δ₂ ∧ ∃ C'' : ℝ, 0 ≤ C'' ∧ ∀ δ (h' : |δ| < L.δ₁), |δ| < δ₂ → |δ| ≤ 1 →
      ∀ ξ : Idx P.d → ℝ, ∑ k, ξ k = 0 →
        |bFun (L.lin δ h') ξ - δ * omSum P ξ| ≤ C'' * δ ^ 2 * l1 P ξ := by
  have h0δ : |(0 : ℝ)| < L.δ₁ := by simpa using L.δ₁_pos
  obtain ⟨hδ₀, hr₀, hfix, -, -, hbd⟩ := stBranch_spec P hK
  obtain ⟨δ₁', hδ₁', C, hC⟩ := lemma71_of_bound P hδ₀ (stBranch P hK).rδ hbd
  have hKpos : 0 < P.K := by linarith
  have hx : 2 * P.K * (stBranch P hK).r₀ ≠ 0 := by have := hr₀; positivity
  have hH : H71 P (stBranch P hK).r₀ (fun δ => 2 * P.K * (stBranch P hK).rδ δ) (min δ₁' L.δ₁) |C| :=
    fun δ hδ i θ h0 h1 =>
    (hC δ (lt_of_lt_of_le hδ (min_le_left _ _)) i θ h0 h1).trans
      (mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg _))
  obtain ⟨C'', hC'', hb⟩ := prop_exp_b (xs := fun δ => 2 * P.K * (stBranch P hK).rδ δ) hx hfix hH
    (abs_nonneg C) (lt_min hδ₁' L.δ₁_pos) (D := fun δ hδ => (L.lin δ (lt_of_lt_of_le hδ (min_le_right _ _))).V.prof)
    (fun δ hδ => (L.lin δ (lt_of_lt_of_le hδ (min_le_right _ _))).I.toLinearInputs) L.Cv_nonneg
    (fun δ hδ => by
      have h1 : |δ| < L.δ₁ := lt_of_lt_of_le hδ (min_le_right _ _)
      exact L.v0_lip δ h1)
    (by
      have e : (stBranch P hK).rδ 0 = (stBranch P hK).r₀ := (stBranch_spec P hK).2.2.2.1
      exact (congrArg (P0Explicit (L.lin 0 h0δ).I.toLinearInputs) e).mp
        (p0Explicit_of_ker (L.lin 0 h0δ).I ((congrArg (Ladj0Ker1 P) e).mpr L.ker0)))
  refine ⟨min δ₁' L.δ₁, lt_min hδ₁' L.δ₁_pos, C'', hC'', fun δ h' hδ hδ1 ξ hξ => ?_⟩
  exact hb δ hδ hδ1 ξ hξ

/-! ### Theorem 2.3 -/

end Kuramoto
