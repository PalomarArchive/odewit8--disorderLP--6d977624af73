module

public import KuramotoLean.MainTheorem

/-!
# Reduction of `PathwiseData` (block E1/E5/D3/D4)

The three schemes of §2.6, the semigroups `S0 = U = e^{tL_ψ}` and the `D`-term `D_{N,ψ,δ}` are now
built by definition from the particle system; only the genuinely analytic/probabilistic content
(the mild equation with its bounds, continuity of the path, the gluing of the times, the identification
of `ψ_n`, `Z_n`) stays in the residual structure `PathResidual` of `MildEquation.lean`.

Remark: `Hd P` stores only the positive Fourier modes, and `pCLM (-1) ψ u = Re ⟨R_ψ v_0, u⟩` is a
real-linear functional; so `P^s_ψ ν = ν - p_ψ(ν) ∂_θ q_ψ` is automatically real and no reality
hypothesis is needed.
-/

@[expose] public section

noncomputable section

namespace Kuramoto

open Set MeasureTheory Filter Topology

variable {P : Params}

/-- The scheme of §2.6 with the projection data of `LA`, block length `T ≥ T_K`, start `t0`, `nf` blocks,
the phase hint `a0` of the first projection, and the path `μ`. -/
def pathScheme {δ r : ℝ} {hr : SelfCons P δ r} (LA : LinearAt P δ r hr) (t0 T : ℝ) (hT : LA.K.T ≤ T)
    (nf : ℕ) (path : ℝ → Hd P) (hc : Continuous path) (a0 : ℝ) : Scheme (Hd P) where
  toProjData := LA.pd
  a0 := a0
  t0 := t0
  T := T
  nf := nf
  T_pos := by linarith [LA.K.one_le_T]
  μ := path
  μ_cont := hc

/-- Step 2 scheme (§6): starts at `s₁`, block length `T`, with the phase hint `θ_0`. -/
def pathS2 {δ r : ℝ} {hr : SelfCons P δ r} (LA : LinearAt P δ r hr) (θ0 s₁ : ℝ) (n2 : ℕ) (path : ℝ → Hd P)
    (hc : Continuous path) : Scheme (Hd P) :=
  pathScheme LA s₁ LA.K.T le_rfl n2 path hc θ0

/-- Step 3 scheme: starts where step 2 ends, `m3 + 1` blocks of length `T3 ∈ [T, 2T)`, hint = the
last phase of step 2. -/
def pathS3 {δ r : ℝ} {hr : SelfCons P δ r} (LA : LinearAt P δ r hr) (θ0 s₁ : ℝ) (n2 m3 : ℕ) (T3 : ℝ)
    (hT3 : LA.K.T ≤ T3) (path : ℝ → Hd P) (hc : Continuous path) : Scheme (Hd P) :=
  pathScheme LA ((pathS2 LA θ0 s₁ n2 path hc).Tn n2) T3 hT3 (m3 + 1) path hc
    ((pathS2 LA θ0 s₁ n2 path hc).psi n2)

/-- The main scheme: starts at `t0`, hint = the phase at the start of the last block of step 3. -/
def pathSM {δ r : ℝ} {hr : SelfCons P δ r} (LA : LinearAt P δ r hr) (θ0 s₁ : ℝ) (n2 m3 : ℕ) (T3 : ℝ)
    (hT3 : LA.K.T ≤ T3) (t0 : ℝ) (nf : ℕ)
    (path : ℝ → Hd P) (hc : Continuous path) : Scheme (Hd P) :=
  pathScheme LA t0 LA.K.T le_rfl nf path hc ((pathS3 LA θ0 s₁ n2 m3 T3 hT3 path hc).psi m3)

/-- What remains of the stopped data of one scheme `S`, once `S0 = U = e^{tL_ψ}` and
`D = D_{N,ψ,δ}` are built in: the mild equation (D4) with `W`, `R`, `Z`, and the bounds. -/
structure StopRes {δ r : ℝ} {hr : SelfCons P δ r} (LA : LinearAt P δ r hr) (w : ℕ → Idx P.d) (N : ℕ) (η : ℝ)
    (S : Scheme (Hd P)) (hT : LA.K.T ≤ S.T) where
  W : ℕ → ℝ → Hd P → Hd P
  R : ℕ → Hd P → Hd P
  Z : ℕ → ℝ → Hd P
  mild : ∀ n, 1 ≤ n → n ≤ S.nf → S.MildStopped n
    (fun τ u => LA.I.T (-1) (S.psi (n - 1)) τ u) (fun τ u => LA.I.T (-1) (S.psi (n - 1)) τ u)
    (W n) (Nonlin.DN P w N δ (2 * P.K * r) (S.psi (n - 1))) (R n) (Z n)
  hS0 : ∀ n, 1 ≤ n → n ≤ S.nf → ∀ t ∈ Icc 0 S.T,
    ‖LA.I.T (-1) (S.psi (n - 1)) t (S.nu n 0)‖ ≤ LA.K.CL * Real.exp (-(LA.K.γ * t)) * ‖S.nu n 0‖
  hU : ∀ n, 1 ≤ n → n ≤ S.nf → ∀ τ ∈ Icc 0 S.T, ∀ u,
    ‖LA.I.T (-1) (S.psi (n - 1)) τ u‖ ≤ 2 * LA.K.CL * ‖u‖
  hW : ∀ n, 1 ≤ n → n ≤ S.nf → ∀ τ ∈ Ioc 0 S.T, ∀ u,
    ‖W n τ u‖ ≤ LA.K.CL * (1 + τ ^ (-(1 / 2 : ℝ))) * ‖u‖
  hD : ∀ n, 1 ≤ n → n ≤ S.nf →
    ‖Nonlin.DN P w N δ (2 * P.K * r) (S.psi (n - 1))‖ ≤ LA.K.CD * η
  hR : ∀ n, 1 ≤ n → n ≤ S.nf → ∀ u, ‖u‖ ≤ LA.K.r0 → ‖R n u‖ ≤ LA.K.CR * (‖u‖ ^ 2 + η * ‖u‖)
  hZ : ∀ n, 1 ≤ n → n ≤ S.nf → ∀ t ∈ Icc 0 S.T, ‖Z n t‖ ≤ Real.sqrt S.T * η
  hUint : ∀ n, 1 ≤ n → n ≤ S.nf →
    IntervalIntegrable (fun s => LA.I.T (-1) (S.psi (n - 1)) (S.T - s)
      (Nonlin.DN P w N δ (2 * P.K * r) (S.psi (n - 1)))) MeasureTheory.volume 0 S.T

/-- The `StoppedData` built from a `StopRes`, with the constants of `LA.K` and the block length `S.T`. -/
def StopRes.toData {δ r : ℝ} {hr : SelfCons P δ r} {LA : LinearAt P δ r hr} {w : ℕ → Idx P.d} {N : ℕ} {η : ℝ}
    {S : Scheme (Hd P)} {hT : LA.K.T ≤ S.T} (R : StopRes LA w N η S hT) :
    Scheme.StoppedData S (LA.K.withT S.T hT) η where
  S0 := fun n τ u => LA.I.T (-1) (S.psi (n - 1)) τ u
  U := fun n τ u => LA.I.T (-1) (S.psi (n - 1)) τ u
  W := R.W
  D := fun n => Nonlin.DN P w N δ (2 * P.K * r) (S.psi (n - 1))
  R := R.R
  Z := R.Z
  hT := rfl
  mild := R.mild
  hS0 := R.hS0
  hU := R.hU
  hW := R.hW
  hD := R.hD
  hR := R.hR
  hZ := R.hZ

end Kuramoto
