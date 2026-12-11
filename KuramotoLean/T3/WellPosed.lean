module

public import KuramotoLean.T3.MildAbstract
public import KuramotoLean.MildEquation
public import KuramotoLean.SchemeBounds

/-!
# Well-posedness of the McKean–Vlasov PDE near `M` in `H^{-1}_d` (T3-1)

Luçon–Poquet, eq. `FP_Kur_finite`, in mild form around the linearisation at `q_ψ`:
`u_t = e^{tL} u_0 - ∫_0^t W(t-s) R(u_s) ds` (the deterministic analogue of `MildEquation.lean`,
`D = 0`, `Z = 0`; `R = R_N` with `λ_N = λ`). The abstract fixed-point argument is in
`T3/MildAbstract.lean`; here we verify its hypotheses from the T1 fields of `LinearAt`.
-/

@[expose] public section

noncomputable section

namespace Kuramoto
namespace T3

open Set MeasureTheory

variable {P : Params}

/-! ## The deterministic nonlinearity `R` (`λ_N = λ`) -/

section Rdet

lemma JA_zero (u : Hd P) : Nonlin.JA P 0 u = 0 := by
  simp [Nonlin.JA, Nonlin.momSH]

lemma JB_zero (u : Hd P) : Nonlin.JB P 0 u = 0 := by
  simp [Nonlin.JB, Nonlin.momCH]

lemma JA_sub (w : Idx P.d → ℝ) (u v : Hd P) :
    Nonlin.JA P w (u - v) = Nonlin.JA P w u - Nonlin.JA P w v := by
  simp [Nonlin.JA, Nonlin.momSH, mul_sub, Finset.sum_sub_distrib]
  ring

lemma JB_sub (w : Idx P.d → ℝ) (u v : Hd P) :
    Nonlin.JB P w (u - v) = Nonlin.JB P w u - Nonlin.JB P w v := by
  simp [Nonlin.JB, Nonlin.momCH, mul_sub, Finset.sum_sub_distrib]

lemma mulTrigH_sub_coeff (s a b a' b' : ℝ) (x : Hd P) :
    Nonlin.mulTrigH P s a b x - Nonlin.mulTrigH P s a' b' x =
      Nonlin.mulTrigH P s (a - a') (b - b') x := by
  rw [Nonlin.mulTrigH_eq s a b, Nonlin.mulTrigH_eq s a' b', Nonlin.mulTrigH_eq s (a - a') (b - b')]
  push_cast
  module

/-- With `ε = 0` only the quadratic term of `R_N` survives. -/
lemma RNof_zero_eps {qv : Idx P.d → ℝ → ℝ} (hq : SmoothPer P qv) (μw : Idx P.d → ℝ) (ν : Hd P) :
    Nonlin.RNof P qv hq 0 μw ν =
      Nonlin.mulTrigH P (-1) (Nonlin.JA P μw ν) (Nonlin.JB P μw ν) ν := by
  unfold Nonlin.RNof
  rw [JA_zero, JB_zero, JA_zero, JB_zero, Nonlin.mulTrigH_eq, Nonlin.qprod_eq P hq]
  simp

lemma abs_lam_le_one (k : Idx P.d) : |P.lam k| ≤ 1 := by
  rw [abs_of_pos (P.lam_pos k)]
  calc P.lam k ≤ ∑ j, P.lam j :=
        Finset.single_le_sum (f := P.lam) (fun j _ => (P.lam_pos j).le) (Finset.mem_univ k)
    _ = 1 := P.sum_lam

end Rdet

/-- The deterministic `R_{ψ}` (`R_N` with `λ_N = λ`, i.e. `ε = 0`, `μw = λ`). -/
def Rdet (δ x ψ : ℝ) (ν : Hd P) : Hd P :=
  Nonlin.RNof P (rotv P ψ (qvec P δ x)) ((smoothPer_qvec δ x).rot_vec ψ) 0 P.lam ν

lemma Rdet_eq (δ x ψ : ℝ) (ν : Hd P) :
    Rdet δ x ψ ν = Nonlin.mulTrigH P (-1) (Nonlin.JA P P.lam ν) (Nonlin.JB P P.lam ν) ν :=
  RNof_zero_eps _ _ _

lemma Rdet_zero (δ x ψ : ℝ) : Rdet (P := P) δ x ψ 0 = 0 := by
  rw [Rdet_eq]; simp

/-- `R` is locally Lipschitz: `‖R u - R v‖ ≤ 4 C_J (‖u‖ + ‖v‖) ‖u - v‖`. -/
theorem norm_Rdet_sub_le (δ x ψ : ℝ) (u v : Hd P) :
    ‖Rdet δ x ψ u - Rdet δ x ψ v‖ ≤ 4 * Nonlin.CJ P * (‖u‖ + ‖v‖) * ‖u - v‖ := by
  have hCJ := Nonlin.CJ_nonneg P
  have e : Rdet δ x ψ u - Rdet δ x ψ v =
      Nonlin.mulTrigH P (-1) (Nonlin.JA P P.lam (u - v)) (Nonlin.JB P P.lam (u - v)) u +
        Nonlin.mulTrigH P (-1) (Nonlin.JA P P.lam v) (Nonlin.JB P P.lam v) (u - v) := by
    rw [Rdet_eq, Rdet_eq, JA_sub, JB_sub, ← mulTrigH_sub_coeff, map_sub]
    abel
  have h2 : (2 : ℝ) ^ |(-1 : ℝ)| = 2 := by simp
  have t1 := Nonlin.norm_mulTrigH_le P (-1) (Nonlin.JA P P.lam (u - v)) (Nonlin.JB P P.lam (u - v)) u
  have t2 := Nonlin.norm_mulTrigH_le P (-1) (Nonlin.JA P P.lam v) (Nonlin.JB P P.lam v) (u - v)
  rw [h2] at t1 t2
  have a1 := Nonlin.abs_JA_le P (w := P.lam) (M := 1) abs_lam_le_one (u - v)
  have b1 := Nonlin.abs_JB_le P (w := P.lam) (M := 1) abs_lam_le_one (u - v)
  have a2 := Nonlin.abs_JA_le P (w := P.lam) (M := 1) abs_lam_le_one v
  have b2 := Nonlin.abs_JB_le P (w := P.lam) (M := 1) abs_lam_le_one v
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have n1 := norm_nonneg u; have n2 := norm_nonneg v; have n3 := norm_nonneg (u - v)
  have s1 : 2 * (|Nonlin.JA P P.lam (u - v)| + |Nonlin.JB P P.lam (u - v)|) * ‖u‖ ≤
      4 * Nonlin.CJ P * ‖u - v‖ * ‖u‖ := by
    have : 2 * (|Nonlin.JA P P.lam (u - v)| + |Nonlin.JB P P.lam (u - v)|) ≤
        4 * Nonlin.CJ P * ‖u - v‖ := by linarith
    exact mul_le_mul_of_nonneg_right this n1
  have s2 : 2 * (|Nonlin.JA P P.lam v| + |Nonlin.JB P P.lam v|) * ‖u - v‖ ≤
      4 * Nonlin.CJ P * ‖v‖ * ‖u - v‖ := by
    have : 2 * (|Nonlin.JA P P.lam v| + |Nonlin.JB P P.lam v|) ≤ 4 * Nonlin.CJ P * ‖v‖ := by
      linarith
    exact mul_le_mul_of_nonneg_right this n3
  nlinarith [mul_nonneg hCJ (mul_nonneg n3 n1), mul_nonneg hCJ (mul_nonneg n3 n2)]

lemma Rdet_rot (δ x ψ : ℝ) (ν : Hd P) :
    Rdet δ x ψ (rotH P ψ ν) = rotH P ψ (Rdet δ x 0 ν) := by
  unfold Rdet
  rw [Nonlin.RNof_rotv P (smoothPer_qvec δ x)]
  exact congrArg _ (Nonlin.RNof_congr P (Nonlin.rotv_zero P (qvec P δ x)) _ _ _ _ _).symm

/-! ## The semigroup law for the kernel `W` -/

section Inst

variable {δ r : ℝ} {hr : SelfCons P δ r} (LA : LinearAt P δ r hr)

/-- `T_s = (Tadj_s)†` for the real inner product on `H^{±1}` (duality `dual`). -/
lemma T_eq_adjoint (s : ℝ) (hs : 0 ≤ s) :
    LA.I.T (-1) 0 s = ContinuousLinearMap.adjoint (LA.I.Tadj 1 0 s) := by
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  have d := LA.I.dual 1 0 s x y hs
  have key : ∀ a b : Hd P, inner ℝ a b = (inner ℂ a b).re := fun a b => inner_Hd_real_eq a b
  rw [real_inner_comm, key, key, d]
  rw [← inner_conj_symm x, Complex.conj_re]

lemma adjB_add_time {τ s : ℝ} (hτ : 0 < τ) (hs : 0 ≤ s) (v : Hd P) :
    adjB LA (τ + s) v = adjB LA τ (LA.I.Tadj 1 0 s v) := by
  apply Moments.inclH_injective (P := P) (s := 1 + 2 * (1 / 2 : ℝ)) (t := 1) (by norm_num)
  rw [(adjB_spec LA (by linarith) _).1, (adjB_spec LA hτ _).1, LA.I.Tadj_add 1 0 τ s hτ.le hs]
  rfl

lemma Dfun_add_time {τ s : ℝ} (hτ : 0 < τ) (hs : 0 ≤ s) :
    Dfun LA (τ + s) = (Dfun LA τ).comp (LA.I.Tadj 1 0 s) := by
  ext v : 1
  rw [Dfun_apply LA (by linarith), ContinuousLinearMap.comp_apply, Dfun_apply LA hτ,
    adjB_add_time LA hτ hs]

/-- **The kernel semigroup law** `W(τ + s) = e^{sL} W(τ)` (`τ > 0`, `s ≥ 0`). -/
theorem Wclm_add_time {τ s : ℝ} (hτ : 0 < τ) (hs : 0 ≤ s) :
    Wclm LA (τ + s) = (LA.I.T (-1) 0 s).comp (Wclm LA τ) := by
  unfold Wclm
  rw [Dfun_add_time LA hτ hs, ContinuousLinearMap.adjoint_comp, T_eq_adjoint LA s hs]
  ext v : 1
  simp

/-- **The abstract setting of T3-1 for the Kuramoto model**: semigroup `e^{tL_0}` on `H^{-1}_d`,
kernel `W_0(τ) = -(∂_θ e^{τ L^*})^†` (`mildW0`), nonlinearity `R = R_{N}` with `λ_N = λ` at the
phase `ψ = 0`, radius `r0` (any `r0 > 0`: `R` is quadratic, hence Lipschitz on balls). All the
hypotheses are the T1 fields of `LinearAt` (`T_zero`, `T_add`, `Tcont`, `decay`, `adj_reg`, `adj_incr`,
`Tadj_add`, `dual`). -/
def setting (r0 : ℝ) (hr0 : 0 < r0) : MildSetting (Hd P) where
  S := fun t => LA.I.T (-1) 0 t
  W := Wclm LA
  R := Rdet δ (2 * P.K * r) 0
  M := 2 * LA.K.CL
  CW := LA.K.CL
  Lam := 4 * Nonlin.CJ P
  r0 := r0
  one_le_M := by linarith [LA.K.one_le_CL]
  CW_nonneg := by linarith [LA.K.one_le_CL]
  Lam_nonneg := by have := Nonlin.CJ_nonneg P; positivity
  r0_pos := hr0
  S_zero := LA.I.T_zero (-1) 0
  S_add := fun s t hs ht => LA.I.T_add (-1) 0 s t hs ht
  S_cont := LA.Tcont
  S_bd := fun t ht => ContinuousLinearMap.opNorm_le_bound _ (by linarith [LA.K.one_le_CL])
    (fun u => norm_T_le LA 0 u ht)
  W_cont := fun τ hτ => (continuousAt_Wclm LA hτ).continuousWithinAt
  W_bd := fun τ hτ => ContinuousLinearMap.opNorm_le_bound _ (by
      have := Real.rpow_nonneg hτ.le (-(1 / 2 : ℝ)); have := LA.K.one_le_CL; positivity)
    (fun u => by
      rw [← mildW0_eq]
      refine (norm_mildW0_le LA hτ u).trans ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right LA.hCL (by
        have := Real.rpow_nonneg hτ.le (-(1 / 2 : ℝ)); linarith)) (norm_nonneg _))
  W_law := fun τ s hτ hs => Wclm_add_time LA hτ hs
  R_zero := Rdet_zero _ _ _
  R_lip := fun u v _ _ => norm_Rdet_sub_le _ _ _ u v

/-! ## The statements of T3-1 -/

section Main

variable {r0 : ℝ} (hr0 : 0 < r0)

/-- The uniform existence time of the local theory. -/
abbrev aStarLA : ℝ := (setting LA r0 hr0).aStar

/-- **(a) Local existence** (Henry, Thm 3.3.3): for `‖u_0‖ ≤ ρ0`, `4 C_L ρ0 ≤ r0`, the mild equation
`u_t = e^{tL}u_0 - ∫_0^t W(t-s) R(u_s) ds` has a continuous solution on `[0, aStarLA]` (a time
independent of `u_0`), with `‖u_t‖ ≤ 4 C_L ρ0`. -/
theorem pde_local_exists {ρ0 : ℝ} (hρ0 : 0 ≤ ρ0) (hρ : 4 * LA.K.CL * ρ0 ≤ r0) {u0 : Hd P}
    (hu0 : ‖u0‖ ≤ ρ0) :
    ∃ u : ℝ → Hd P, (setting LA r0 hr0).MildOn u0 u (aStarLA LA hr0) ∧
      ∀ s ∈ Icc 0 (aStarLA LA hr0), ‖u s‖ ≤ 4 * LA.K.CL * ρ0 := by
  have := MildSetting.local_exists (D := setting LA r0 hr0) hρ0 (by
    show 2 * (2 * LA.K.CL) * ρ0 ≤ r0; linarith) hu0
  obtain ⟨u, hu, hb⟩ := this
  have e : 2 * (setting LA r0 hr0).M = 4 * LA.K.CL := by show 2 * (2 * LA.K.CL) = _; ring
  exact ⟨u, hu, fun s hs => by have := hb s hs; rwa [e] at this⟩

/-- **(a) Uniqueness** in the ball of radius `r0` (hence on any common interval). -/
theorem pde_unique {u0 : Hd P} {u v : ℝ → Hd P} {T : ℝ}
    (hu : (setting LA r0 hr0).MildOn u0 u T) (hv : (setting LA r0 hr0).MildOn u0 v T)
    (hub : (setting LA r0 hr0).InBall u T) (hvb : (setting LA r0 hr0).InBall v T) :
    ∀ t ∈ Icc 0 T, u t = v t :=
  MildSetting.unique hu hv hub hvb

/-- **(b) Maximal solution and continuation criterion**: for `‖u_0‖ ≤ r0/(4 C_L)`, there is a
solution on every `[0,T]`, `T < Tm`, `Tm ∈ [aStarLA, ∞]` maximal among the solutions in the
`r0`-ball, and if `Tm < ∞` then `‖u_t‖ > r0/(4C_L)` at times arbitrarily close to `Tm`:
the solution continues as long as `‖u_t‖ ≤ r0/(4 C_L)`. -/
theorem pde_maximal {u0 : Hd P} (hu0 : ‖u0‖ ≤ r0 / (2 * (2 * LA.K.CL))) :
    ∃ (Tm : ENNReal) (u : ℝ → Hd P), ENNReal.ofReal (aStarLA LA hr0) ≤ Tm ∧
      (∀ T : ℝ, 0 ≤ T → ENNReal.ofReal T < Tm →
        (setting LA r0 hr0).MildOn u0 u T ∧ (setting LA r0 hr0).InBall u T) ∧
      (∀ (T : ℝ) (y : ℝ → Hd P), (setting LA r0 hr0).MildOn u0 y T →
        (setting LA r0 hr0).InBall y T → ENNReal.ofReal T ≤ Tm) ∧
      (Tm ≠ ⊤ → ∀ T0 : ℝ, ENNReal.ofReal T0 < Tm →
        ∃ t, T0 < t ∧ ENNReal.ofReal t < Tm ∧ r0 / (2 * (2 * LA.K.CL)) < ‖u t‖) :=
  MildSetting.exists_maximal (D := setting LA r0 hr0) hu0

/-- **(b) Global existence from an a priori bound.** -/
theorem pde_global {u0 : Hd P} (hu0 : ‖u0‖ ≤ r0 / (2 * (2 * LA.K.CL)))
    (hbound : ∀ (T : ℝ) (y : ℝ → Hd P), (setting LA r0 hr0).MildOn u0 y T →
      (setting LA r0 hr0).InBall y T → ∀ s ∈ Icc 0 T, ‖y s‖ ≤ r0 / (2 * (2 * LA.K.CL))) :
    ∃ u : ℝ → Hd P, ∀ T : ℝ, 0 ≤ T →
      (setting LA r0 hr0).MildOn u0 u T ∧ (setting LA r0 hr0).InBall u T :=
  MildSetting.exists_global (D := setting LA r0 hr0) hu0 hbound

/-- **(c) Lipschitz dependence on `u_0`**: on `[0, aStarLA]`, `sup ‖u_t - v_t‖ ≤ 4 C_L ‖u_0 - v_0‖`;
in general `‖u_t - v_t‖ ≤ (4 C_L)^{⌈t/aStarLA⌉} ‖u_0 - v_0‖`. -/
theorem pde_lipschitz {u0 v0 : Hd P} {u v : ℝ → Hd P} {T : ℝ}
    (hu : (setting LA r0 hr0).MildOn u0 u T) (hv : (setting LA r0 hr0).MildOn v0 v T)
    (hub : (setting LA r0 hr0).InBall u T) (hvb : (setting LA r0 hr0).InBall v T) {t : ℝ}
    (ht : t ∈ Icc 0 T) :
    ‖u t - v t‖ ≤ (4 * LA.K.CL) ^ ⌈t / aStarLA LA hr0⌉₊ * ‖u0 - v0‖ := by
  have := MildSetting.lip_dep hu hv hub hvb ht
  have e : 2 * (setting LA r0 hr0).M = 4 * LA.K.CL := by show 2 * (2 * LA.K.CL) = _; ring
  rwa [e] at this

theorem pde_lipschitz_first_block {u0 v0 : Hd P} {u v : ℝ → Hd P} {b : ℝ} (hb0 : 0 ≤ b)
    (hb : b ≤ aStarLA LA hr0)
    (hu : (setting LA r0 hr0).MildOn u0 u b) (hv : (setting LA r0 hr0).MildOn v0 v b)
    (hub : (setting LA r0 hr0).InBall u b) (hvb : (setting LA r0 hr0).InBall v b) :
    ∀ t ∈ Icc 0 b, ‖u t - v t‖ ≤ 4 * LA.K.CL * ‖u0 - v0‖ := by
  intro t ht
  have := MildSetting.stab_local hb0 hb hu hv hub hvb t ht
  have e : 2 * (setting LA r0 hr0).M = 4 * LA.K.CL := by show 2 * (2 * LA.K.CL) = _; ring
  rwa [e] at this

/-- A noise-free mild solution (in the ball of radius `r0`) on `[0,T]`, packaged for T3-2; its
restarts at any `t_n` are mild solutions from `u_{t_n}` (`pde_block`), whence `MildBlockOn`
(`toMildBlockOn`). -/
structure PDESol (u0 : Hd P) (T : ℝ) where
  u : ℝ → Hd P
  mild : (setting LA r0 hr0).MildOn u0 u T
  inBall : (setting LA r0 hr0).InBall u T

/-! ### Blocks, matching `MildBlockOn` -/

/-- The kernel of the block with phase `ψ`: `W_ψ(τ) = R_ψ W_0(τ) R_{-ψ}`. -/
def blockW (ψ : ℝ) : ℝ → Hd P → Hd P := fun τ u => rotH P ψ (mildW0 LA τ (rotH P (-ψ) u))

/-- **Restarted blocks** `[t_n, t_n+T]`: a mild solution restarted at `t_n` is a mild solution
from `u_{t_n}` (the deterministic form of the block identity of the scheme). -/
theorem pde_block {u0 : Hd P} {u : ℝ → Hd P} {T : ℝ}
    (hu : (setting LA r0 hr0).MildOn u0 u T) (hub : (setting LA r0 hr0).InBall u T)
    {tn Tb : ℝ} (htn : 0 ≤ tn) (hTb : 0 ≤ Tb) (hle : tn + Tb ≤ T) :
    (setting LA r0 hr0).MildOn (u tn) (fun s => u (tn + s)) Tb :=
  MildSetting.mildOn_shift htn hTb (MildSetting.mildOn_mono hu hle)
    (MildSetting.inBall_mono hub hle)

/-- **The noise-free block in the frame `ψ`** (`D = 0`, `Z = 0`): from a mild solution `u` in the
frame `0` (initial datum `u0` with `p_ψ(R_ψ u0) = 0`) we build the `MildBlockOn` of `SchemeBounds`
for `ν = R_ψ u`, `S0 = U = e^{tL_ψ}`, `W = W_ψ`, `R = R_{ψ,δ}` (`λ_N = λ`), on `[0,θ]`, `θ ≤ T`. -/
def toMildBlockOn (ψ η θ : ℝ) {u0 : Hd P} {u : ℝ → Hd P} (hθ0 : 0 ≤ θ) (hθ : θ ≤ LA.K.T)
    (hη : 0 ≤ η) (hs : (setting LA r0 hr0).MildOn u0 u θ)
    (hb : (setting LA r0 hr0).InBall u θ)
    (hp : LA.I.prof.pCLM (-1) ψ (rotH P ψ u0) = 0) : MildBlockOn (Hd P) LA.K η θ where
  ν := fun s => rotH P ψ (u s)
  S0 := fun τ x => LA.I.T (-1) ψ τ x
  U := fun τ x => LA.I.T (-1) ψ τ x
  W := blockW LA ψ
  D := 0
  R := Rdet δ (2 * P.K * r) ψ
  Z := fun _ => 0
  θ_nonneg := hθ0
  θ_le := hθ
  cont := (rotH P ψ).continuous.comp_continuousOn hs.1
  mild := by
    intro t ht
    have e : u t = LA.I.T (-1) 0 t u0 -
        ∫ s in (0 : ℝ)..t, Wclm LA (t - s) (Rdet δ (2 * P.K * r) 0 (u s)) := hs.2 t ht
    have hint : IntervalIntegrable
        (fun s => Wclm LA (t - s) (Rdet δ (2 * P.K * r) 0 (u s))) MeasureTheory.volume 0 t :=
      (MildSetting.kernel_int (D := setting LA r0 hr0) hθ0
        (MildSetting.continuousOn_R_comp hs.1 hb)).1 t ht
    set Lr : Hd P →L[ℝ] Hd P := (rotH P ψ).restrictScalars ℝ with hLr
    have hLr' : ∀ v, Lr v = rotH P ψ v := fun v => rfl
    have h0 : u 0 = u0 := MildSetting.MildOn.zero hs hθ0
    have e1 : rotH P ψ (LA.I.T (-1) 0 t u0) = LA.I.T (-1) ψ t (rotH P ψ u0) :=
      (congrArg (fun L => L u0) (LA.I.T_rot (-1) ψ t)).symm
    have e2 : rotH P ψ (∫ s in (0 : ℝ)..t,
        Wclm LA (t - s) (Rdet δ (2 * P.K * r) 0 (u s))) =
        ∫ s in (0 : ℝ)..t, blockW LA ψ (t - s) (Rdet δ (2 * P.K * r) ψ (rotH P ψ (u s))) := by
      rw [← hLr', ← ContinuousLinearMap.intervalIntegral_comp_comm Lr hint]
      refine intervalIntegral.integral_congr fun s _ => ?_
      rw [hLr', Rdet_rot, blockW, rotH_cancel, mildW0_eq]
    have := congrArg (rotH P ψ) e
    rw [map_sub, e1, e2] at this
    show rotH P ψ (u t) = LA.I.T (-1) ψ t (rotH P ψ (u 0)) +
      (∫ s in (0 : ℝ)..t, LA.I.T (-1) ψ (t - s) (0 : Hd P)) -
      (∫ s in (0 : ℝ)..t, blockW LA ψ (t - s) (Rdet δ (2 * P.K * r) ψ (rotH P ψ (u s)))) + 0
    rw [h0]
    simp only [map_zero, intervalIntegral.integral_zero, add_zero]
    exact this
  hS0 := fun t ht => by
    have h0 : u 0 = u0 := MildSetting.MildOn.zero hs hθ0
    simp only [h0]
    exact norm_T_le_of_p LA hp ht.1 |>.trans (by rw [norm_rotH])
  hU := fun τ hτ x => norm_T_le LA ψ x hτ.1
  hW := fun τ hτ x => by
    show ‖rotH P ψ (mildW0 LA τ (rotH P (-ψ) x))‖ ≤ _
    rw [norm_rotH]
    refine (norm_mildW0_le LA hτ.1 _).trans ?_
    rw [norm_rotH]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right LA.hCL (by
      have := Real.rpow_nonneg hτ.1.le (-(1 / 2 : ℝ)); linarith)) (norm_nonneg _)
  hD := by
    rw [norm_zero]; have := LA.K.CD_nonneg; positivity
  hR := fun x _ => by
    have h := Nonlin.norm_RNof_rot_le P (smoothPer_qvec δ (2 * P.K * r)) ψ
      (ε := 0) (μw := P.lam) (M := 0) (fun k => by simp) abs_lam_le_one x
    refine h.trans ?_
    rw [zero_mul, add_zero]
    have := LA.hCR
    have := LA.K.CR_nonneg
    have hn := norm_nonneg x
    nlinarith [mul_nonneg hη hn, sq_nonneg ‖x‖]
  hZ := fun t _ => by
    rw [norm_zero]; positivity

end Main

end Inst

end T3
end Kuramoto
