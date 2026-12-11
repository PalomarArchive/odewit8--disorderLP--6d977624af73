module

public import KuramotoLean.Spaces
public import KuramotoLean.Pairing
public import KuramotoLean.Linear
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The linear-theory interface (blocks C2–C5)

Luçon–Poquet, arXiv:1505.00497, §2.3, App. B, App. C.

`LinearInputs P δ` packages what [LP, §§5–6] use of the linearised flow `e^{tL_{ψ,δ}}`: the
semigroups, the rank-one projection `P^0_ψ u = p_ψ(u) ∂_θ q_ψ`, and the bounds (2.16)–(2.19)
(proved in [LP, App. B] from [GLP] and Henry). They are
fields of a structure, never axioms.

**Design.**
* All spaces are `Hd P` (type without level). Semigroups are indexed by the *level* `s` of the data
  (`T s ψ t`); `T_incl` says that the semigroups at different levels agree on common data, so that
  the paper's statements "`H^{-2} → H^{-1}`" become: `T (-2) ψ t u` lies in the range of
  `inclH (-1) (-2)`, with a norm bound on the preimage.
* The profile enters only through `∂_θ q_0` (`ProfileData`); the block C5 facts (projection,
  rotation covariance, Lipschitz dependence of `p_ψ` on `ψ`) are proved from it.
* `Hd P` stores only the positive Fourier modes of *real* distributions, so multiplication by `i`
  there is a Hilbert transform `H`; an operator that is `ℂ`-linear on `Hd P` would commute with `H`.
  The semigroups, the projections and the functionals `p_ψ` are therefore only `ℝ`-linear
  (`Hd P →L[ℝ] Hd P`, `Hd P →L[ℝ] ℝ`), with `p_ψ u = Re ⟪R_ψ v_0, u⟫`. Only Fourier multipliers
  (`mapH`, `rotH`, `inclH`) are `ℂ`-linear. The pairing is `Re` of the complex inner product of
  `Hd P`; by `Pairing.lean` it is the `λ`-weighted `H^{-s}`–`H^s` duality.
* The analytic fields are the estimates (2.16), (2.17) = (B.14), `eq:cont_semigroup_m1` and
  (B.10)–(B.12) of [LP], with the paper's exponent ranges (`ε < 1/2`, `β ∈ [0,1]`, ...).
-/

@[expose] public section

noncomputable section

namespace Kuramoto

variable (P : Params)

/-- Apply a bounded operator on `L2` to every class component of `Hd P`. -/
def mapH (A : L2 →L[ℂ] L2) : Hd P →L[ℂ] Hd P :=
  LinearMap.mkContinuous
    { toFun := fun u => WithLp.toLp 2 (fun k => A (WithLp.ofLp u k))
      map_add' := fun u v => by ext k : 1; simp
      map_smul' := fun c u => by ext k : 1; simp }
    ‖A‖ (fun u => by
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
      rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ => by
        simpa using mul_pow ‖A‖ ‖WithLp.ofLp u k‖ 2 ▸
          pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm (WithLp.ofLp u k)) 2)

lemma mapH_apply (A : L2 →L[ℂ] L2) (u : Hd P) (k : Idx P.d) :
    WithLp.ofLp (mapH P A u) k = A (WithLp.ofLp u k) := rfl

/-- Rotation `R_ψ` on `Hd P`, componentwise [LP, App. A]. -/
def rotH (ψ : ℝ) : Hd P →L[ℂ] Hd P := mapH P (rot ψ)

/-- Inclusion of level `s` into level `t ≤ s` on `Hd P`. -/
def inclH (s t : ℝ) (h : t ≤ s) : Hd P →L[ℂ] Hd P := mapH P (incl s t h)

lemma norm_rotH (ψ : ℝ) (u : Hd P) : ‖rotH P ψ u‖ = ‖u‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun k _ => by rw [rotH, mapH_apply, norm_rot]

lemma rotH_zero : rotH P 0 = ContinuousLinearMap.id ℂ (Hd P) := by
  ext u k : 2
  simp [rotH, mapH_apply, rot_zero]

lemma rotH_add (ψ ψ' : ℝ) : rotH P (ψ + ψ') = (rotH P ψ).comp (rotH P ψ') := by
  ext u k : 2
  simp [rotH, mapH_apply, rot_add]

/-- Rotations preserve the inner product of `Hd P` (they are isometries). -/
lemma inner_rotH (ψ : ℝ) (x y : Hd P) : inner ℂ (rotH P ψ x) (rotH P ψ y) = inner ℂ x y :=
  LinearIsometry.inner_map_map (⟨(rotH P ψ).toLinearMap, norm_rotH P ψ⟩ : Hd P →ₗᵢ[ℂ] Hd P) x y

/-- Pointwise bound behind the Lipschitz dependence of `R_ψ v` on `ψ` when `v` has one more
derivative: `|e^{-imψ} - e^{-imψ'}| ≤ m |ψ - ψ'|`. -/
lemma norm_exp_rot_sub_le (n : ℕ) (ψ ψ' : ℝ) :
    ‖Complex.exp (((-(freq n * ψ) : ℝ) : ℂ) * Complex.I)
      - Complex.exp (((-(freq n * ψ')) : ℝ) * Complex.I)‖ ≤ freq n * |ψ - ψ'| := by
  have h : Complex.exp (((-(freq n * ψ) : ℝ) : ℂ) * Complex.I)
      - Complex.exp (((-(freq n * ψ')) : ℝ) * Complex.I) =
      Complex.exp (((-(freq n * ψ')) : ℝ) * Complex.I) *
        (Complex.exp (Complex.I * ((freq n * (ψ' - ψ) : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]
    congr 2
    push_cast; ring
  rw [h, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (freq_pos n), abs_sub_comm]

/-- Lipschitz estimate on `L2`: if `a'` is `a` with one more derivative (`a' n = freq n * a n`),
`‖R_ψ a - R_ψ' a‖ ≤ |ψ - ψ'| ‖a'‖`. -/
lemma norm_rot_sub_le (ψ ψ' : ℝ) (a a' : L2) (h : ∀ n, a' n = freq n * a n) :
    ‖rot ψ a - rot ψ' a‖ ≤ |ψ - ψ'| * ‖a'‖ := by
  refine lp.norm_le_of_tsum_le (p := 2) (by norm_num) (by positivity) ?_
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [mul_pow, norm_sq_eq_tsum a', ← tsum_mul_left]
  refine (summable_norm_sq _).tsum_le_tsum (fun n => ?_) ((summable_norm_sq a').mul_left _)
  change ‖rot ψ a n - rot ψ' a n‖ ^ 2 ≤ |ψ - ψ'| ^ 2 * ‖a' n‖ ^ 2
  have key : ‖rot ψ a n - rot ψ' a n‖ ≤ |ψ - ψ'| * ‖a' n‖ := by
    rw [rot_apply, rot_apply, ← sub_mul, norm_mul, h n, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (freq_pos n)]
    calc _ ≤ freq n * |ψ - ψ'| * ‖a n‖ :=
          mul_le_mul_of_nonneg_right (norm_exp_rot_sub_le n ψ ψ') (norm_nonneg _)
      _ = _ := by ring
  calc _ ≤ (|ψ - ψ'| * ‖a' n‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) key 2
    _ = _ := mul_pow _ _ _

lemma norm_rotH_sub_le (ψ ψ' : ℝ) (a a' : Hd P) (h : ∀ k n, WithLp.ofLp a' k n = freq n * WithLp.ofLp a k n) :
    ‖rotH P ψ a - rotH P ψ' a‖ ≤ |ψ - ψ'| * ‖a'‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  have := norm_rot_sub_le ψ ψ' (WithLp.ofLp a k) (WithLp.ofLp a' k) (h k)
  have e : (rotH P ψ a - rotH P ψ' a) k = rot ψ (WithLp.ofLp a k) - rot ψ' (WithLp.ofLp a k) := rfl
  rw [e]
  calc _ ≤ (|ψ - ψ'| * ‖WithLp.ofLp a' k‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) this 2
    _ = _ := mul_pow _ _ _

/-! ## Profile data and the rank-one projections (block C5) -/

/-- The data behind the projection `P^0_ψ u = p_ψ(u) ∂_θ q_ψ` of [LP, §2.3, App. C].

We keep the stationary profile abstract, through its translation mode only: `dq s` is the
vector `∂_θ q_0` read at level `s` (the same distribution has a different `L2` representative at
each level, related by `inclH`), and `v0 s` is the fixed smooth vector `v_0` read at level `s`
(it lies at every level, since it is smooth). Then `q_ψ`, `∂_θ q_ψ = R_ψ ∂_θ q_0` and
`v_ψ = R_ψ v_0` are obtained by `rotH`, so `ψ ↦ p_ψ` is obtained by rotating a smooth vector,
without Kato's holomorphic families. This is cleaner than carrying a map
`ψ ↦ q_ψ` with its derivative: rotation covariance is then built in, and the only property of `q`
the projection uses is `∂_θ q_0`. -/
structure ProfileData (P : Params) where
  /-- `∂_θ q_0` read at level `s`. -/
  dq : ℝ → Hd P
  /-- The representatives at different levels are the same distribution. -/
  dq_incl : ∀ s t (h : t ≤ s), inclH P s t h (dq s) = dq t
  /-- The smooth vector `v_0`, read at level `s`. -/
  v0 : ℝ → Hd P
  /-- Same distribution at all levels. -/
  v0_incl : ∀ s t (h : t ≤ s), inclH P s t h (v0 s) = v0 t
  /-- Normalisation `p_0(∂_θ q_0) = Re ⟨v_0, ∂_θ q_0⟩ = 1` [LP, §2.3]. For data at level `s ≤ -1`,
  `v_0` is read at level `-s`. -/
  pdq : ∀ s, s ≤ -1 → (inner ℂ (v0 (-s)) (dq s)).re = 1

namespace ProfileData

variable {P} (D : ProfileData P)

/-- The (real-linear) functional `p_ψ u = Re ⟨R_ψ v_0, u⟩` on data at level `s` (`v_0` read at
level `-s`). -/
def pCLM (s ψ : ℝ) : Hd P →L[ℝ] ℝ :=
  Complex.reCLM.comp ((innerSL ℂ (rotH P ψ (D.v0 (-s)))).restrictScalars ℝ)

lemma pCLM_apply (s ψ : ℝ) (u : Hd P) :
    D.pCLM s ψ u = (inner ℂ (rotH P ψ (D.v0 (-s))) u).re := rfl

/-- The rank-one projection `P^0_ψ u = p_ψ(u) ∂_θ q_ψ` at level `s`. -/
def P0 (s ψ : ℝ) : Hd P →L[ℝ] Hd P := (D.pCLM s ψ).smulRight (rotH P ψ (D.dq s))

/-- The complementary projection `P^s_ψ = 1 - P^0_ψ`. -/
def Ps (s ψ : ℝ) : Hd P →L[ℝ] Hd P := ContinuousLinearMap.id ℝ (Hd P) - D.P0 s ψ

lemma P0_apply (s ψ : ℝ) (u : Hd P) :
    D.P0 s ψ u = D.pCLM s ψ u • rotH P ψ (D.dq s) := rfl

/-- `p_ψ(∂_θ q_ψ) = 1`, by rotation invariance of the pairing. -/
lemma pCLM_dq {s : ℝ} (hs : s ≤ -1) (ψ : ℝ) : D.pCLM s ψ (rotH P ψ (D.dq s)) = 1 := by
  rw [pCLM_apply, inner_rotH]; exact D.pdq s hs

/-- **`P^0_ψ` is a projection** (C5): `P^0_ψ ∘ P^0_ψ = P^0_ψ`. -/
theorem P0_comp_P0 {s : ℝ} (hs : s ≤ -1) (ψ : ℝ) : (D.P0 s ψ).comp (D.P0 s ψ) = D.P0 s ψ := by
  ext u : 1
  simp only [ContinuousLinearMap.comp_apply, P0_apply, map_smul, D.pCLM_dq hs ψ, one_smul]

/-- `P^s_ψ` is a projection too. -/
theorem Ps_comp_Ps {s : ℝ} (hs : s ≤ -1) (ψ : ℝ) : (D.Ps s ψ).comp (D.Ps s ψ) = D.Ps s ψ := by
  have h := D.P0_comp_P0 hs ψ
  ext u : 1
  have := congrArg (fun A => A u) h
  simp only [ContinuousLinearMap.comp_apply] at this
  simp only [Ps, ContinuousLinearMap.comp_apply, sub_apply,
    ContinuousLinearMap.id_apply, map_sub, this]
  abel

/-- `P^0_ψ P^s_ψ = 0`. -/
theorem P0_comp_Ps {s : ℝ} (hs : s ≤ -1) (ψ : ℝ) : (D.P0 s ψ).comp (D.Ps s ψ) = 0 := by
  have h := D.P0_comp_P0 hs ψ
  ext u : 1
  have := congrArg (fun A => A u) h
  simp only [ContinuousLinearMap.comp_apply] at this
  simp [Ps, this]

/-- **Rotation covariance of the projection** (C5): `R_ψ P^0_0 = P^0_ψ R_ψ`. -/
theorem rotH_comp_P0 (s ψ : ℝ) : ((rotH P ψ).restrictScalars ℝ).comp (D.P0 s 0) = (D.P0 s ψ).comp ((rotH P ψ).restrictScalars ℝ) := by
  ext u : 1
  simp only [ContinuousLinearMap.comp_apply, P0_apply, map_smul, pCLM_apply,
    ContinuousLinearMap.coe_restrictScalars', inner_rotH, rotH_zero, ContinuousLinearMap.id_apply]

/-- **Rotation covariance of `P^s`**. -/
theorem rotH_comp_Ps (s ψ : ℝ) : ((rotH P ψ).restrictScalars ℝ).comp (D.Ps s 0) = (D.Ps s ψ).comp ((rotH P ψ).restrictScalars ℝ) := by
  have h := D.rotH_comp_P0 s ψ
  ext u : 1
  have := congrArg (fun A => A u) h
  simp only [ContinuousLinearMap.comp_apply] at this
  simp only [Ps, ContinuousLinearMap.comp_apply, sub_apply,
    ContinuousLinearMap.id_apply, map_sub, this]

/-- The reading of `v_0` at level `1 - s` is `v_0` at level `-s` with one more derivative:
`a'ₙ = (n+1) aₙ` coefficientwise. -/
lemma v0_coeff (s : ℝ) (k : Idx P.d) (n : ℕ) :
    WithLp.ofLp (D.v0 (1 - s)) k n = freq n * WithLp.ofLp (D.v0 (-s)) k n := by
  have h := congrArg (fun w : Hd P => WithLp.ofLp w k n) (D.v0_incl (1 - s) (-s) (by linarith))
  simp only [inclH, mapH_apply, incl, mult_apply] at h
  have hf := freq_pos n
  rw [← h]
  have e : freq n ^ (-s - (1 - s)) = (freq n)⁻¹ := by
    rw [show -s - (1 - s) = (-1 : ℝ) by ring, Real.rpow_neg_one]
  rw [e]
  have : (freq n : ℂ) ≠ 0 := by exact_mod_cast hf.ne'
  push_cast
  field_simp

/-- **Lipschitz dependence of `p_ψ` on `ψ`** in operator norm (C5): since `v_0` has one extra
derivative (it is read at level `1 - s`),
`‖p_ψ - p_ψ'‖ ≤ ‖v_0^{(1-s)}‖ |ψ - ψ'|`. -/
theorem norm_pCLM_sub_le (s ψ ψ' : ℝ) :
    ‖D.pCLM s ψ - D.pCLM s ψ'‖ ≤ ‖D.v0 (1 - s)‖ * |ψ - ψ'| := by
  have h1 := norm_rotH_sub_le P ψ ψ' _ _ (fun k n => D.v0_coeff s k n)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
  rw [ContinuousLinearMap.sub_apply, pCLM_apply, pCLM_apply, ← Complex.sub_re, ← inner_sub_left,
    Real.norm_eq_abs]
  calc _ ≤ ‖inner ℂ (rotH P ψ (D.v0 (-s)) - rotH P ψ' (D.v0 (-s))) u‖ := Complex.abs_re_le_norm _
    _ ≤ ‖rotH P ψ (D.v0 (-s)) - rotH P ψ' (D.v0 (-s))‖ * ‖u‖ := norm_inner_le_norm _ _
    _ ≤ _ := by
      rw [mul_comm ‖D.v0 (1 - s)‖]; gcongr

/-- `ψ ↦ p_ψ` is Lipschitz, hence continuous, for the operator norm. -/
theorem continuous_pCLM (s : ℝ) : Continuous (fun ψ => D.pCLM s ψ) := by
  refine continuous_iff_continuousAt.2 fun ψ => ?_
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨ε / (‖D.v0 (1 - s)‖ + 1), by positivity, fun ψ' hψ' => ?_⟩
  rw [Real.dist_eq] at hψ'
  rw [dist_eq_norm]
  have hv : 0 < ‖D.v0 (1 - s)‖ + 1 := by positivity
  calc ‖D.pCLM s ψ' - D.pCLM s ψ‖ ≤ ‖D.v0 (1 - s)‖ * |ψ' - ψ| := D.norm_pCLM_sub_le s ψ' ψ
    _ ≤ (‖D.v0 (1 - s)‖ + 1) * |ψ' - ψ| := by gcongr; linarith
    _ < (‖D.v0 (1 - s)‖ + 1) * (ε / (‖D.v0 (1 - s)‖ + 1)) := by gcongr
    _ = ε := by field_simp

/-- The projection `P^{0,*}` on `ker L*` [LP, App. B, Prop. reg_semigroup_adjoint]:
`P^{0,*} u = p̃(u) v_0`, with `p̃ = ⟨R_ψ ∂_θ q_0, ·⟩`. It acts on data at level `t ≥ 1`
(`v_0` read at level `t`, `∂_θ q_0` at level `-t`); it is the adjoint of `P0 (-t) ψ`
(`P0adj_adjoint`). -/
def P0adj (t ψ : ℝ) : Hd P →L[ℝ] Hd P :=
  (Complex.reCLM.comp ((innerSL ℂ (rotH P ψ (D.dq (-t)))).restrictScalars ℝ)).smulRight
    (rotH P ψ (D.v0 t))

lemma P0adj_apply (t ψ : ℝ) (u : Hd P) :
    D.P0adj t ψ u = (inner ℂ (rotH P ψ (D.dq (-t))) u).re • rotH P ψ (D.v0 t) := rfl

/-- `P^{0,*}` at level `t` is the Hilbert adjoint of `P^0` at level `-t`, for the pairing of
`Pairing.lean`: `⟨x, P^0 u⟩ = ⟨P^{0,*} x, u⟩`. -/
theorem P0adj_adjoint (t ψ : ℝ) (x u : Hd P) :
    (inner ℂ x (D.P0 (-t) ψ u)).re = (inner ℂ (D.P0adj t ψ x) u).re := by
  have h : ∀ a b : Hd P, (inner ℂ a b).re = (inner ℂ b a).re := fun a b => by
    rw [← inner_conj_symm a b, Complex.conj_re]
  rw [P0_apply, P0adj_apply, pCLM_apply, neg_neg,
    RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_right,
    inner_smul_left]
  simp [Complex.mul_re]
  rw [h x (rotH P ψ (D.dq (-t)))]
  ring

lemma rotH_inclH (ψ s t : ℝ) (h : t ≤ s) (u : Hd P) :
    rotH P ψ (inclH P s t h u) = inclH P s t h (rotH P ψ u) := by
  ext k n
  simp only [rotH, inclH, mapH_apply, rot_apply, incl, mult_apply]
  ring

lemma inner_inclH_swap (s t : ℝ) (h1 : t ≤ s) (h2 : -s ≤ -t) (x y : Hd P) :
    inner ℂ (inclH P (-t) (-s) h2 x) y = inner ℂ x (inclH P s t h1 y) := by
  have e : -s - -t = t - s := by ring
  rw [PiLp.inner_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun n => ?_
  simp only [inclH, mapH_apply, incl, mult_apply, e]
  simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

/-- `P^{0,*}` is compatible with the inclusion of levels: `inclH ∘ P^{0,*}_s = P^{0,*}_t ∘ inclH`
(for `t ≤ s`). -/
theorem P0adj_incl (s t ψ : ℝ) (h : t ≤ s) (u : Hd P) :
    inclH P s t h (D.P0adj s ψ u) = D.P0adj t ψ (inclH P s t h u) := by
  have h2 : -s ≤ -t := by linarith
  have hd : D.dq (-s) = inclH P (-t) (-s) h2 (D.dq (-t)) := (D.dq_incl (-t) (-s) h2).symm
  rw [P0adj_apply, P0adj_apply, hd, rotH_inclH, inner_inclH_swap s t h h2,
    RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul,
    ← rotH_inclH, D.v0_incl s t h]

end ProfileData

open Real in
/-- **The linear-theory inputs** for the linearised operator `L_{ψ,δ}` [LP, (2.13)] at the
disorder strength `δ`. Constants must be uniform for `δ ≤ δ₂` ([LP, Prop. B.4]); the dependence
on `δ` is implicit in the fields. The analytic fields are the statements of [LP] verbatim, with
`‖x‖_{s}` read through `inclH`: "`x ∈ H^{a}` with `‖x‖_a ≤ M`" for `x` at level `b ≤ a`
means `∃ y` (level `a`) with `inclH a b y = x` and `‖y‖ ≤ M`.

Choice for the adjoint estimates: one fixed `γadj > 0` (= `γ_{L*}`) is a field, and the bounds
hold for every `γ ∈ [0, γadj)` with a constant `Cadj β γ`. -/
structure LinearInputs (P : Params) (δ : ℝ) (prof : ProfileData P) where
  /-- The semigroup `S_ψ(t) = e^{t L_{ψ,δ}}` acting on data at level `s` [LP, App. B]. -/
  T : ℝ → ℝ → ℝ → (Hd P →L[ℝ] Hd P)
  /-- The adjoint semigroup `S*_ψ(t) = e^{t L*_{ψ,δ}}` on data at level `s`. -/
  Tadj : ℝ → ℝ → ℝ → (Hd P →L[ℝ] Hd P)
  /-- Semigroup law, `S(0) = 1`. -/
  T_zero : ∀ s ψ, T s ψ 0 = ContinuousLinearMap.id ℝ (Hd P)
  /-- Semigroup law, `S(t + t') = S(t) S(t')` for `t, t' ≥ 0`. -/
  T_add : ∀ s ψ t t', 0 ≤ t → 0 ≤ t' → T s ψ (t + t') = (T s ψ t).comp (T s ψ t')
  /-- The semigroups at different levels agree on common data (inclusion `H^s ⊂ H^t`). -/
  T_incl : ∀ s t (h : t ≤ s) ψ τ, ((inclH P s t h).restrictScalars ℝ).comp (T s ψ τ) = (T t ψ τ).comp ((inclH P s t h).restrictScalars ℝ)
  /-- Same compatibility for the adjoint semigroups. -/
  Tadj_incl : ∀ s t (h : t ≤ s) ψ τ,
    ((inclH P s t h).restrictScalars ℝ).comp (Tadj s ψ τ) = (Tadj t ψ τ).comp ((inclH P s t h).restrictScalars ℝ)
  /-- **Rotation covariance** `S_ψ(t) R_ψ = R_ψ S_0(t)` ([LP, §2.3]: `L_ψ = R_ψ L_0 R_{-ψ}`). -/
  T_rot : ∀ s ψ τ, (T s ψ τ).comp ((rotH P ψ).restrictScalars ℝ) = ((rotH P ψ).restrictScalars ℝ).comp (T s 0 τ)
  /-- `∂_θ q_ψ` is stationary, `L ∂_θ q = 0` (block C1, `Lop_deriv_q`), so `S(t) ∂_θ q_ψ = ∂_θ q_ψ`. -/
  T_dq : ∀ s ψ τ, 0 ≤ τ → T s ψ τ (rotH P ψ (prof.dq s)) = rotH P ψ (prof.dq s)
  /-- `p_ψ ∘ S_ψ(t) = p_ψ` (`p_ψ` is a left eigenvector, [LP, §2.3]). Together with `T_dq`
  this gives that `S(t)` commutes with `P^0_ψ` (`T_comm_P0`). -/
  p_T : ∀ s ψ τ (u : Hd P), s ≤ -1 → 0 ≤ τ → prof.pCLM s ψ (T s ψ τ u) = prof.pCLM s ψ u
  /-- Duality `⟨S(t) u, h⟩ = ⟨u, S*(t) h⟩` for `u` at level `-s`, `h` at level `s`
  [LP, App. B]. -/
  dual : ∀ s ψ τ (u h : Hd P), 0 ≤ τ →
    (inner ℂ h (T (-s) ψ τ u)).re = (inner ℂ (Tadj s ψ τ h) u).re
  /-- The spectral gap `γ_L > 0` of [LP, (2.16)]. -/
  γL : ℝ
  /-- The constant `C_L` of [LP, (2.16)]. -/
  CL : ℝ
  γL_pos : 0 < γL
  CL_pos : 0 < CL
  /-- **(2.16)** (`ineq:L 1`), `t > 0`: `‖e^{tL_ψ} P^s_ψ u‖_{-1} ≤ C_L e^{-γ_L t} ‖P^s_ψ u‖_{-1}`. -/
  decay : ∀ ψ τ (u : Hd P), 0 < τ →
    ‖T (-1) ψ τ (prof.Ps (-1) ψ u)‖ ≤ CL * exp (-γL * τ) * ‖prof.Ps (-1) ψ u‖
  /-- The constant of (2.17) = (B.14). -/
  Csm : ℝ
  Csm_pos : 0 < Csm
  /-- **(2.17) = (B.14)** (`eq:reg_semigroup_m1`), all `h ∈ H^{-2}`, `t > 0`:
  `‖e^{tL} h‖_{-1} ≤ C (1 + 1/√t) ‖h‖_{-2}`. -/
  smoothing : ∀ ψ τ (h : Hd P), 0 < τ → ∃ b : Hd P,
    inclH P (-1) (-2) (by norm_num) b = T (-2) ψ τ h ∧
      ‖b‖ ≤ Csm * (1 + 1 / Real.sqrt τ) * ‖h‖
  /-- The constant (depending on `ε`) of `eq:cont_semigroup_m1`. -/
  Ccont : ℝ → ℝ
  Ccont_pos : ∀ ε, 0 < ε → ε < 1 / 2 → 0 < Ccont ε
  /-- **`eq:cont_semigroup_m1`**, `ε ∈ (0, 1/2)`, `t > 0`, `u ≥ 0`, `h ∈ H^{-2}`:
  `‖e^{(t+u)L} h − e^{tL} h‖_{-1} ≤ C u^ε (1 + t^{-(1/2+ε)}) ‖h‖_{-2}`. -/
  cont : ∀ ε, 0 < ε → ε < 1 / 2 → ∀ ψ τ u (h : Hd P), 0 < τ → 0 ≤ u → ∃ b : Hd P,
    inclH P (-1) (-2) (by norm_num) b = T (-2) ψ (τ + u) h - T (-2) ψ τ h ∧
      ‖b‖ ≤ Ccont ε * u ^ ε * (1 + τ ^ (-(1 / 2 + ε))) * ‖h‖
  /-- The gap `γ_{L*} > 0` of [LP, Prop. reg_semigroup_adjoint]. -/
  γadj : ℝ
  γadj_pos : 0 < γadj
  /-- Constants `C(β, γ)` of (B.10), (B.11). -/
  Cadj : ℝ → ℝ → ℝ
  Cadj_pos : ∀ β γ, 0 < Cadj β γ
  /-- Constants `C(β, β')` of (B.12) (absent in the paper, produced by its proof). -/
  Cadj2 : ℝ → ℝ → ℝ
  Cadj2_pos : ∀ β β', 0 < Cadj2 β β'
  /-- **(B.10)** (`eq:reg_semigroup_adjoint_m1`), `γ ∈ [0, γ_{L*})`, `β ∈ [0,1]`, `t > 0`,
  `u ∈ H^1`: `‖e^{tL*}(1−P^{0,*})u‖_{1+2β} ≤ C e^{-γt} t^{-β} ‖(1−P^{0,*})u‖_1`. -/
  adj_reg_proj : ∀ β (hβ : 0 ≤ β), β ≤ 1 → ∀ γ, 0 ≤ γ → γ < γadj → ∀ ψ τ (u : Hd P), 0 < τ →
    ∃ b : Hd P, inclH P (1 + 2 * β) 1 (by linarith) b =
        Tadj 1 ψ τ (u - prof.P0adj 1 ψ u) ∧
      ‖b‖ ≤ Cadj β γ * exp (-γ * τ) * τ ^ (-β) * ‖u - prof.P0adj 1 ψ u‖
  /-- **(B.11)** (`eq:reg_semigroup_adjoint`), same range:
  `‖e^{tL*}u‖_{1+2β} ≤ C (1 + e^{-γt} t^{-β}) ‖u‖_1`. -/
  adj_reg : ∀ β (hβ : 0 ≤ β), β ≤ 1 → ∀ γ, 0 ≤ γ → γ < γadj → ∀ ψ τ (u : Hd P), 0 < τ →
    ∃ b : Hd P, inclH P (1 + 2 * β) 1 (by linarith) b = Tadj 1 ψ τ u ∧
      ‖b‖ ≤ Cadj β γ * (1 + exp (-γ * τ) * τ ^ (-β)) * ‖u‖
  /-- **(B.12)** (`eq:reg_semigroup_adjoint_2`), `β, β' ≥ 0`, `β + β' ≤ 1`, `t > 0`,
  `h ∈ H^{1+2β+2β'}`: `‖(e^{tL*} − 1) h‖_{1+2β'} ≤ C t^β ‖(1−P^{0,*}) h‖_{1+2β'+2β}`
  (the input `h` is included into level `1`; the right-hand side is read at level
  `1+2β+2β'`). -/
  adj_incr : ∀ β β' (hβ : 0 ≤ β) (hβ' : 0 ≤ β'), β + β' ≤ 1 → ∀ ψ τ (h : Hd P), 0 < τ →
    ∃ b : Hd P, inclH P (1 + 2 * β') 1 (by linarith) b =
        Tadj 1 ψ τ (inclH P (1 + 2 * β + 2 * β') 1 (by linarith) h) -
          inclH P (1 + 2 * β + 2 * β') 1 (by linarith) h ∧
      ‖b‖ ≤ Cadj2 β β' * τ ^ β * ‖h - prof.P0adj (1 + 2 * β + 2 * β') ψ h‖
  /-- **Adjoint semigroup law** `e^{(t+t')L*} = e^{tL*} e^{t'L*}`, `t, t' ≥ 0`.
  T1 trust boundary ([21]). -/
  Tadj_add : ∀ s ψ t t', 0 ≤ t → 0 ≤ t' → Tadj s ψ (t + t') = (Tadj s ψ t).comp (Tadj s ψ t')
  /-- **`P^{0,*}`-invariance**: `e^{tL*}` commutes with `P^{0,*}` (`P^{0,*}` projects on `ker L*`,
  and `L*` preserves the splitting), on data at level `1`. T1 trust boundary ([21]). -/
  Tadj_comm_P0adj : ∀ ψ τ, 0 ≤ τ →
    (Tadj 1 ψ τ).comp (prof.P0adj 1 ψ) = (prof.P0adj 1 ψ).comp (Tadj 1 ψ τ)

/-- The profile data of `I` (the parameter `prof`). -/
abbrev LinearInputs.prof {P : Params} {δ : ℝ} {D : ProfileData P} (_ : LinearInputs P δ D) :
    ProfileData P := D

namespace LinearInputs

variable {P : Params} {δ : ℝ} {D : ProfileData P} (I : LinearInputs P δ D)

/-- `S_ψ(t)` commutes with `P^0_ψ` [LP, §2.3] (consequence of `T_dq` and `p_T`). -/
theorem T_comm_P0 {s : ℝ} (hs : s ≤ -1) (ψ τ : ℝ) (hτ : 0 ≤ τ) :
    (I.T s ψ τ).comp (I.prof.P0 s ψ) = (I.prof.P0 s ψ).comp (I.T s ψ τ) := by
  ext u : 1
  simp only [ContinuousLinearMap.comp_apply, ProfileData.P0_apply, map_smul, I.T_dq s ψ τ hτ,
    I.p_T s ψ τ u hs hτ]

/-- `S_ψ(t)` commutes with `P^s_ψ`. -/
theorem T_comm_Ps {s : ℝ} (hs : s ≤ -1) (ψ τ : ℝ) (hτ : 0 ≤ τ) :
    (I.T s ψ τ).comp (I.prof.Ps s ψ) = (I.prof.Ps s ψ).comp (I.T s ψ τ) := by
  have h := I.T_comm_P0 hs ψ τ hτ
  ext u : 1
  have := congrArg (fun A => A u) h
  simp only [ContinuousLinearMap.comp_apply] at this
  simp only [ProfileData.Ps, ContinuousLinearMap.comp_apply, sub_apply,
    ContinuousLinearMap.id_apply, map_sub, this]

end LinearInputs

end Kuramoto
