module

public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.FDeriv.Norm
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Topology.UniformSpace.CompactConvergence

/-!
# T2-4 (analysis half): smoothness and Hessian bound for `x ↦ cosh (λ ‖x‖)`

`f x = cosh (λ ‖x‖) = g (‖x‖²)` with `g y = ∑ λ^{2k} y^k / (2k)!` entire.
* `coshFun_contDiff` : `f` is `C^∞`.
* `fderiv_coshFun`, `hessian_coshFun` : `f' x h = 2 g'(‖x‖²) ⟪x,h⟫`,
  `f'' x (h,h) = 2 g'(‖x‖²) ‖h‖² + 4 g''(‖x‖²) ⟪x,h⟫²`.
* `hessian_coshFun_le` : `f'' x (h,h) ≤ λ² f x ‖h‖²`; `sum_hessian_coshFun_le` : for finitely many `v_j`.
* `coshFun_bounds_on_compact`, `*_uniformContinuousOn` : range hypotheses for the GMT.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Kuramoto.T2

open scoped ContDiff
open Set

/-! ### Entire power series -/

/-- Sum of the power series `∑ c k y^k`. -/
def PS (c : ℕ → ℝ) (y : ℝ) : ℝ := ∑' k, c k * y ^ k

/-- Coefficients of the derivative series. -/
def shiftC (c : ℕ → ℝ) (k : ℕ) : ℝ := ((k : ℝ) + 1) * c (k + 1)

/-- Entire: `∑ c k R^k` converges absolutely for every `R`. -/
def Ent (c : ℕ → ℝ) : Prop := ∀ R : ℝ, Summable fun k => ‖c k * R ^ k‖

lemma Ent.summable {c : ℕ → ℝ} (h : Ent c) (R : ℝ) : Summable fun k => c k * R ^ k :=
  (h R).of_norm

lemma succ_mul_pow_le (R : ℝ) (hR : 0 ≤ R) (k : ℕ) : ((k : ℝ) + 1) * R ^ k ≤ (R + 1) ^ (k + 1) := by
  rw [add_pow]
  have := Finset.single_le_sum (f := fun m => R ^ m * 1 ^ (k + 1 - m) * ((k + 1).choose m : ℝ))
    (fun m _ => by positivity) (Finset.mem_range.2 (show k < k + 1 + 1 by omega))
  simp only [one_pow, mul_one] at this ⊢
  have hc : ((k + 1).choose k : ℝ) = k + 1 := by
    rw [Nat.choose_succ_self_right]; push_cast; ring
  rw [hc] at this
  linarith

lemma Ent.shift {c : ℕ → ℝ} (h : Ent c) : Ent (shiftC c) := by
  intro R
  have h1 := (summable_nat_add_iff 1).2 (h (|R| + 1))
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) h1
  have := succ_mul_pow_le |R| (abs_nonneg R) k
  simp only [shiftC, norm_mul, norm_pow, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0:ℝ) ≤ (k:ℝ) + 1)]
  calc ((k : ℝ) + 1) * |c (k + 1)| * |R| ^ k = |c (k + 1)| * (((k : ℝ) + 1) * |R| ^ k) := by ring
    _ ≤ |c (k + 1)| * (|R| + 1) ^ (k + 1) := by gcongr
    _ = _ := by simp [abs_of_nonneg (by positivity : (0:ℝ) ≤ |R| + 1)]

lemma hasDerivAt_PS {c : ℕ → ℝ} (h : Ent c) (y : ℝ) : HasDerivAt (PS c) (PS (shiftC c) y) y := by
  set ρ : ℝ := |y| + 1 with hρ
  have hρ0 : 0 < ρ := by positivity
  have hu : Summable fun n : ℕ => ‖c n‖ * n * ρ ^ (n - 1) := by
    refine (summable_nat_add_iff 1).1 ?_
    refine ((h.shift ρ).congr fun k => ?_)
    simp only [shiftC, norm_mul, norm_pow, Real.norm_eq_abs, abs_of_pos hρ0,
      abs_of_nonneg (by positivity : (0:ℝ) ≤ (k:ℝ) + 1)]
    push_cast
    ring_nf
  have hyt : y ∈ Ioo (-ρ) ρ := by
    constructor <;> cases abs_cases y <;> linarith
  have key := hasDerivAt_tsum_of_isPreconnected (g := fun n z => c n * z ^ n)
    (g' := fun n z => c n * (n * z ^ (n - 1))) hu isOpen_Ioo isPreconnected_Ioo
    (fun n z _ => by simpa using (hasDerivAt_pow n z).const_mul (c n))
    (fun n z hz => by
      have hz' : |z| ≤ ρ := abs_le.2 ⟨hz.1.le, hz.2.le⟩
      simp only [norm_mul, norm_pow, Real.norm_eq_abs, Nat.abs_cast]
      calc |c n| * ((n : ℝ) * |z| ^ (n - 1)) ≤ |c n| * ((n : ℝ) * ρ ^ (n - 1)) := by gcongr
        _ = _ := by simp [mul_assoc])
    hyt (h.summable y) hyt
  have e : ∑' n : ℕ, c n * ((n : ℝ) * y ^ (n - 1)) = PS (shiftC c) y := by
    have hsm : Summable fun n : ℕ => c n * ((n : ℝ) * y ^ (n - 1)) := by
      refine (summable_nat_add_iff 1).1 ?_
      refine (Ent.summable h.shift y).congr fun k => ?_
      simp only [shiftC, Nat.add_sub_cancel]
      push_cast
      ring
    rw [hsm.tsum_eq_zero_add]
    simp only [PS, shiftC]
    simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    refine tsum_congr fun k => ?_
    ring
  rw [e] at key
  exact key

lemma contDiff_PS {c : ℕ → ℝ} (h : Ent c) (n : ℕ) : ContDiff ℝ n (PS c) := by
  induction n generalizing c with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact continuous_iff_continuousAt.2 fun y => (hasDerivAt_PS h y).continuousAt
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨fun y => (hasDerivAt_PS h y).differentiableAt, by simp, ?_⟩
    have : deriv (PS c) = PS (shiftC c) := funext fun y => (hasDerivAt_PS h y).deriv
    rw [this]
    exact ih h.shift

lemma contDiff_PS_infty {c : ℕ → ℝ} (h : Ent c) : ContDiff ℝ ∞ (PS c) :=
  contDiff_infty.2 fun n => contDiff_PS h n

/-! ### The series of `cosh (λ √y)` -/

/-- Coefficients `λ^{2k} / (2k)!`. -/
def cC (lam : ℝ) (k : ℕ) : ℝ := lam ^ (2 * k) / ((2 * k).factorial : ℝ)

/-- `g y = ∑ λ^{2k} y^k/(2k)!`, the entire function with `g (r²) = cosh (λ r)`. -/
def gF (lam : ℝ) : ℝ → ℝ := PS (cC lam)
/-- First derivative of `gF`. -/
def gF1 (lam : ℝ) : ℝ → ℝ := PS (shiftC (cC lam))
/-- Second derivative of `gF`. -/
def gF2 (lam : ℝ) : ℝ → ℝ := PS (shiftC (shiftC (cC lam)))

lemma cC_nonneg (lam : ℝ) (k : ℕ) : 0 ≤ cC lam k := by
  unfold cC
  have : 0 ≤ lam ^ (2 * k) := (even_two_mul k).pow_nonneg lam
  positivity

lemma norm_cC_mul_pow (lam R : ℝ) (k : ℕ) :
    ‖cC lam k * R ^ k‖ = (lam * √|R|) ^ (2 * k) / ((2 * k).factorial : ℝ) := by
  have h1 : (lam * √|R|) ^ (2 * k) = lam ^ (2 * k) * |R| ^ k := by
    rw [mul_pow, pow_mul (√|R|) 2 k, Real.sq_sqrt (abs_nonneg R)]
  rw [h1, norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (cC_nonneg lam k)]
  unfold cC
  ring

lemma ent_cC (lam : ℝ) : Ent (cC lam) := fun R => by
  simpa only [norm_cC_mul_pow] using (Real.hasSum_cosh (lam * √|R|)).summable

lemma cC_rec (lam : ℝ) (k : ℕ) :
    (2 * (k : ℝ) + 2) * (2 * k + 1) * cC lam (k + 1) = lam ^ 2 * cC lam k := by
  have h1 : (2 * (k + 1)).factorial = (2 * k + 2) * (2 * k + 1) * (2 * k).factorial := by
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]; ring
  unfold cC
  rw [h1, show 2 * (k + 1) = 2 * k + 2 by ring]
  push_cast
  have : ((2 * (k : ℝ) + 2) * (2 * k + 1)) ≠ 0 := by positivity
  have h2 : ((2 * k).factorial : ℝ) ≠ 0 := by positivity
  rw [pow_add]
  field_simp

lemma gF_hasDerivAt (lam y : ℝ) : HasDerivAt (gF lam) (gF1 lam y) y := hasDerivAt_PS (ent_cC lam) y
lemma gF1_hasDerivAt (lam y : ℝ) : HasDerivAt (gF1 lam) (gF2 lam y) y :=
  hasDerivAt_PS (ent_cC lam).shift y

lemma gF_contDiff (lam : ℝ) : ContDiff ℝ ∞ (gF lam) := contDiff_PS_infty (ent_cC lam)
lemma gF1_contDiff (lam : ℝ) : ContDiff ℝ ∞ (gF1 lam) := contDiff_PS_infty (ent_cC lam).shift
lemma gF2_contDiff (lam : ℝ) : ContDiff ℝ ∞ (gF2 lam) := contDiff_PS_infty (ent_cC lam).shift.shift

lemma shiftC_nonneg {c : ℕ → ℝ} (h : ∀ k, 0 ≤ c k) (k : ℕ) : 0 ≤ shiftC c k := by
  unfold shiftC; have := h (k + 1); positivity

lemma gF2_nonneg (lam : ℝ) {y : ℝ} (hy : 0 ≤ y) : 0 ≤ gF2 lam y :=
  tsum_nonneg fun k => mul_nonneg (shiftC_nonneg (shiftC_nonneg (cC_nonneg lam)) k) (pow_nonneg hy k)

lemma gF_sq (lam r : ℝ) : gF lam (r ^ 2) = Real.cosh (lam * r) := by
  rw [← (Real.hasSum_cosh (lam * r)).tsum_eq]
  refine tsum_congr fun k => ?_
  have : (lam * r) ^ (2 * k) = lam ^ (2 * k) * (r ^ 2) ^ k := by rw [mul_pow, pow_mul r 2 k]
  unfold cC
  rw [this]
  ring

/-- The ODE `4 y g'' + 2 g' = λ² g`. -/
lemma gF_ode (lam y : ℝ) : 4 * y * gF2 lam y + 2 * gF1 lam y = lam ^ 2 * gF lam y := by
  set a := cC lam with ha
  set b := shiftC a with hb
  set d := shiftC b with hd
  have ea : Ent a := ent_cC lam
  have eb : Ent b := ea.shift
  have ed : Ent d := eb.shift
  have sa : Summable fun k => a (k + 1) * y ^ (k + 1) := (summable_nat_add_iff 1).2 (ea.summable y)
  have sb : Summable fun k => b (k + 1) * y ^ (k + 1) := (summable_nat_add_iff 1).2 (eb.summable y)
  have sd : Summable fun k => d k * y ^ (k + 1) := by
    refine ((ed.summable y).mul_left y).congr fun k => ?_
    ring
  have h1 : y * gF2 lam y = ∑' k, d k * y ^ (k + 1) := by
    unfold gF2 PS
    rw [← tsum_mul_left]
    exact tsum_congr fun k => by ring
  have h2 : gF1 lam y = b 0 + ∑' k, b (k + 1) * y ^ (k + 1) := by
    unfold gF1 PS
    rw [(eb.summable y).tsum_eq_zero_add]; simp
  have h3 : gF lam y = a 0 + ∑' k, a (k + 1) * y ^ (k + 1) := by
    unfold gF PS
    rw [(ea.summable y).tsum_eq_zero_add]; simp
  have h0 : 2 * b 0 = lam ^ 2 * a 0 := by
    have := cC_rec lam 0
    simp only [hb, shiftC, ha] at this ⊢
    simpa using this
  have hk : ∀ k : ℕ, 4 * (d k * y ^ (k + 1)) + 2 * (b (k + 1) * y ^ (k + 1)) =
      lam ^ 2 * (a (k + 1) * y ^ (k + 1)) := by
    intro k
    have := cC_rec lam (k + 1)
    simp only [hd, hb, shiftC, ha] at this ⊢
    push_cast at this ⊢
    have e2 : (2 * ((k : ℝ) + 1) + 2) * (2 * ((k : ℝ) + 1) + 1) = (4 * ((k : ℝ) + 1) + 2) * ((k : ℝ) + 1 + 1) := by ring
    rw [e2] at this
    linear_combination y ^ (k + 1) * this
  have hsum : 4 * ∑' k, d k * y ^ (k + 1) + 2 * ∑' k, b (k + 1) * y ^ (k + 1) =
      lam ^ 2 * ∑' k, a (k + 1) * y ^ (k + 1) := by
    rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left, ← Summable.tsum_add (sd.mul_left 4) (sb.mul_left 2)]
    exact tsum_congr hk
  rw [mul_assoc, h1, h2, h3]
  linarith

lemma gF_nonneg (lam : ℝ) (y : ℝ) (hy : 0 ≤ y) : 0 ≤ gF lam y :=
  tsum_nonneg fun k => mul_nonneg (cC_nonneg lam k) (pow_nonneg hy k)

/-! ### The function `x ↦ cosh (λ ‖x‖)` on Euclidean space -/

section Euclid

variable {ι : Type*} [Fintype ι]

/-- `f x = cosh (λ ‖x‖)` on `EuclideanSpace ℝ ι`. -/
def coshFun (lam : ℝ) (x : EuclideanSpace ℝ ι) : ℝ := Real.cosh (lam * ‖x‖)

lemma coshFun_eq (lam : ℝ) : (coshFun lam : EuclideanSpace ℝ ι → ℝ) = fun x => gF lam (‖x‖ ^ 2) := by
  funext x; simp [coshFun, gF_sq]

/-- (1) `f` is `C^∞`. -/
theorem coshFun_contDiff (lam : ℝ) : ContDiff ℝ ∞ (coshFun lam : EuclideanSpace ℝ ι → ℝ) := by
  rw [coshFun_eq]
  exact (gF_contDiff lam).comp (contDiff_norm_sq ℝ)

lemma hasFDerivAt_sq (x : EuclideanSpace ℝ ι) :
    HasFDerivAt (fun z : EuclideanSpace ℝ ι => ‖z‖ ^ 2) (2 • innerSL ℝ x) x :=
  (hasStrictFDerivAt_norm_sq x).hasFDerivAt

lemma hasFDerivAt_coshFun (lam : ℝ) (x : EuclideanSpace ℝ ι) :
    HasFDerivAt (coshFun lam) ((2 * gF1 lam (‖x‖ ^ 2)) • innerSL ℝ x) x := by
  rw [coshFun_eq]
  have := (gF_hasDerivAt lam (‖x‖ ^ 2)).comp_hasFDerivAt x (hasFDerivAt_sq x)
  refine this.congr_fderiv ?_
  ext h
  simp
  ring

/-- (2) Gradient: `f'(x) h = 2 g'(‖x‖²) ⟪x,h⟫`. -/
theorem fderiv_coshFun (lam : ℝ) (x h : EuclideanSpace ℝ ι) :
    fderiv ℝ (coshFun lam) x h = 2 * gF1 lam (‖x‖ ^ 2) * inner ℝ x h := by
  rw [(hasFDerivAt_coshFun lam x).fderiv]
  simp

lemma fderiv_coshFun_eq (lam : ℝ) :
    fderiv ℝ (coshFun lam : EuclideanSpace ℝ ι → ℝ) = fun x => (2 * gF1 lam (‖x‖ ^ 2)) • innerSL ℝ x :=
  funext fun x => (hasFDerivAt_coshFun lam x).fderiv

/-- (2) Hessian: `f''(x)(h,h) = 2 g'(‖x‖²)‖h‖² + 4 g''(‖x‖²) ⟪x,h⟫²`. -/
theorem hessian_coshFun (lam : ℝ) (x h : EuclideanSpace ℝ ι) :
    fderiv ℝ (fderiv ℝ (coshFun lam)) x h h =
      2 * gF1 lam (‖x‖ ^ 2) * ‖h‖ ^ 2 + 4 * gF2 lam (‖x‖ ^ 2) * (inner ℝ x h) ^ 2 := by
  rw [fderiv_coshFun_eq]
  have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ ι => 2 * gF1 lam (‖z‖ ^ 2))
      ((2 * gF2 lam (‖x‖ ^ 2)) • (2 • innerSL ℝ x)) x := by
    have := ((gF1_hasDerivAt lam (‖x‖ ^ 2)).comp_hasFDerivAt x (hasFDerivAt_sq x)).const_mul 2
    refine this.congr_fderiv ?_
    ext h; simp; ring
  have h2 := h1.fun_smul (innerSL ℝ).hasFDerivAt (x := x)
  rw [h2.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul,
    nsmul_eq_mul]
  have e1 : innerSL ℝ h h = ‖h‖ ^ 2 := by rw [innerSL_apply_apply, real_inner_self_eq_norm_sq]
  have e2 : innerSL ℝ x h = inner ℝ x h := innerSL_apply_apply ℝ x h
  rw [e1, e2]
  push_cast
  ring

/-- (3) Key inequality: `f''(x)(h,h) ≤ λ² f(x) ‖h‖²`. -/
theorem hessian_coshFun_le (lam : ℝ) (x h : EuclideanSpace ℝ ι) :
    fderiv ℝ (fderiv ℝ (coshFun lam)) x h h ≤ lam ^ 2 * coshFun lam x * ‖h‖ ^ 2 := by
  rw [hessian_coshFun]
  have hCS : (inner ℝ x h) ^ 2 ≤ ‖x‖ ^ 2 * ‖h‖ ^ 2 := by
    have := abs_real_inner_le_norm x h
    calc (inner ℝ x h) ^ 2 = |inner ℝ x h| ^ 2 := (sq_abs _).symm
      _ ≤ (‖x‖ * ‖h‖) ^ 2 := by gcongr
      _ = _ := by ring
  have h2 := gF2_nonneg lam (sq_nonneg ‖x‖)
  have ode := gF_ode lam (‖x‖ ^ 2)
  have hf : coshFun lam x = gF lam (‖x‖ ^ 2) := by rw [coshFun_eq]
  rw [hf]
  have : 4 * gF2 lam (‖x‖ ^ 2) * (inner ℝ x h) ^ 2 ≤ 4 * gF2 lam (‖x‖ ^ 2) * (‖x‖ ^ 2 * ‖h‖ ^ 2) := by
    gcongr
  nlinarith [this, ode, sq_nonneg ‖h‖]

/-- (3) Rank-one sum form: `∑_j f''(x)(v_j,v_j) ≤ λ² f(x) ∑_j ‖v_j‖²`, i.e. `Tr(∇²f · Q) ≤ λ² f Tr Q`
for `Q = ∑_j v_j v_jᵀ`. -/
theorem sum_hessian_coshFun_le {κ : Type*} (s : Finset κ) (v : κ → EuclideanSpace ℝ ι) (lam : ℝ)
    (x : EuclideanSpace ℝ ι) :
    ∑ j ∈ s, fderiv ℝ (fderiv ℝ (coshFun lam)) x (v j) (v j) ≤
      lam ^ 2 * coshFun lam x * ∑ j ∈ s, ‖v j‖ ^ 2 := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => hessian_coshFun_le lam x (v j)

/-- Coordinate form: for real numbers `m_l` (`l ∈ J`) and `v_l = m_l • e_l`-type vectors the same
holds with `‖v_j‖² = (m_j)²`; here for functions `w : κ → E`, `∑ ‖w j‖²` is `∑ ∑_i (w j i)²`. -/
theorem norm_sq_eq_sum' (w : EuclideanSpace ℝ ι) : ‖w‖ ^ 2 = ∑ i, (w i) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp

/-! ### (4) Continuity, compact bounds, uniform continuity -/

theorem coshFun_continuous (lam : ℝ) : Continuous (coshFun lam : EuclideanSpace ℝ ι → ℝ) :=
  (coshFun_contDiff lam).continuous

theorem fderiv_coshFun_continuous (lam : ℝ) :
    Continuous (fderiv ℝ (coshFun lam) : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] ℝ) :=
  (coshFun_contDiff lam).continuous_fderiv (by simp)

theorem fderiv2_coshFun_continuous (lam : ℝ) :
    Continuous (fderiv ℝ (fderiv ℝ (coshFun lam)) :
      EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] ℝ) :=
  ((coshFun_contDiff lam).fderiv_right (m := 1) (by simp)).continuous_fderiv (by simp)

/-- `f`, `f'`, `f''` are bounded on compact sets. -/
theorem coshFun_bounds_on_compact (lam : ℝ) {K : Set (EuclideanSpace ℝ ι)} (hK : IsCompact K) :
    ∃ C : ℝ, ∀ x ∈ K, |coshFun lam x| ≤ C ∧ ‖fderiv ℝ (coshFun lam) x‖ ≤ C ∧
      ‖fderiv ℝ (fderiv ℝ (coshFun lam)) x‖ ≤ C := by
  obtain ⟨C1, h1⟩ := hK.exists_bound_of_continuousOn (coshFun_continuous (ι := ι) lam).continuousOn
  obtain ⟨C2, h2⟩ := hK.exists_bound_of_continuousOn (fderiv_coshFun_continuous (ι := ι) lam).continuousOn
  obtain ⟨C3, h3⟩ := hK.exists_bound_of_continuousOn
    (f := fun x : EuclideanSpace ℝ ι => fderiv ℝ (fderiv ℝ (coshFun lam)) x)
    (fderiv2_coshFun_continuous lam).continuousOn
  exact ⟨max C1 (max C2 C3), fun x hx => ⟨(h1 x hx).trans (le_max_left _ _),
    (h2 x hx).trans ((le_max_left _ _).trans (le_max_right _ _)),
    (h3 x hx).trans ((le_max_right _ _).trans (le_max_right _ _))⟩⟩

theorem coshFun_uniformContinuousOn (lam : ℝ) {K : Set (EuclideanSpace ℝ ι)} (hK : IsCompact K) :
    UniformContinuousOn (coshFun lam) K ∧ UniformContinuousOn (fderiv ℝ (coshFun lam)) K ∧
      UniformContinuousOn (fderiv ℝ (fderiv ℝ (coshFun lam))) K :=
  ⟨hK.uniformContinuousOn_of_continuous (coshFun_continuous (ι := ι) lam).continuousOn,
   hK.uniformContinuousOn_of_continuous (fderiv_coshFun_continuous (ι := ι) lam).continuousOn,
   hK.uniformContinuousOn_of_continuous (fderiv2_coshFun_continuous (ι := ι) lam).continuousOn⟩

end Euclid

end Kuramoto.T2
