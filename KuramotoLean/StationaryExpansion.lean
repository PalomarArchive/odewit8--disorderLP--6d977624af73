module

public import KuramotoLean.StationaryDelta
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Asymptotics.Defs

/-!
# First-order expansion of the stationary profile in the drift parameter

Luçon–Poquet, arXiv:1505.00497, Lemma 7.1.
-/

@[expose] public section

open Real MeasureTheory intervalIntegral

namespace Kuramoto

/-- Second-order exponential bound `|e^t - 1 - t| ≤ t² e^{|t|}` for all real `t`. -/
lemma abs_exp_sub_one_sub_le (t : ℝ) : |exp t - 1 - t| ≤ t ^ 2 * exp |t| := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp (t : ℂ) 2
  simp [Finset.sum_range_succ] at h
  have e : Complex.exp (t : ℂ) - (1 + (t : ℂ)) = ((exp t - 1 - t : ℝ) : ℂ) := by
    push_cast; ring
  rw [e, Complex.norm_real, Real.norm_eq_abs] at h
  exact h

/-- First-order exponential bound `|e^t - 1| ≤ |t| e^{|t|}` for all real `t`. -/
lemma abs_exp_sub_one_le' (t : ℝ) : |exp t - 1| ≤ |t| * exp |t| := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp (t : ℂ) 1
  simp at h
  have e : Complex.exp (t : ℂ) - 1 = ((exp t - 1 : ℝ) : ℂ) := by
    push_cast; ring
  rw [e, Complex.norm_real, Real.norm_eq_abs] at h
  exact h

/-- Bound for the absolute value of an interval integral by a constant times the length. -/
lemma abs_int_le {α β C : ℝ} {f : ℝ → ℝ} (hαβ : α ≤ β)
    (h : ∀ u ∈ Set.Icc α β, |f u| ≤ C) : |∫ u in α..β, f u| ≤ C * (β - α) := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := α) (b := β) (f := f) (C := C)
    (fun u hu => by
      rw [Set.uIoc_of_le hαβ] at hu
      simpa using h u (Set.Ioc_subset_Icc_self hu))
  simpa [abs_of_nonneg (sub_nonneg.2 hαβ)] using this

/-- Generic first-order expansion of `∫ w e^{aℓ}` in `a`, with an `a²` remainder. -/
lemma int_exp_expand {α β : ℝ} (hαβ : α ≤ β) {w ℓ : ℝ → ℝ} (hw : Continuous w)
    (hℓ : Continuous ℓ) {G L : ℝ} (hG : ∀ u ∈ Set.Icc α β, |w u| ≤ G)
    (hL : ∀ u ∈ Set.Icc α β, |ℓ u| ≤ L) {a : ℝ} (ha : |a| ≤ 1) :
    |(∫ u in α..β, w u * exp (a * ℓ u)) - (∫ u in α..β, w u) - a * ∫ u in α..β, w u * ℓ u|
      ≤ (β - α) * (G * L ^ 2 * exp L) * a ^ 2 := by
  have hE : Continuous fun u => exp (a * ℓ u) :=
    Real.continuous_exp.comp (continuous_const.mul hℓ)
  have hA : IntervalIntegrable (fun u => w u * exp (a * ℓ u)) volume α β :=
    (hw.mul hE).intervalIntegrable _ _
  have hB : IntervalIntegrable w volume α β := hw.intervalIntegrable _ _
  have hC : IntervalIntegrable (fun u => a * (w u * ℓ u)) volume α β :=
    (continuous_const.mul (hw.mul hℓ)).intervalIntegrable _ _
  have e : (∫ u in α..β, w u * (exp (a * ℓ u) - 1 - a * ℓ u)) =
      (∫ u in α..β, w u * exp (a * ℓ u)) - (∫ u in α..β, w u) -
        a * ∫ u in α..β, w u * ℓ u := by
    have h1 : ∀ u, w u * (exp (a * ℓ u) - 1 - a * ℓ u) =
        w u * exp (a * ℓ u) - w u - a * (w u * ℓ u) := fun u => by ring
    simp_rw [h1]
    rw [integral_sub (hA.sub hB) hC, integral_sub hA hB, intervalIntegral.integral_const_mul]
  rw [← e]
  refine (abs_int_le (C := G * L ^ 2 * exp L * a ^ 2) hαβ fun u hu => ?_).trans
    (le_of_eq (by ring))
  · have hG0 : 0 ≤ G := (abs_nonneg _).trans (hG u hu)
    have hal : |a * ℓ u| ≤ L := by
      rw [abs_mul]
      calc |a| * |ℓ u| ≤ 1 * L := mul_le_mul ha (hL u hu) (abs_nonneg _) zero_le_one
        _ = L := one_mul L
    have hsq : ℓ u ^ 2 ≤ L ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg (ℓ u)) (hL u hu) 2
      rwa [sq_abs] at this
    have h1 := abs_exp_sub_one_sub_le (a * ℓ u)
    calc |w u * (exp (a * ℓ u) - 1 - a * ℓ u)|
        = |w u| * |exp (a * ℓ u) - 1 - a * ℓ u| := abs_mul _ _
      _ ≤ G * ((a * ℓ u) ^ 2 * exp |a * ℓ u|) :=
        mul_le_mul (hG u hu) h1 (abs_nonneg _) hG0
      _ ≤ G * (a ^ 2 * L ^ 2 * exp L) := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (mul_le_mul_of_nonneg_left hsq (sq_nonneg a)) (exp_le_exp.2 hal)
            (exp_pos _).le (by positivity)) hG0
      _ = G * L ^ 2 * exp L * a ^ 2 := by ring


/-! ### Kernel form of the profile -/

/-- The weight `exp (x (cos θ - cos u))`. -/
noncomputable def hk (x θ u : ℝ) : ℝ := exp (x * (cos θ - cos u))

/-- The weight is continuous in `u`. -/
lemma hk_continuous (x θ : ℝ) : Continuous (hk x θ) := by unfold hk; fun_prop

/-- `|cos θ - cos u| ≤ 2`. -/
lemma abs_cos_sub_le (θ u : ℝ) : |cos θ - cos u| ≤ 2 :=
  calc |cos θ - cos u| ≤ |cos θ| + |cos u| := abs_sub _ _
    _ ≤ 2 := by linarith [abs_cos_le_one θ, abs_cos_le_one u]

/-- Two-sided bound on the weight. -/
lemma hk_bounds {X x : ℝ} (hx : |x| ≤ X) (θ u : ℝ) :
    exp (-(2 * X)) ≤ hk x θ u ∧ hk x θ u ≤ exp (2 * X) := by
  have h1 : |x * (cos θ - cos u)| ≤ 2 * X := by
    rw [abs_mul]
    have := abs_cos_sub_le θ u
    nlinarith [abs_nonneg (cos θ - cos u), abs_nonneg x]
  rw [abs_le] at h1
  exact ⟨exp_le_exp.2 h1.1, exp_le_exp.2 h1.2⟩

/-- Lipschitz dependence of the weight on `x`. -/
lemma hk_lip {X x x' : ℝ} (hx : |x| ≤ X) (hx' : |x'| ≤ X) (θ u : ℝ) :
    |hk x θ u - hk x' θ u| ≤ 2 * exp (6 * X) * |x - x'| := by
  set s := cos θ - cos u with hs
  have hs2 := abs_cos_sub_le θ u
  have e : hk x θ u - hk x' θ u = hk x' θ u * (exp ((x - x') * s) - 1) := by
    unfold hk
    rw [show x * (cos θ - cos u) = x' * (cos θ - cos u) + (x - x') * s by rw [hs]; ring,
      exp_add]
    ring
  have hd : |(x - x') * s| ≤ 2 * |x - x'| := by
    rw [abs_mul]
    nlinarith [abs_nonneg s, abs_nonneg (x - x')]
  have hxx : |x - x'| ≤ 2 * X := by
    calc |x - x'| ≤ |x| + |x'| := abs_sub _ _
      _ ≤ 2 * X := by linarith
  have h1 := abs_exp_sub_one_le' ((x - x') * s)
  have h2 : |(x - x') * s| * exp |(x - x') * s| ≤ 2 * |x - x'| * exp (4 * X) :=
    mul_le_mul hd (exp_le_exp.2 (by linarith)) (exp_pos _).le (by positivity)
  have h3 := (hk_bounds hx' θ u).2
  rw [e, abs_mul, abs_of_pos (by unfold hk; exact exp_pos _ : 0 < hk x' θ u)]
  calc hk x' θ u * |exp ((x - x') * s) - 1| ≤ exp (2 * X) * (2 * |x - x'| * exp (4 * X)) :=
        mul_le_mul h3 (h1.trans h2) (abs_nonneg _) (exp_pos _).le
    _ = 2 * exp (6 * X) * |x - x'| := by
        have : exp (6 * X) = exp (2 * X) * exp (4 * X) := by rw [← exp_add]; ring_nf
        rw [this]; ring

/-- A piece `∫_α^β hk(u) e^{a(θ - u + c)} du` of the profile. -/
noncomputable def pc (a x θ c α β : ℝ) : ℝ := ∫ u in α..β, hk x θ u * exp (a * (θ - u + c))

/-- The integrand of a piece is continuous. -/
lemma pc_cont (a x θ c : ℝ) : Continuous fun u => hk x θ u * exp (a * (θ - u + c)) := by
  have := hk_continuous x θ
  fun_prop

/-- Bounds on `e^{aℓ}` for `|a| ≤ 1`, `|ℓ| ≤ 2π`. -/
lemma exp_al_bounds {a ℓ : ℝ} (ha : |a| ≤ 1) (hl : |ℓ| ≤ 2 * π) :
    exp (-(2 * π)) ≤ exp (a * ℓ) ∧ exp (a * ℓ) ≤ exp (2 * π) := by
  have : |a * ℓ| ≤ 2 * π := by
    rw [abs_mul]
    calc |a| * |ℓ| ≤ 1 * (2 * π) := mul_le_mul ha hl (abs_nonneg _) zero_le_one
      _ = 2 * π := one_mul _
  rw [abs_le] at this
  exact ⟨exp_le_exp.2 this.1, exp_le_exp.2 this.2⟩

/-- Two-sided bounds for a piece. -/
lemma pc_bounds {X x a θ c α β : ℝ} (hx : |x| ≤ X) (ha : |a| ≤ 1) (hαβ : α ≤ β)
    (hℓ : ∀ u ∈ Set.Icc α β, |θ - u + c| ≤ 2 * π) :
    (β - α) * (exp (-(2 * X)) * exp (-(2 * π))) ≤ pc a x θ c α β ∧
      pc a x θ c α β ≤ (β - α) * (exp (2 * X) * exp (2 * π)) := by
  have hI := (pc_cont a x θ c).intervalIntegrable (μ := volume) α β
  have hc : ∀ r : ℝ, IntervalIntegrable (fun _ : ℝ => r) volume α β :=
    fun r => continuous_const.intervalIntegrable _ _
  constructor
  · have := intervalIntegral.integral_mono_on hαβ (hc _) hI (fun u hu => by
      have h1 := (hk_bounds hx θ u).1
      have h2 := (exp_al_bounds ha (hℓ u hu)).1
      exact mul_le_mul h1 h2 (exp_pos _).le (exp_pos _).le)
    simp [pc] at this ⊢; linarith
  · have := intervalIntegral.integral_mono_on hαβ hI (hc _) (fun u hu => by
      have h1 := (hk_bounds hx θ u).2
      have h2 := (exp_al_bounds ha (hℓ u hu)).2
      exact mul_le_mul h1 h2 (exp_pos _).le (exp_pos _).le)
    simp [pc] at this ⊢; linarith

/-- First-order expansion of a piece. -/
lemma pc_expand {X x a θ c α β : ℝ} (hx : |x| ≤ X) (ha : |a| ≤ 1) (hαβ : α ≤ β)
    (hℓ : ∀ u ∈ Set.Icc α β, |θ - u + c| ≤ 2 * π) :
    |pc a x θ c α β - pc 0 x θ c α β - a * ∫ u in α..β, hk x θ u * (θ - u + c)| ≤
      (β - α) * (exp (2 * X) * (2 * π) ^ 2 * exp (2 * π)) * a ^ 2 := by
  have := int_exp_expand hαβ (hk_continuous x θ) (ℓ := fun u => θ - u + c) (by fun_prop)
    (G := exp (2 * X)) (L := 2 * π) (fun u _ => by
      rw [abs_of_pos (by unfold hk; exact exp_pos _)]; exact (hk_bounds hx θ u).2) hℓ ha
  simpa [pc] using this

/-- Bound for the first-order coefficient of a piece. -/
lemma pc_first_bound {X x θ c α β : ℝ} (hx : |x| ≤ X) (hαβ : α ≤ β)
    (hℓ : ∀ u ∈ Set.Icc α β, |θ - u + c| ≤ 2 * π) :
    |∫ u in α..β, hk x θ u * (θ - u + c)| ≤ exp (2 * X) * (2 * π) * (β - α) := by
  refine abs_int_le hαβ fun u hu => ?_
  rw [abs_mul, abs_of_pos (by unfold hk; exact exp_pos _)]
  exact mul_le_mul (hk_bounds hx θ u).2 (hℓ u hu) (abs_nonneg _) (exp_pos _).le

/-- Lipschitz dependence of a piece on `x`. -/
lemma pc_lip {X x x' a θ c α β : ℝ} (hx : |x| ≤ X) (hx' : |x'| ≤ X) (ha : |a| ≤ 1)
    (hαβ : α ≤ β) (hℓ : ∀ u ∈ Set.Icc α β, |θ - u + c| ≤ 2 * π) :
    |pc a x θ c α β - pc a x' θ c α β| ≤
      (β - α) * (2 * exp (6 * X) * exp (2 * π)) * |x - x'| := by
  unfold pc
  rw [← integral_sub ((pc_cont a x θ c).intervalIntegrable _ _)
    ((pc_cont a x' θ c).intervalIntegrable _ _)]
  refine (abs_int_le (C := 2 * exp (6 * X) * exp (2 * π) * |x - x'|) hαβ fun u hu => ?_).trans
    (le_of_eq (by ring))
  rw [← sub_mul, abs_mul, abs_of_pos (exp_pos _)]
  calc |hk x θ u - hk x' θ u| * exp (a * (θ - u + c))
      ≤ (2 * exp (6 * X) * |x - x'|) * exp (2 * π) :=
        mul_le_mul (hk_lip hx hx' θ u) (exp_al_bounds ha (hℓ u hu)).2 (exp_pos _).le (by positivity)
    _ = 2 * exp (6 * X) * exp (2 * π) * |x - x'| := by ring


/-- The profile in kernel form: `Sk a x θ = ∫₀^θ hk e^{a(θ-u)} + ∫_θ^{2π} hk e^{a(θ-u+2π)}`. -/
noncomputable def Sk (a x θ : ℝ) : ℝ := pc a x θ 0 0 θ + pc a x θ (2 * π) θ (2 * π)

/-- The weight factorises as `e^{x cos θ} e^{-x cos u}`. -/
lemma hk_eq (x θ u : ℝ) : hk x θ u = exp (x * cos θ) * exp (-x * cos u) := by
  unfold hk; rw [← exp_add]; congr 1; ring

/-- The tail integral `∫_θ^{2π} f = ∫₀^{2π} f - ∫₀^θ f`. -/
lemma int_tail {f : ℝ → ℝ} (hf : Continuous f) (θ : ℝ) :
    ∫ u in θ..(2 * π), f u = (∫ u in (0 : ℝ)..(2 * π), f u) - ∫ u in (0 : ℝ)..θ, f u :=
  (intervalIntegral.integral_interval_sub_left (hf.intervalIntegrable _ _)
    (hf.intervalIntegrable _ _)).symm

/-- `Sa` equals its kernel form. -/
lemma Sa_eq_Sk (a x θ : ℝ) : Sa a x θ = Sk a x θ := by
  have hf : Continuous fun u => exp (-x * cos u - a * u) := integrand_continuous a x
  have h1 : pc a x θ 0 0 θ = exp (x * cos θ + a * θ) * ∫ u in (0 : ℝ)..θ, exp (-x * cos u - a * u) := by
    unfold pc
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ => ?_
    simp only [hk]
    rw [← exp_add, ← exp_add]; congr 1; ring
  have h2 : pc a x θ (2 * π) θ (2 * π) = exp (x * cos θ + a * θ) * exp (2 * π * a) *
      ∫ u in θ..(2 * π), exp (-x * cos u - a * u) := by
    unfold pc
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ => ?_
    simp only [hk]
    calc exp (x * (cos θ - cos u)) * exp (a * (θ - u + 2 * π))
        = exp (x * (cos θ - cos u) + a * (θ - u + 2 * π)) := (exp_add _ _).symm
      _ = exp ((x * cos θ + a * θ) + 2 * π * a + (-x * cos u - a * u)) := by congr 1; ring
      _ = _ := by rw [exp_add, exp_add]
  rw [Sk, h1, h2, int_tail hf]
  unfold Sa Fa
  ring

/-- `Sa` is continuous in `θ`. -/
lemma Sa_cont (a x : ℝ) : Continuous (Sa a x) :=
  continuous_iff_continuousAt.2 fun θ => (Sa_hasDerivAt a x θ).continuousAt

/-- The exponent range of the first piece `[0, θ]`. -/
lemma piece1_hℓ {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 2 * π) :
    ∀ u ∈ Set.Icc (0 : ℝ) θ, |θ - u + 0| ≤ 2 * π := fun u hu => by
  rw [abs_le]; constructor <;> linarith [hu.1, hu.2, pi_pos]

/-- The exponent range of the second piece `[θ, 2π]`. -/
lemma piece2_hℓ {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 2 * π) :
    ∀ u ∈ Set.Icc θ (2 * π), |θ - u + 2 * π| ≤ 2 * π := fun u hu => by
  rw [abs_le]; constructor <;> linarith [hu.1, hu.2, pi_pos]

/-- Uniform two-sided bounds for the profile. -/
lemma Sk_bounds {X x a θ : ℝ} (hx : |x| ≤ X) (ha : |a| ≤ 1) (h0 : 0 ≤ θ) (h1 : θ ≤ 2 * π) :
    2 * π * (exp (-(2 * X)) * exp (-(2 * π))) ≤ Sk a x θ ∧
      Sk a x θ ≤ 2 * π * (exp (2 * X) * exp (2 * π)) := by
  have p1 := pc_bounds (θ := θ) (c := 0) hx ha h0 (piece1_hℓ h0 h1)
  have p2 := pc_bounds (θ := θ) (c := 2 * π) hx ha h1 (piece2_hℓ h0 h1)
  unfold Sk
  constructor <;> nlinarith [p1.1, p1.2, p2.1, p2.2]

/-- The first-order coefficient of the kernel form, `∂_a Sk` at `a = 0`. -/
noncomputable def S1k (x θ : ℝ) : ℝ :=
  (∫ u in (0 : ℝ)..θ, hk x θ u * (θ - u + 0)) +
    ∫ u in θ..(2 * π), hk x θ u * (θ - u + 2 * π)

/-- Uniform second-order remainder for the kernel form of the profile. -/
lemma Sk_expand {X x a θ : ℝ} (hx : |x| ≤ X) (ha : |a| ≤ 1) (h0 : 0 ≤ θ) (h1 : θ ≤ 2 * π) :
    |Sk a x θ - Sk 0 x θ - a * S1k x θ| ≤
      2 * π * (exp (2 * X) * (2 * π) ^ 2 * exp (2 * π)) * a ^ 2 := by
  have p1 := pc_expand (θ := θ) (c := 0) hx ha h0 (piece1_hℓ h0 h1)
  have p2 := pc_expand (θ := θ) (c := 2 * π) hx ha h1 (piece2_hℓ h0 h1)
  have e : Sk a x θ - Sk 0 x θ - a * S1k x θ =
      (pc a x θ 0 0 θ - pc 0 x θ 0 0 θ - a * ∫ u in (0 : ℝ)..θ, hk x θ u * (θ - u + 0)) +
      (pc a x θ (2 * π) θ (2 * π) - pc 0 x θ (2 * π) θ (2 * π) -
        a * ∫ u in θ..(2 * π), hk x θ u * (θ - u + 2 * π)) := by
    unfold Sk S1k; ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  nlinarith [p1, p2]

/-- Uniform bound on the first-order coefficient in kernel form. -/
lemma S1k_bound {X x θ : ℝ} (hx : |x| ≤ X) (h0 : 0 ≤ θ) (h1 : θ ≤ 2 * π) :
    |S1k x θ| ≤ exp (2 * X) * (2 * π) * (2 * π) := by
  have p1 := pc_first_bound (θ := θ) (c := 0) hx h0 (piece1_hℓ h0 h1)
  have p2 := pc_first_bound (θ := θ) (c := 2 * π) hx h1 (piece2_hℓ h0 h1)
  unfold S1k
  refine (abs_add_le _ _).trans ?_
  nlinarith [p1, p2]

/-- Lipschitz dependence of the profile on `x`, uniform in `|a| ≤ 1`. -/
lemma Sk_lip {X x x' a θ : ℝ} (hx : |x| ≤ X) (hx' : |x'| ≤ X) (ha : |a| ≤ 1) (h0 : 0 ≤ θ)
    (h1 : θ ≤ 2 * π) :
    |Sk a x θ - Sk a x' θ| ≤ 2 * π * (2 * exp (6 * X) * exp (2 * π)) * |x - x'| := by
  have p1 := pc_lip (θ := θ) (c := 0) hx hx' ha h0 (piece1_hℓ h0 h1)
  have p2 := pc_lip (θ := θ) (c := 2 * π) hx hx' ha h1 (piece2_hℓ h0 h1)
  have e : Sk a x θ - Sk a x' θ = (pc a x θ 0 0 θ - pc a x' θ 0 0 θ) +
      (pc a x θ (2 * π) θ (2 * π) - pc a x' θ (2 * π) θ (2 * π)) := by
    unfold Sk; ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  nlinarith [p1, p2]


/-! ### Explicit first-order coefficient -/

/-- `W(x) = ∫₀^{2π} e^{-x cos u} du`. -/
noncomputable def Wk (x : ℝ) : ℝ := ∫ u in (0 : ℝ)..(2 * π), exp (-x * cos u)

/-- `F₀(x, θ) = ∫₀^θ e^{-x cos u} du`. -/
noncomputable def F0 (x θ : ℝ) : ℝ := ∫ u in (0 : ℝ)..θ, exp (-x * cos u)

/-- `V(x) = ∫₀^{2π} u e^{-x cos u} du`. -/
noncomputable def Vk (x : ℝ) : ℝ := ∫ u in (0 : ℝ)..(2 * π), u * exp (-x * cos u)

/-- The derivative `∂_a S` at `a = 0`:
`e^{x cos θ} [θ W - 2π ∫₀^θ e^{-x cos u} du + 2π W - ∫₀^{2π} u e^{-x cos u} du]`. -/
noncomputable def S1 (x θ : ℝ) : ℝ :=
  exp (x * cos θ) * (θ * Wk x - 2 * π * F0 x θ + 2 * π * Wk x - Vk x)

/-- `F₀ = F_a` at `a = 0`. -/
lemma F0_eq_Fa (x : ℝ) : F0 x = Fa 0 x := by
  funext θ; simp [F0, Fa]

/-- `F₀` is continuous in `θ`. -/
lemma F0_continuous (x : ℝ) : Continuous (F0 x) := by
  rw [F0_eq_Fa]
  exact continuous_iff_continuousAt.2 fun θ => (Fa_hasDerivAt 0 x θ).continuousAt

/-- `S1` is continuous in `θ`. -/
lemma S1_continuous (x : ℝ) : Continuous (S1 x) := by
  have := F0_continuous x
  unfold S1
  fun_prop

/-- Closed form of the first-order integral of a piece in terms of `F₀`-type integrals. -/
lemma hk_int (x θ α β c : ℝ) :
    ∫ u in α..β, hk x θ u * (θ - u + c) =
      exp (x * cos θ) * ((θ + c) * (∫ u in α..β, exp (-x * cos u)) -
        ∫ u in α..β, u * exp (-x * cos u)) := by
  have h : ∀ u, hk x θ u * (θ - u + c) =
      exp (x * cos θ) * (exp (-x * cos u) * (θ + c) - u * exp (-x * cos u)) := by
    intro u; rw [hk_eq]; ring
  simp_rw [h]
  have c1 : Continuous fun u => exp (-x * cos u) := by fun_prop
  have c2 : Continuous fun u => u * exp (-x * cos u) := by fun_prop
  have i1 : IntervalIntegrable (fun u => exp (-x * cos u) * (θ + c)) volume α β :=
    (c1.mul continuous_const).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun u => u * exp (-x * cos u)) volume α β :=
    c2.intervalIntegrable _ _
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub i1 i2,
    intervalIntegral.integral_mul_const]
  ring

/-- The explicit coefficient `S1` agrees with the kernel-form first-order coefficient. -/
lemma S1_eq_S1k (x θ : ℝ) : S1 x θ = S1k x θ := by
  have c1 : Continuous fun u => exp (-x * cos u) := by fun_prop
  have c2 : Continuous fun u => u * exp (-x * cos u) := by fun_prop
  unfold S1k
  rw [hk_int, hk_int, int_tail c1, int_tail c2]
  unfold S1 Wk F0 Vk
  ring

/-! ### Normalisation and the quotient -/

/-- The normalising constant in terms of `a`. -/
noncomputable def Za (a x : ℝ) : ℝ := ∫ θ in (0 : ℝ)..(2 * π), Sa a x θ

/-- First-order coefficient of the normalising constant: `∫₀^{2π} ∂_a S`. -/
noncomputable def Z1 (x : ℝ) : ℝ := ∫ θ in (0 : ℝ)..(2 * π), S1 x θ

/-- The density `q` as a function of `a = 2δω₀`. -/
noncomputable def qa (a x θ : ℝ) : ℝ := Sa a x θ / Za a x

/-- The derivative of `q` in `a` at `a = 0`: `(∂_a S - q₀ ∫ ∂_a S) / Z₀`. -/
noncomputable def dq (x θ : ℝ) : ℝ := (S1 x θ - qa 0 x θ * Z1 x) / Za 0 x

/-- `q` is `qa` at `a = 2δω₀`. -/
theorem q_eq_qa (δ ω₀ x θ : ℝ) : q δ ω₀ x θ = qa (2 * δ * ω₀) x θ := by
  unfold q qa Z Za
  simp_rw [S_eq_Sa]

/-- Uniform positive lower bound for `Za`. -/
lemma Za_lower {X x a : ℝ} (hx : |x| ≤ X) (ha : |a| ≤ 1) :
    2 * π * (2 * π * (exp (-(2 * X)) * exp (-(2 * π)))) ≤ Za a x := by
  have := intervalIntegral.integral_mono_on (a := 0) (b := 2 * π) (by positivity)
    (continuous_const.intervalIntegrable (μ := volume) _ _)
    ((Sa_cont a x).intervalIntegrable _ _) (f := fun _ => 2 * π * (exp (-(2 * X)) * exp (-(2 * π))))
    (g := Sa a x) (fun θ hθ => by
      rw [Sa_eq_Sk]; exact (Sk_bounds hx ha hθ.1 hθ.2).1)
  unfold Za
  simp at this
  linarith

/-- Uniform upper bound for the profile. -/
lemma Sa_upper {X x a θ : ℝ} (hx : |x| ≤ X) (ha : |a| ≤ 1) (h0 : 0 ≤ θ) (h1 : θ ≤ 2 * π) :
    Sa a x θ ≤ 2 * π * (exp (2 * X) * exp (2 * π)) := by
  rw [Sa_eq_Sk]; exact (Sk_bounds hx ha h0 h1).2

/-- Uniform second-order remainder for the profile. -/
lemma Sa_expand {X x a θ : ℝ} (hx : |x| ≤ X) (ha : |a| ≤ 1) (h0 : 0 ≤ θ) (h1 : θ ≤ 2 * π) :
    |Sa a x θ - Sa 0 x θ - a * S1 x θ| ≤
      2 * π * (exp (2 * X) * (2 * π) ^ 2 * exp (2 * π)) * a ^ 2 := by
  rw [Sa_eq_Sk, Sa_eq_Sk, S1_eq_S1k]; exact Sk_expand hx ha h0 h1

/-- Second-order remainder for the normalising constant. -/
lemma Za_expand {X x a : ℝ} (hx : |x| ≤ X) (ha : |a| ≤ 1) :
    |Za a x - Za 0 x - a * Z1 x| ≤
      (2 * π * (exp (2 * X) * (2 * π) ^ 2 * exp (2 * π)) * a ^ 2) * (2 * π) := by
  have e : Za a x - Za 0 x - a * Z1 x =
      ∫ θ in (0 : ℝ)..(2 * π), (Sa a x θ - Sa 0 x θ - a * S1 x θ) := by
    unfold Za Z1
    have j1 : IntervalIntegrable (fun θ => Sa a x θ - Sa 0 x θ) volume 0 (2 * π) :=
      ((Sa_cont a x).sub (Sa_cont 0 x)).intervalIntegrable _ _
    have j2 : IntervalIntegrable (fun θ => a * S1 x θ) volume 0 (2 * π) :=
      ((S1_continuous x).const_mul a).intervalIntegrable _ _
    have j3 : IntervalIntegrable (fun θ => Sa a x θ) volume 0 (2 * π) :=
      (Sa_cont a x).intervalIntegrable _ _
    have j4 : IntervalIntegrable (fun θ => Sa 0 x θ) volume 0 (2 * π) :=
      (Sa_cont 0 x).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub j1 j2, intervalIntegral.integral_sub j3 j4,
      intervalIntegral.integral_const_mul]
  rw [e]
  have := abs_int_le (α := 0) (β := 2 * π)
    (C := 2 * π * (exp (2 * X) * (2 * π) ^ 2 * exp (2 * π)) * a ^ 2) (by positivity)
    (f := fun θ => Sa a x θ - Sa 0 x θ - a * S1 x θ) (fun θ hθ => Sa_expand hx ha hθ.1 hθ.2)
  simpa using this

/-- Bound on the first-order coefficient of the normalising constant. -/
lemma Z1_bound {X x : ℝ} (hx : |x| ≤ X) :
    |Z1 x| ≤ exp (2 * X) * (2 * π) * (2 * π) * (2 * π) := by
  have := abs_int_le (α := 0) (β := 2 * π) (C := exp (2 * X) * (2 * π) * (2 * π))
    (by positivity) (f := S1 x) (fun θ hθ => by
      rw [S1_eq_S1k]; exact S1k_bound hx hθ.1 hθ.2)
  simpa [Z1] using this

/-- Lipschitz dependence of the normalising constant on `x`. -/
lemma Za_lip {X x x' a : ℝ} (hx : |x| ≤ X) (hx' : |x'| ≤ X) (ha : |a| ≤ 1) :
    |Za a x - Za a x'| ≤ 2 * π * (2 * π * (2 * exp (6 * X) * exp (2 * π))) * |x - x'| := by
  unfold Za
  have j3 : IntervalIntegrable (fun θ => Sa a x θ) volume 0 (2 * π) :=
    (Sa_cont a x).intervalIntegrable _ _
  have j4 : IntervalIntegrable (fun θ => Sa a x' θ) volume 0 (2 * π) :=
    (Sa_cont a x').intervalIntegrable _ _
  rw [← intervalIntegral.integral_sub j3 j4]
  have := abs_int_le (α := 0) (β := 2 * π)
    (C := 2 * π * (2 * exp (6 * X) * exp (2 * π)) * |x - x'|) (by positivity)
    (f := fun θ => Sa a x θ - Sa a x' θ) (fun θ hθ => by
      simp only [Sa_eq_Sk]; exact Sk_lip hx hx' ha hθ.1 hθ.2)
  refine this.trans (le_of_eq ?_)
  simp; ring


/-! ### Abstract algebra for the quotient -/

/-- Algebraic remainder bound for a quotient `N / Z` whose numerator and denominator are
expanded to first order. -/
lemma q_expand_alg {N Z N0 Z0 S1' Z1' R RZ a q0 zm M0 M1 M2 C C' : ℝ} (hzm : 0 < zm)
    (ha : |a| ≤ 1) (hN : N = N0 + a * S1' + R) (hZ : Z = Z0 + a * Z1' + RZ)
    (hq0 : N0 = q0 * Z0) (hZl : zm ≤ Z) (hZ0 : zm ≤ Z0) (hq0b : |q0| ≤ M0)
    (hS : |S1'| ≤ M1) (hZ1 : |Z1'| ≤ M2) (hC : 0 ≤ C) (hC' : 0 ≤ C')
    (hR : |R| ≤ C * a ^ 2) (hRZ : |RZ| ≤ C' * a ^ 2) :
    |N / Z - q0 - a * ((S1' - q0 * Z1') / Z0)| ≤
      ((M1 + M0 * M2) * (M2 + C') / zm ^ 2 + (C + M0 * C') / zm) * a ^ 2 := by
  have hZpos : 0 < Z := lt_of_lt_of_le hzm hZl
  have hZ0pos : 0 < Z0 := lt_of_lt_of_le hzm hZ0
  have hM0 : 0 ≤ M0 := (abs_nonneg _).trans hq0b
  have hM1 : 0 ≤ M1 := (abs_nonneg _).trans hS
  have hM2 : 0 ≤ M2 := (abs_nonneg _).trans hZ1
  have key : N / Z - q0 - a * ((S1' - q0 * Z1') / Z0) =
      a * (S1' - q0 * Z1') * (-(a * Z1' + RZ)) / (Z * Z0) + (R - q0 * RZ) / Z := by
    have hZne : Z ≠ 0 := hZpos.ne'
    have hZ0ne : Z0 ≠ 0 := hZ0pos.ne'
    subst hN hq0
    field_simp
    rw [hZ]
    ring
  rw [key]
  refine (abs_add_le _ _).trans ?_
  have ha2 : a ^ 2 ≤ |a| := by
    have : a ^ 2 = |a| * |a| := by rw [← sq_abs]; ring
    rw [this]; nlinarith [abs_nonneg a]
  have hA : |S1' - q0 * Z1'| ≤ M1 + M0 * M2 := by
    calc |S1' - q0 * Z1'| ≤ |S1'| + |q0 * Z1'| := abs_sub _ _
      _ ≤ M1 + M0 * M2 := by
        rw [abs_mul]; exact add_le_add hS (mul_le_mul hq0b hZ1 (abs_nonneg _) hM0)
  have hB : |a * Z1' + RZ| ≤ |a| * (M2 + C') := by
    calc |a * Z1' + RZ| ≤ |a * Z1'| + |RZ| := abs_add_le _ _
      _ ≤ |a| * M2 + C' * a ^ 2 := by
        rw [abs_mul]; exact add_le_add (mul_le_mul_of_nonneg_left hZ1 (abs_nonneg _)) hRZ
      _ ≤ |a| * M2 + C' * |a| := by nlinarith
      _ = |a| * (M2 + C') := by ring
  have t1 : |a * (S1' - q0 * Z1') * (-(a * Z1' + RZ)) / (Z * Z0)| ≤
      (a ^ 2 * ((M1 + M0 * M2) * (M2 + C'))) / zm ^ 2 := by
    rw [abs_div, abs_of_pos (mul_pos hZpos hZ0pos)]
    refine div_le_div₀ (by positivity) ?_ (by positivity) ?_
    · rw [abs_mul, abs_mul, abs_neg]
      calc |a| * |S1' - q0 * Z1'| * |a * Z1' + RZ|
          ≤ |a| * (M1 + M0 * M2) * (|a| * (M2 + C')) := by
            gcongr
        _ = a ^ 2 * ((M1 + M0 * M2) * (M2 + C')) := by
            rw [← sq_abs a]; ring
    · rw [sq]; exact mul_le_mul hZl hZ0 hzm.le hZpos.le
  have t2 : |(R - q0 * RZ) / Z| ≤ (C * a ^ 2 + M0 * (C' * a ^ 2)) / zm := by
    rw [abs_div, abs_of_pos hZpos]
    refine div_le_div₀ (by positivity) ?_ hzm hZl
    calc |R - q0 * RZ| ≤ |R| + |q0 * RZ| := abs_sub _ _
      _ ≤ C * a ^ 2 + M0 * (C' * a ^ 2) := by
        rw [abs_mul]; exact add_le_add hR (mul_le_mul hq0b hRZ (abs_nonneg _) hM0)
  refine (add_le_add t1 t2).trans (le_of_eq ?_)
  ring

/-- Algebraic Lipschitz bound for a quotient. -/
lemma q_lip_alg {N N' Z Z' zm Mx LN LZ d : ℝ} (hzm : 0 < zm) (hZ : zm ≤ Z) (hZ' : zm ≤ Z')
    (hN' : |N'| ≤ Mx) (hN : |N - N'| ≤ LN * d) (hZd : |Z - Z'| ≤ LZ * d) (hd : 0 ≤ d)
    (hLN : 0 ≤ LN) (hLZ : 0 ≤ LZ) :
    |N / Z - N' / Z'| ≤ (LN / zm + Mx * LZ / zm ^ 2) * d := by
  have hZpos : 0 < Z := lt_of_lt_of_le hzm hZ
  have hZ'pos : 0 < Z' := lt_of_lt_of_le hzm hZ'
  have hMx : 0 ≤ Mx := (abs_nonneg _).trans hN'
  have key : N / Z - N' / Z' = (N - N') / Z + N' * (Z' - Z) / (Z * Z') := by
    field_simp; ring
  rw [key]
  refine (abs_add_le _ _).trans ?_
  have t1 : |(N - N') / Z| ≤ LN * d / zm := by
    rw [abs_div, abs_of_pos hZpos]
    exact div_le_div₀ (by positivity) hN hzm hZ
  have t2 : |N' * (Z' - Z) / (Z * Z')| ≤ Mx * (LZ * d) / zm ^ 2 := by
    rw [abs_div, abs_of_pos (mul_pos hZpos hZ'pos)]
    refine div_le_div₀ (by positivity) ?_ (by positivity) ?_
    · rw [abs_mul, abs_sub_comm]
      exact mul_le_mul hN' hZd (abs_nonneg _) hMx
    · rw [sq]; exact mul_le_mul hZ hZ' hzm.le hZpos.le
  refine (add_le_add t1 t2).trans (le_of_eq ?_)
  ring

/-! ### Main statements -/

/-- Lower bound for the normalising constant, uniform in `|a| ≤ 1`, `|x| ≤ X`. -/
noncomputable def zmin (X : ℝ) : ℝ := 2 * π * (2 * π * (exp (-(2 * X)) * exp (-(2 * π))))

/-- `zmin X` is positive. -/
lemma zmin_pos (X : ℝ) : 0 < zmin X := by unfold zmin; positivity

/-- **Second-order expansion of `q` in `a`**, uniform in `θ ∈ [0, 2π]` and `|x| ≤ X`,
`|a| ≤ 1` [LP, Lemma 7.1]. -/
theorem qa_expansion (X : ℝ) : ∃ C : ℝ, ∀ a x θ : ℝ, |a| ≤ 1 → |x| ≤ X → 0 ≤ θ → θ ≤ 2 * π →
    |qa a x θ - qa 0 x θ - a * dq x θ| ≤ C * a ^ 2 := by
  set M := 2 * π * (exp (2 * X) * exp (2 * π)) with hM
  set M0 := M / zmin X with hM0
  set M1 := exp (2 * X) * (2 * π) * (2 * π) with hM1
  set M2 := M1 * (2 * π) with hM2
  set CS := 2 * π * (exp (2 * X) * (2 * π) ^ 2 * exp (2 * π)) with hCS
  have hzm := zmin_pos X
  have hMpos : 0 < M := by rw [hM]; positivity
  have hCS0 : 0 ≤ CS := by rw [hCS]; positivity
  refine ⟨(M1 + M0 * M2) * (M2 + CS * (2 * π)) / zmin X ^ 2 +
    (CS + M0 * (CS * (2 * π))) / zmin X, fun a x θ ha hx h0 h1 => ?_⟩
  have hZa := Za_lower hx ha
  have hZ0 := Za_lower hx (a := 0) (by simp)
  have hq0nn : 0 ≤ qa 0 x θ := by
    unfold qa
    exact div_nonneg (Sa_pos 0 x h0 h1).le (lt_of_lt_of_le hzm hZ0).le
  have hq0b : |qa 0 x θ| ≤ M0 := by
    rw [abs_of_nonneg hq0nn]
    unfold qa
    rw [hM0]
    exact div_le_div₀ hMpos.le (Sa_upper hx (by simp) h0 h1) hzm hZ0
  have := q_expand_alg (N := Sa a x θ) (Z := Za a x) (N0 := Sa 0 x θ) (Z0 := Za 0 x)
    (S1' := S1 x θ) (Z1' := Z1 x) (R := Sa a x θ - Sa 0 x θ - a * S1 x θ)
    (RZ := Za a x - Za 0 x - a * Z1 x) (a := a) (q0 := qa 0 x θ) (zm := zmin X) (M0 := M0)
    (M1 := M1) (M2 := M2) (C := CS) (C' := CS * (2 * π)) hzm ha (by ring) (by ring)
    (by unfold qa; field_simp [(lt_of_lt_of_le hzm hZ0).ne']) hZa hZ0 hq0b
    (by rw [S1_eq_S1k]; exact S1k_bound hx h0 h1) (by simpa [hM2, hM1] using Z1_bound hx) hCS0
    (by positivity) (Sa_expand hx ha h0 h1) (by have h := Za_expand hx ha; rw [hCS]; linarith)
  simpa [qa, dq] using this


/-- **Differentiability in `a` at `a = 0`**: `∂_a q = dq`, for `θ ∈ [0, 2π]`. -/
theorem qa_hasDerivAt (x θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 2 * π) :
    HasDerivAt (fun a => qa a x θ) (dq x θ) 0 := by
  obtain ⟨C, hC⟩ := qa_expansion |x|
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  have hr : 0 < min 1 (c / (|C| + 1)) := lt_min one_pos (by positivity)
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr] with h hh
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
  have h1' : |h| ≤ 1 := (hh.trans_le (min_le_left _ _)).le
  have h2 : |h| ≤ c / (|C| + 1) := (hh.trans_le (min_le_right _ _)).le
  have := hC h x θ h1' (le_refl _) h0 h1
  simp only [zero_add, smul_eq_mul, Real.norm_eq_abs] at this ⊢
  have h3 : |h| * (|C| + 1) ≤ c := by rwa [le_div_iff₀ (by positivity)] at h2
  calc |qa h x θ - qa 0 x θ - h * dq x θ| ≤ C * h ^ 2 := this
    _ ≤ |C| * (|h| * |h|) := by
        rw [← sq_abs h]; nlinarith [le_abs_self C, sq_nonneg |h|]
    _ ≤ c * |h| := by nlinarith [abs_nonneg h, abs_nonneg C]

/-- **Lipschitz dependence on `x`**, uniform in `|a| ≤ 1`, `θ ∈ [0, 2π]` and `|x|, |x'| ≤ X`. -/
theorem qa_lipschitz (X : ℝ) : ∃ C : ℝ, ∀ a x x' θ : ℝ, |a| ≤ 1 → |x| ≤ X → |x'| ≤ X →
    0 ≤ θ → θ ≤ 2 * π → |qa a x θ - qa a x' θ| ≤ C * |x - x'| := by
  refine ⟨(2 * π * (2 * exp (6 * X) * exp (2 * π))) / zmin X +
    (2 * π * (exp (2 * X) * exp (2 * π))) *
      (2 * π * (2 * π * (2 * exp (6 * X) * exp (2 * π)))) / zmin X ^ 2,
    fun a x x' θ ha hx hx' h0 h1 => ?_⟩
  have hzm := zmin_pos X
  unfold qa
  refine q_lip_alg hzm (Za_lower hx ha) (Za_lower hx' ha) ?_ ?_ (Za_lip hx hx' ha)
    (abs_nonneg _) (by positivity) (by positivity)
  · rw [abs_of_pos (Sa_pos a x' h0 h1)]; exact Sa_upper hx' ha h0 h1
  · rw [Sa_eq_Sk, Sa_eq_Sk]; exact Sk_lip hx hx' ha h0 h1

/-- **[LP, Lemma 7.1]**, in the original parameters: with `a = 2δω₀`,
`|q δ ω₀ x θ - q 0 ω₀ x θ - 2δω₀ · dq x θ| ≤ C (δω₀)²` for `|2δω₀| ≤ 1`, `|x| ≤ X`,
`θ ∈ [0, 2π]`. -/
theorem q_expansion (X : ℝ) : ∃ C : ℝ, ∀ δ ω₀ x θ : ℝ, |2 * δ * ω₀| ≤ 1 → |x| ≤ X →
    0 ≤ θ → θ ≤ 2 * π →
    |q δ ω₀ x θ - q 0 ω₀ x θ - 2 * δ * ω₀ * dq x θ| ≤ C * (δ * ω₀) ^ 2 := by
  obtain ⟨C, hC⟩ := qa_expansion X
  refine ⟨4 * C, fun δ ω₀ x θ ha hx h0 h1 => ?_⟩
  have h := hC (2 * δ * ω₀) x θ ha hx h0 h1
  have e : q 0 ω₀ x θ = qa 0 x θ := by rw [q_eq_qa]; simp
  rw [q_eq_qa, e]
  refine h.trans (le_of_eq ?_)
  ring

/-- **Lipschitz dependence on `x`** for `q δ ω₀`, uniform in `|2δω₀| ≤ 1`. -/
theorem q_lipschitz (X : ℝ) : ∃ C : ℝ, ∀ δ ω₀ x x' θ : ℝ, |2 * δ * ω₀| ≤ 1 → |x| ≤ X →
    |x'| ≤ X → 0 ≤ θ → θ ≤ 2 * π → |q δ ω₀ x θ - q δ ω₀ x' θ| ≤ C * |x - x'| := by
  obtain ⟨C, hC⟩ := qa_lipschitz X
  refine ⟨C, fun δ ω₀ x x' θ ha hx hx' h0 h1 => ?_⟩
  rw [q_eq_qa, q_eq_qa]
  exact hC _ x x' θ ha hx hx' h0 h1

/-! ### The paper's form `dq = q₀ κ` -/

/-- `W(x) > 0`. -/
lemma Wk_pos (x : ℝ) : 0 < Wk x := by simpa [Wk, Fa] using Fa_pos 0 x

/-- `S` at `a = 0`: `Sa 0 x θ = e^{x cos θ} W(x)`. -/
lemma Sa_zero (x θ : ℝ) : Sa 0 x θ = exp (x * cos θ) * Wk x := by
  have := S_zero 0 θ x
  rw [S_eq_Sa] at this
  simpa [Wk] using this

/-- The un-centred profile `k(x, θ) = θ - (2π / W) ∫₀^θ e^{-x cos u} du`. -/
noncomputable def kfun (x θ : ℝ) : ℝ := θ - 2 * π * F0 x θ / Wk x

/-- `k` is continuous in `θ`. -/
lemma kfun_continuous (x : ℝ) : Continuous (kfun x) := by
  have := F0_continuous x
  unfold kfun
  fun_prop

/-- The mean of `k` under the von Mises density `q₀`. -/
noncomputable def kbar (x : ℝ) : ℝ := ∫ θ in (0 : ℝ)..(2 * π), qa 0 x θ * kfun x θ

/-- The centred profile `κ = k - ⟨k⟩_{q₀}`, with `⟨κ⟩_{q₀} = 0`. -/
noncomputable def kappa (x θ : ℝ) : ℝ := kfun x θ - kbar x

/-- `Za 0 x > 0`. -/
lemma Za_zero_pos (x : ℝ) : 0 < Za 0 x :=
  lt_of_lt_of_le (zmin_pos |x|) (Za_lower (le_refl _) (by simp))

/-- **Paper form**: `dq x θ = q₀(x, θ) · κ(x, θ)` with
`κ(x, θ) = θ - (2π / W(x)) ∫₀^θ e^{-x cos u} du - ∫₀^{2π} q₀ (θ' - (2π / W(x)) ∫₀^{θ'} e^{-x cos u} du) dθ'`,
that is, `q_δ = q₀ + δω₀ κ q₀ + O(δ²)` up to the factor `2` coming from `a = 2δω₀`. -/
theorem dq_eq (x θ : ℝ) : dq x θ = qa 0 x θ * kappa x θ := by
  have hW := (Wk_pos x).ne'
  have hZ0 := (Za_zero_pos x).ne'
  set c0 : ℝ := 2 * π - Vk x / Wk x with hc0
  have hS1 : ∀ θ, S1 x θ = Sa 0 x θ * (kfun x θ + c0) := by
    intro θ
    rw [Sa_zero]; unfold S1 kfun; rw [hc0]; field_simp; ring
  have hk := kfun_continuous x
  have i1 : IntervalIntegrable (fun θ => Sa 0 x θ * kfun x θ) volume 0 (2 * π) :=
    ((Sa_cont 0 x).mul hk).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun θ => c0 * Sa 0 x θ) volume 0 (2 * π) :=
    ((Sa_cont 0 x).const_mul c0).intervalIntegrable _ _
  have hI1 : Z1 x = (∫ θ in (0 : ℝ)..(2 * π), Sa 0 x θ * kfun x θ) + c0 * Za 0 x := by
    unfold Z1 Za
    have : ∀ θ, S1 x θ = Sa 0 x θ * kfun x θ + c0 * Sa 0 x θ := fun θ => by rw [hS1]; ring
    simp_rw [this]
    rw [intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const_mul]
  have hkb : kbar x = (∫ θ in (0 : ℝ)..(2 * π), Sa 0 x θ * kfun x θ) / Za 0 x := by
    unfold kbar qa
    simp_rw [div_mul_eq_mul_div]
    rw [intervalIntegral.integral_div]
  unfold dq kappa
  rw [hS1 θ, hI1, hkb]
  unfold qa
  field_simp
  ring

end Kuramoto
