module

public import KuramotoLean.LinearInputs
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
# The heat semigroup `e^{tΔ/2}` on `Hd P` (T1-2)

The heat semigroup is the Fourier multiplier with mode `m = n + 1` (index `n`, see `freq`)
multiplied by `exp(-m² t / 2)`. It is built from the bounded diagonal multiplier `mult` on `L2`
and lifted to `Hd P` componentwise by `mapH`. The time is clamped at `0` (`max t 0`), so every
statement holds for all real `t` and the semigroup law is stated for `t, s ≥ 0`.

Proved: (1) `‖heat t‖ ≤ 1`; (2) `heat (t + s) = heat t ∘ heat s` and `heat 0 = id`;
(3) `t ↦ heat t u` is continuous (hence continuous on `[0, ∞)`); (4) smoothing
`sobNorm P s (s+β) (heat t u) ≤ C_β t^{-β/2} sobNorm P s s u` for `t > 0`, `β ≥ 0`.

`Heat.sobNorm P s r u` is the weighted ℓ²-Sobolev norm of order `r` of an element read at level `s`:
the Fourier mode `m = freq n` carries weight `m^{2(r-s)}`. It equals the `Hd` norm when `r = s`.
It is defined locally here and can be reconciled with other Sobolev norms later.
-/

@[expose] public section

noncomputable section

namespace Kuramoto

open Filter Topology

namespace Heat

variable (P : Params)

/-- Heat multiplier of mode `n` at time `t` (clamped at `0`): `exp(-m² t/2)`, `m = freq n`. -/
def heatMult (t : ℝ) (n : ℕ) : ℂ := ((Real.exp (-(freq n ^ 2) * max t 0 / 2) : ℝ) : ℂ)

lemma norm_heatMult_le (t : ℝ) (n : ℕ) : ‖heatMult t n‖ ≤ 1 := by
  rw [heatMult, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
  refine Real.exp_le_one_iff.2 ?_
  have h : 0 ≤ freq n ^ 2 * max t 0 := mul_nonneg (sq_nonneg _) (le_max_right _ _)
  linarith

lemma heatMult_zero (n : ℕ) : heatMult 0 n = 1 := by
  simp [heatMult]

lemma heatMult_add {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (n : ℕ) :
    heatMult (t + s) n = heatMult t n * heatMult s n := by
  have e : -(freq n ^ 2) * max (t + s) 0 / 2 =
      (-(freq n ^ 2) * max t 0 / 2) + (-(freq n ^ 2) * max s 0 / 2) := by
    rw [max_eq_left (add_nonneg ht hs), max_eq_left ht, max_eq_left hs]; ring
  rw [heatMult, heatMult, heatMult, e, Real.exp_add, Complex.ofReal_mul]

lemma continuous_heatMult (n : ℕ) : Continuous fun t => heatMult t n := by
  unfold heatMult; fun_prop

/-- The heat multiplier on `L2` (`mult` with the clamped time). -/
def heatL2 (t : ℝ) : L2 →L[ℂ] L2 := mult (heatMult t) 1 (norm_heatMult_le t)

lemma heatL2_apply (t : ℝ) (a : L2) (n : ℕ) : heatL2 t a n = heatMult t n * a n := rfl

lemma norm_heatL2_le (t : ℝ) : ‖heatL2 t‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a => by
    have h := norm_mult_le (heatMult t) 1 (norm_heatMult_le t) a
    rw [one_mul] at h ⊢
    exact h

/-- The heat semigroup on `Hd P`: `heatL2 t` applied to every frequency class. -/
def heat (t : ℝ) : Hd P →L[ℂ] Hd P := mapH P (heatL2 t)

lemma heat_apply (t : ℝ) (u : Hd P) (k : Idx P.d) (n : ℕ) :
    WithLp.ofLp (heat P t u) k n = heatMult t n * WithLp.ofLp u k n := by
  rw [heat, mapH_apply, heatL2_apply]

lemma norm_mapH_le (A : L2 →L[ℂ] L2) : ‖mapH P A‖ ≤ ‖A‖ := by
  unfold mapH
  exact LinearMap.mkContinuous_norm_le _ (norm_nonneg A) _

/-- (1) The heat semigroup is a contraction. -/
lemma norm_heat_le (t : ℝ) : ‖heat P t‖ ≤ 1 :=
  (norm_mapH_le P _).trans (norm_heatL2_le t)

lemma heat_zero : heat P 0 = ContinuousLinearMap.id ℂ (Hd P) := by
  ext u k n
  simp [heat_apply, heatMult_zero]

/-- (2) Semigroup law on nonnegative times. -/
lemma heat_add {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    heat P (t + s) = (heat P t).comp (heat P s) := by
  ext u k n
  simp [heat_apply, heatMult_add ht hs, mul_assoc]

/-! ### (3) Strong continuity -/

lemma norm_sq_heat_sub (t t0 : ℝ) (u : Hd P) :
    ‖heat P t u - heat P t0 u‖ ^ 2 =
      ∑ k : Idx P.d, ∑' n : ℕ, ‖(heatMult t n - heatMult t0 n) * WithLp.ofLp u k n‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [norm_sq_eq_tsum]
  congr 1
  ext n
  simp [heat_apply, sub_mul]

lemma continuous_heat_sub_sq (u : Hd P) (t0 : ℝ) :
    Continuous fun t => ‖heat P t u - heat P t0 u‖ ^ 2 := by
  simp only [norm_sq_heat_sub]
  refine continuous_finsetSum _ fun k _ => continuous_tsum
    (u := fun n => 4 * ‖WithLp.ofLp u k n‖ ^ 2) (fun n => ?_) ((summable_norm_sq _).mul_left 4)
    (fun n t => ?_)
  · exact (((continuous_heatMult n).sub continuous_const).mul continuous_const).norm.pow 2
  · rw [Real.norm_of_nonneg (by positivity)]
    have h1 : ‖heatMult t n - heatMult t0 n‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by linarith [norm_heatMult_le t n, norm_heatMult_le t0 n])
    have h2 : ‖heatMult t n - heatMult t0 n‖ * ‖WithLp.ofLp u k n‖ ≤ 2 * ‖WithLp.ofLp u k n‖ :=
      mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    rw [norm_mul]
    calc (‖heatMult t n - heatMult t0 n‖ * ‖WithLp.ofLp u k n‖) ^ 2
        ≤ (2 * ‖WithLp.ofLp u k n‖) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
      _ = 4 * ‖WithLp.ofLp u k n‖ ^ 2 := by ring

/-- (3) Strong continuity: `t ↦ heat t u` is continuous (in particular on `[0, ∞)`). -/
theorem continuous_heat (u : Hd P) : Continuous fun t => heat P t u := by
  refine continuous_iff_continuousAt.2 fun t0 => ?_
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have h : Tendsto (fun t => ‖heat P t u - heat P t0 u‖ ^ 2) (𝓝 t0) (𝓝 0) := by
    have := (continuous_heat_sub_sq P u t0).tendsto t0
    simpa only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      using this
  have hs := (Real.continuous_sqrt.tendsto 0).comp h
  simp only [Real.sqrt_zero] at hs
  exact hs.congr fun t => by simp [Function.comp, Real.sqrt_sq (norm_nonneg _)]

theorem continuousOn_heat (u : Hd P) : ContinuousOn (fun t => heat P t u) (Set.Ici 0) :=
  (continuous_heat P u).continuousOn

/-! ### Weighted Sobolev norms and (4) smoothing -/

/-- Weighted ℓ²-Sobolev norm of order `r` of `u` read at level `s`: mode `m = freq n` has weight
`m^{2(r-s)}`. Equals the `Hd` norm when `r = s` (`sobNorm_self`). -/
def sobNorm (s r : ℝ) (u : Hd P) : ℝ :=
  Real.sqrt (∑ k : Idx P.d, ∑' n : ℕ, freq n ^ (2 * (r - s)) * ‖WithLp.ofLp u k n‖ ^ 2)

lemma norm_sq_eq_sum_tsum (u : Hd P) : ‖u‖ ^ 2 = ∑ k : Idx P.d, ∑' n : ℕ, ‖WithLp.ofLp u k n‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun k _ => norm_sq_eq_tsum _

lemma sobNorm_self (s : ℝ) (u : Hd P) : sobNorm P s s u = ‖u‖ := by
  unfold sobNorm
  simp only [sub_self, mul_zero, Real.rpow_zero, one_mul]
  rw [← Real.sqrt_sq (norm_nonneg u), norm_sq_eq_sum_tsum]

/-- `m^{2β} e^{-m² t} ≤ e^{β log β - β} t^{-β}` for `m ≥ 1`, `t > 0`, `β ≥ 0`. -/
lemma rpow_mul_exp_le (β y : ℝ) (hβ : 0 < β) (hy : 0 < y) :
    y ^ β * Real.exp (-y) ≤ Real.exp (β * Real.log β - β) := by
  rw [Real.rpow_def_of_pos hy, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h1 : Real.log (y / β) ≤ y / β - 1 := Real.log_le_sub_one_of_pos (div_pos hy hβ)
  rw [Real.log_div hy.ne' hβ.ne'] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 hβ.le
  have h3 : β * (y / β - 1) = y - β := by field_simp
  rw [h3] at h2
  nlinarith [h2]

lemma weight_le (β t x : ℝ) (hβ : 0 ≤ β) (ht : 0 < t) (hx : 1 ≤ x) :
    x ^ (2 * β) * Real.exp (-(x ^ 2 * t)) ≤ Real.exp (β * Real.log β - β) * t ^ (-β) := by
  have hx0 : 0 < x := by linarith
  have hK : 0 ≤ Real.exp (β * Real.log β - β) := (Real.exp_pos _).le
  rcases hβ.eq_or_lt with rfl | hβpos
  · have h1 : Real.exp (-(x ^ 2 * t)) ≤ 1 :=
      Real.exp_le_one_iff.2 (by have : 0 ≤ x ^ 2 * t := by positivity
                                linarith)
    simpa using h1
  · have hy : 0 < x ^ 2 * t := by positivity
    have e1 : (x ^ 2 * t) ^ β = x ^ (2 * β) * t ^ β := by
      rw [Real.mul_rpow (by positivity) ht.le, Real.rpow_mul hx0.le, Real.rpow_two]
    have e2 : t ^ (-β) * t ^ β = 1 := by
      rw [Real.rpow_neg ht.le, inv_mul_cancel₀ (Real.rpow_pos_of_pos ht β).ne']
    have key := rpow_mul_exp_le β (x ^ 2 * t) hβpos hy
    rw [e1] at key
    have hm := mul_le_mul_of_nonneg_left key (Real.rpow_nonneg ht.le (-β))
    have eq : t ^ (-β) * ((x ^ (2 * β) * t ^ β) * Real.exp (-(x ^ 2 * t)))
        = x ^ (2 * β) * Real.exp (-(x ^ 2 * t)) := by
      linear_combination (x ^ (2 * β) * Real.exp (-(x ^ 2 * t))) * e2
    rw [← eq]
    linarith [hm, mul_comm (Real.exp (β * Real.log β - β)) (t ^ (-β))]

/-- (4) Smoothing on the weighted Sobolev scale:
`‖e^{tΔ/2} u‖_{s+β} ≤ C_β t^{-β/2} ‖u‖_s` with `C_β = e^{(β log β - β)/2}`. -/
theorem sobNorm_heat_le (s β : ℝ) (hβ : 0 ≤ β) (t : ℝ) (ht : 0 < t) (u : Hd P) :
    sobNorm P s (s + β) (heat P t u) ≤
      Real.sqrt (Real.exp (β * Real.log β - β)) * t ^ (-(β / 2)) * sobNorm P s s u := by
  have hK : 0 ≤ Real.exp (β * Real.log β - β) := (Real.exp_pos _).le
  have hmax : max t 0 = t := max_eq_left ht.le
  have hn : ∀ n : ℕ, ‖heatMult t n‖ ^ 2 = Real.exp (-(freq n ^ 2 * t)) := by
    intro n
    rw [heatMult, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le, hmax,
      sq, ← Real.exp_add]
    congr 1
    ring
  have key : ∀ a : L2, ∑' n : ℕ, freq n ^ (2 * (s + β - s)) * ‖heatMult t n * a n‖ ^ 2 ≤
      (Real.exp (β * Real.log β - β) * t ^ (-β)) * ∑' n : ℕ, ‖a n‖ ^ 2 := by
    intro a
    have hw : ∀ n : ℕ, freq n ^ (2 * (s + β - s)) * ‖heatMult t n * a n‖ ^ 2 ≤
        (Real.exp (β * Real.log β - β) * t ^ (-β)) * ‖a n‖ ^ 2 := by
      intro n
      rw [add_sub_cancel_left, norm_mul, mul_pow, hn n, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (weight_le β t (freq n) hβ ht (one_le_freq n))
        (sq_nonneg _)
    rw [← tsum_mul_left]
    exact (Summable.of_nonneg_of_le (fun n => mul_nonneg (Real.rpow_nonneg (freq_pos n).le _) (sq_nonneg _)) hw
      ((summable_norm_sq a).mul_left _)).tsum_le_tsum hw ((summable_norm_sq a).mul_left _)
  have hX : ∑ k : Idx P.d, ∑' n : ℕ, freq n ^ (2 * (s + β - s)) * ‖WithLp.ofLp (heat P t u) k n‖ ^ 2
      ≤ (Real.exp (β * Real.log β - β) * t ^ (-β)) * ‖u‖ ^ 2 := by
    rw [norm_sq_eq_sum_tsum, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    simp only [heat_apply]
    exact key (WithLp.ofLp u k)
  rw [sobNorm_self]
  unfold sobNorm
  calc Real.sqrt (∑ k : Idx P.d, ∑' n : ℕ, freq n ^ (2 * (s + β - s)) *
          ‖WithLp.ofLp (heat P t u) k n‖ ^ 2)
      ≤ Real.sqrt ((Real.exp (β * Real.log β - β) * t ^ (-β)) * ‖u‖ ^ 2) :=
        Real.sqrt_le_sqrt hX
    _ = Real.sqrt (Real.exp (β * Real.log β - β)) * t ^ (-(β / 2)) * ‖u‖ := by
        have hq : Real.sqrt (t ^ (-β)) = t ^ (-(β / 2)) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ht.le]
          ring_nf
        rw [Real.sqrt_mul (mul_nonneg hK (Real.rpow_nonneg ht.le _)), Real.sqrt_mul hK,
          Real.sqrt_sq (norm_nonneg _), hq]

end Heat

end Kuramoto
