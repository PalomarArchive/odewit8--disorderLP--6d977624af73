module

public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! # T1-6: finite signed measures for smooth extension in time

A polynomial with zeros at the dyadic points below degree `n` gives a finite
measure whose first nonzero moment has degree `n`. Dilation makes its lower
absolute moments arbitrarily small without changing that moment. -/

@[expose] public section
noncomputable section

open Finset Polynomial
namespace Kuramoto.T1

private theorem dyadic_block (n : ℕ) (d : ℝ) :
    ∃ w c : Fin (n+1) → ℝ, (∀ i, 1 ≤ c i) ∧
      (∀ m : ℕ, m < n → (∑ i, w i * (-c i)^m) = 0) ∧
      (∑ i, w i * (-c i)^n) = d := by
  let p : Polynomial ℝ := ∏ j ∈ range n, (X - C ((2:ℝ)^j))
  have hdeg : p.natDegree = n := by
    dsimp [p]
    rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]
    simp only [natDegree_X_sub_C, Finset.sum_const, nsmul_eq_mul, mul_one, card_range, Nat.cast_id]
  have heval (m : ℕ) : (∑ i : Fin (n+1), p.coeff i * ((2:ℝ)^i.val)^m) = p.eval (2^m) := by
    simp_rw [← pow_mul, Nat.mul_comm _ m, pow_mul]
    rw [eval_eq_sum_range' (by omega : p.natDegree < n+1)]
    exact Fin.sum_univ_eq_sum_range (fun i => p.coeff i * ((2:ℝ)^m)^i) (n+1)
  have hev (m : ℕ) : p.eval (2^m) = ∏ j ∈ range n, ((2:ℝ)^m-2^j) := by simp [p, eval_prod]
  have hpos : 0 < p.eval (2^n) := by
    rw [hev]
    exact prod_pos fun j hj => sub_pos.mpr (pow_lt_pow_right₀ (by norm_num) (mem_range.mp hj))
  let k := d / ((-1:ℝ)^n * p.eval (2^n))
  have he (m : ℕ) : (∑ i : Fin (n+1), (k*p.coeff i) * (-((2:ℝ)^i.val))^m) =
      k * (-1:ℝ)^m * p.eval (2^m) := by
    rw [← heval, mul_sum]
    apply sum_congr rfl
    intro i _
    rw [show -((2:ℝ)^i.val) = (-1) * 2^i.val by ring, mul_pow]
    ring
  refine ⟨fun i => k*p.coeff i, fun i => 2^i.val, fun i => one_le_pow₀ (by norm_num), ?_, ?_⟩
  · intro m hm
    rw [he, hev, prod_eq_zero (mem_range.mpr hm) (by simp), mul_zero]
  · rw [he]
    dsimp [k]; field_simp [hpos.ne']

/-- A degree-`n` moment correction with small lower absolute moments. -/
theorem exists_moment_block (n : ℕ) (d : ℝ) :
    ∃ a b : Fin (n+1) → ℝ, (∀ i, 1 ≤ b i) ∧
      (∀ m : ℕ, m < n → (∑ i, a i * (-b i)^m) = 0) ∧
      (∑ i, a i * (-b i)^n) = d ∧
      ∀ m : ℕ, m < n → (∑ i, |a i| * b i^m) ≤ (1/2 : ℝ)^n := by
  obtain ⟨w,c,hc,hz,hd⟩ := dyadic_block n d
  let A := ∑ i, |w i| * c i^n
  have hc0 (i) : 0 ≤ c i := zero_le_one.trans (hc i)
  have hA : 0 ≤ A := sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (pow_nonneg (hc0 i) _)
  let s := 1 + 2^n * A
  have hs : 1 ≤ s := by exact le_add_of_nonneg_right (mul_nonneg (by positivity) hA)
  have hs0 : 0 < s := one_pos.trans_le hs
  have hu (m : ℕ) : (∑ i, (w i/s^n) * (-(s * c i))^m) =
      (s^m / s^n) * ∑ i, w i * (-c i)^m := by
    rw [mul_sum]
    apply sum_congr rfl; intro i _
    rw [← mul_neg, mul_pow]; ring
  refine ⟨fun i => w i/s^n, fun i => s*c i, fun i => one_le_mul_of_one_le_of_one_le hs (hc i), ?_, ?_, ?_⟩
  · intro m hm; rw [hu, hz m hm, mul_zero]
  · rw [hu, div_self (pow_ne_zero _ hs0.ne'), one_mul, hd]
  · intro m hm
    have hmA : (∑ i, |w i| * c i^m) ≤ A :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (hc i) hm.le) (abs_nonneg _)
    have hpow : s^m * s ≤ s^n := by rw [← pow_succ]; exact pow_le_pow_right₀ hs hm
    have hratio : s^m / s^n ≤ 1 / s := (div_le_div_iff₀ (pow_pos hs0 _) hs0).mpr (by simpa using hpow)
    calc
      (∑ i, |w i / s^n| * (s*c i)^m) = (s^m / s^n) * ∑ i, |w i| * c i^m := by
        rw [mul_sum]; apply sum_congr rfl; intro i _
        rw [abs_div, abs_of_pos (pow_pos hs0 _), mul_pow]; ring
      _ ≤ (1/s)*A := mul_le_mul hratio hmA
        (sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (pow_nonneg (hc0 i) _)) (by positivity)
      _ ≤ (1/2:ℝ)^n := by
        rw [one_div_pow, one_div_mul_eq_div]
        apply (div_le_div_iff₀ hs0 (by positivity)).mpr
        dsimp [s]; linarith only [mul_comm A ((2:ℝ)^n)]

end Kuramoto.T1
