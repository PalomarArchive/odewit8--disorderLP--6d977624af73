module

public import KuramotoLean.LinearLink

/-!
# T1-1, part A: shifts on `L2` and Fourier-coefficient estimates

Banded operators on `L2 = ℓ²(ℕ; ℂ)` (`(T a)ₙ = αₙ aₙ + βₙ aₙ₋₁ + γₙ aₙ₊₁`) and the decay lemmas
for the Fourier coefficients of a smooth periodic function (all shifts, all Sobolev levels).
-/

@[expose] public section

noncomputable section

namespace Kuramoto
namespace T1

open scoped ComplexConjugate ENNReal

/-! ## Shifts -/

/-- `n ↦ a (n-1)` (and `0` at `n = 0`) is square summable. -/
lemma memℓp_shiftUp (a : L2) : Memℓp (fun n : ℕ => if n = 0 then (0 : ℂ) else a (n - 1)) 2 := by
  refine memℓp_gen ?_
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  have h : Summable fun n : ℕ => ‖(if n = 0 then (0 : ℂ) else a (n - 1))‖ ^ 2 := by
    rw [← summable_nat_add_iff 1]
    simpa using summable_norm_sq a
  exact h

lemma memℓp_shiftDown (a : L2) : Memℓp (fun n : ℕ => a (n + 1)) 2 := by
  refine memℓp_gen ?_
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  exact (summable_nat_add_iff 1).2 (summable_norm_sq a)

/-- Right shift `a ↦ (0, a₀, a₁, …)`: mode `m ↦ m+1`. -/
def shiftUpL : L2 →ₗ[ℂ] L2 where
  toFun a := ofMem _ (memℓp_shiftUp a)
  map_add' a b := by ext n; by_cases h : n = 0 <;> simp [ofMem, h] <;> (erw [Pi.add_apply]; simp [h])
  map_smul' c a := by ext n; by_cases h : n = 0 <;> simp [ofMem, h]

lemma norm_shiftUpL (a : L2) : ‖shiftUpL a‖ ≤ 1 * ‖a‖ := by
  rw [one_mul]
  refine lp.norm_le_of_tsum_le (p := 2) (by norm_num) (norm_nonneg _) ?_
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [norm_sq_eq_tsum]
  have hs : Summable fun n : ℕ => ‖shiftUpL a n‖ ^ 2 := summable_norm_sq _
  rw [hs.tsum_eq_zero_add]
  have h0 : ‖shiftUpL a 0‖ ^ 2 = 0 := by simp [shiftUpL, ofMem]
  rw [h0, zero_add]
  exact le_of_eq (tsum_congr fun n => by simp [shiftUpL, ofMem])

/-- Left shift `a ↦ (a₁, a₂, …)`: mode `m ↦ m-1`. -/
def shiftDownL : L2 →ₗ[ℂ] L2 where
  toFun a := ofMem _ (memℓp_shiftDown a)
  map_add' a b := by ext n; simp [ofMem]; erw [Pi.add_apply]
  map_smul' c a := by ext n; simp [ofMem]

lemma norm_shiftDownL (a : L2) : ‖shiftDownL a‖ ≤ 1 * ‖a‖ := by
  rw [one_mul]
  refine lp.norm_le_of_tsum_le (p := 2) (by norm_num) (norm_nonneg _) ?_
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [norm_sq_eq_tsum a]
  have hs : Summable fun n : ℕ => ‖a n‖ ^ 2 := summable_norm_sq _
  rw [hs.tsum_eq_zero_add]
  have : ∑' n : ℕ, ‖shiftDownL a n‖ ^ 2 = ∑' n : ℕ, ‖a (n + 1)‖ ^ 2 :=
    tsum_congr fun n => by simp [shiftDownL, ofMem]
  rw [this]
  linarith [sq_nonneg ‖a 0‖]

/-- The right shift as a bounded operator. -/
def shiftUp : L2 →L[ℂ] L2 := shiftUpL.mkContinuous 1 norm_shiftUpL
/-- The left shift as a bounded operator. -/
def shiftDown : L2 →L[ℂ] L2 := shiftDownL.mkContinuous 1 norm_shiftDownL

@[simp] lemma shiftUp_apply (a : L2) (n : ℕ) :
    shiftUp a n = if n = 0 then 0 else a (n - 1) := rfl
@[simp] lemma shiftDown_apply (a : L2) (n : ℕ) : shiftDown a n = a (n + 1) := rfl

/-- A banded operator `(T a)ₙ = αₙ aₙ + [n ≥ 1] βₙ aₙ₋₁ + γₙ aₙ₊₁`. -/
def band (α β γ : ℕ → ℂ) (Cα Cβ Cγ : ℝ) (hα : ∀ n, ‖α n‖ ≤ Cα) (hβ : ∀ n, ‖β n‖ ≤ Cβ)
    (hγ : ∀ n, ‖γ n‖ ≤ Cγ) : L2 →L[ℂ] L2 :=
  mult α Cα hα + (mult β Cβ hβ).comp shiftUp + (mult γ Cγ hγ).comp shiftDown

lemma band_apply (α β γ : ℕ → ℂ) (Cα Cβ Cγ : ℝ) (hα : ∀ n, ‖α n‖ ≤ Cα) (hβ : ∀ n, ‖β n‖ ≤ Cβ)
    (hγ : ∀ n, ‖γ n‖ ≤ Cγ) (a : L2) (n : ℕ) :
    band α β γ Cα Cβ Cγ hα hβ hγ a n =
      α n * a n + (if n = 0 then 0 else β n * a (n - 1)) + γ n * a (n + 1) := by
  by_cases h : n = 0 <;> simp [band, h]

/-! ## Decay of Fourier coefficients (all modes, all shifts) -/

/-- Polynomial decay `‖f̂_m‖ ≤ C (1+|m|)^{-j}` for **all** `m ∈ ℤ` (including `0`). -/
lemma fc_poly_decay {f : ℝ → ℝ} (hf : SPer f) (j : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ m : ℤ, ‖fc f m‖ ≤ C / (1 + |(m : ℝ)|) ^ j := by
  obtain ⟨C1, hC1, h1⟩ := hf.fc_decay j
  obtain ⟨C0, hC0, h0⟩ := norm_fc_le hf.cont
  refine ⟨max (2 ^ j * C1) C0, le_max_of_le_right hC0, fun m => ?_⟩
  by_cases hm : m = 0
  · subst hm
    simp only [Int.cast_zero, abs_zero, add_zero, one_pow, div_one]
    exact (h0 0).trans (le_max_right _ _)
  · have hpos : (0 : ℝ) < |(m : ℝ)| := by positivity
    have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by
      have : (1 : ℤ) ≤ |m| := Int.one_le_abs hm
      have h' : ((1 : ℤ) : ℝ) ≤ ((|m| : ℤ) : ℝ) := by exact_mod_cast this
      simpa using h'
    have h2 : (1 + |(m : ℝ)|) ≤ 2 * |(m : ℝ)| := by linarith
    have h3 : (1 + |(m : ℝ)|) ^ j ≤ 2 ^ j * |(m : ℝ)| ^ j := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) h2 j
    calc ‖fc f m‖ ≤ C1 / |(m : ℝ)| ^ j := h1 m hm
      _ ≤ (2 ^ j * C1) / (1 + |(m : ℝ)|) ^ j := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [pow_nonneg hpos.le j, mul_nonneg hC1 (pow_nonneg hpos.le j)]
      _ ≤ _ := by gcongr; exact le_max_left _ _

/-- Peetre's inequality in the form needed for shifts: `n+2 ≤ (|h|+1)(1+|n+1+h|)`. -/
lemma peetre_shift (n : ℕ) (h : ℤ) :
    ((n : ℝ) + 1) ≤ (1 + |(h : ℝ)|) * (1 + |(((n : ℤ) + 1 + h : ℤ) : ℝ)|) := by
  push_cast
  have h1 : (n : ℝ) + 1 = |(((n : ℝ) + 1 + h) - h)| := by
    rw [add_sub_cancel_right]; exact (abs_of_nonneg (by positivity)).symm
  have h2 := abs_sub ((n : ℝ) + 1 + h) (h : ℝ)
  have := abs_nonneg ((n : ℝ) + 1 + h)
  have := abs_nonneg (h : ℝ)
  nlinarith

/-- Any `g : ℤ → ℂ` with polynomial decay of every order has all shifts `n ↦ (n+1)^σ g(n+1+h)`
square summable. -/
lemma memℓp_shift_of_decay {g : ℤ → ℂ}
    (hg : ∀ j : ℕ, ∃ C, 0 ≤ C ∧ ∀ m : ℤ, ‖g m‖ ≤ C / (1 + |(m : ℝ)|) ^ j) (σ : ℝ) (h : ℤ) :
    Memℓp (fun n : ℕ => ((freq n ^ σ : ℝ) : ℂ) * g ((n : ℤ) + 1 + h)) 2 := by
  obtain ⟨j, hj⟩ : ∃ j : ℕ, σ - j < -1 / 2 :=
    ⟨⌈σ + 1⌉₊, by have := Nat.le_ceil (σ + 1); linarith⟩
  obtain ⟨C, hC0, hC⟩ := hg j
  refine memℓp_gen ?_
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    ((summable_freq_rpow hj).mul_left ((C * (1 + |(h : ℝ)|) ^ j) ^ 2))
  have hf0 := freq_pos n
  have hb := hC ((n : ℤ) + 1 + h)
  have hpe := peetre_shift n h
  set A : ℝ := 1 + |(((n : ℤ) + 1 + h : ℤ) : ℝ)| with hA
  have hApos : 0 < A := by positivity
  have hH : 0 < 1 + |(h : ℝ)| := by positivity
  have hfr : freq n ≤ (1 + |(h : ℝ)|) * A := by simpa [freq] using hpe
  have hbound : ‖g ((n : ℤ) + 1 + h)‖ ≤ C * (1 + |(h : ℝ)|) ^ j / freq n ^ j := by
    refine hb.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : freq n ^ j ≤ ((1 + |(h : ℝ)|) * A) ^ j := pow_le_pow_left₀ hf0.le hfr j
    rw [mul_pow] at this
    nlinarith [mul_le_mul_of_nonneg_left this hC0]
  have h1 : ‖((freq n ^ σ : ℝ) : ℂ) * g ((n : ℤ) + 1 + h)‖ ≤
      (C * (1 + |(h : ℝ)|) ^ j) * freq n ^ (σ - j) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc freq n ^ σ * ‖g ((n : ℤ) + 1 + h)‖
        ≤ freq n ^ σ * (C * (1 + |(h : ℝ)|) ^ j / freq n ^ j) := by gcongr
      _ = _ := by rw [Real.rpow_sub hf0, Real.rpow_natCast]; ring
  calc _ ≤ ((C * (1 + |(h : ℝ)|) ^ j) * freq n ^ (σ - j)) ^ 2 := by gcongr
    _ = (C * (1 + |(h : ℝ)|) ^ j) ^ 2 * freq n ^ (2 * (σ - j)) := by
      rw [mul_pow, ← Real.rpow_natCast (freq n ^ (σ - j)) 2, ← Real.rpow_mul hf0.le]
      push_cast; ring_nf

/-- For smooth `f`, every shift `n ↦ (n+1)^σ f̂_{n+1+h}` is square summable. -/
lemma memℓp_fc_shift {f : ℝ → ℝ} (hf : SPer f) (σ : ℝ) (h : ℤ) :
    Memℓp (fun n : ℕ => ((freq n ^ σ : ℝ) : ℂ) * fc f ((n : ℤ) + 1 + h)) 2 :=
  memℓp_shift_of_decay (fun j => fc_poly_decay hf j) σ h

/-- `(r)^σ ≤ 2^|σ|` for `r ∈ [1/2, 2]`. -/
lemma rpow_le_two_pow_abs {r : ℝ} (h1 : 1 / 2 ≤ r) (h2 : r ≤ 2) (σ : ℝ) : r ^ σ ≤ 2 ^ |σ| := by
  have hr : 0 < r := by linarith
  rcases le_total 0 σ with hσ | hσ
  · rw [abs_of_nonneg hσ]; exact Real.rpow_le_rpow hr.le h2 hσ
  · rw [abs_of_nonpos hσ]
    calc r ^ σ ≤ (1 / 2 : ℝ) ^ σ := Real.rpow_le_rpow_of_nonpos (by norm_num) h1 hσ
      _ = 2 ^ (-σ) := by rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]

end T1
end Kuramoto
