module

public import KuramotoLean.T1.Shift

/-!
# T1-1, part B: the operators `B_δ`, `L_δ`, `L*_δ` on every Sobolev level of `Hd P`

Luçon–Poquet, arXiv:1505.00497, (2.13), (B.3); Bertini–Giacomin–Pakdaman 2010 for `δ = 0`.

`Hd P` stores the positive modes `m ≥ 1` of real mean-zero distributions; read at level `σ`,
`a : L2` stands for `û_m = (√λ)⁻¹ m^{-σ} a_{m-1}` (`Hd.coeff`). For a profile `q` with Fourier
coefficients `q̂^k_l` (`Prof`) put `M_q = ∑ⱼ λⱼ q̂ʲ₁`, `κ = πK`, `g₁ = iκ M_q`, `g₋₁ = -iκ conj M_q`
(the modes `±1` of `J∗q`). With `û₀ = 0` and `M(u) = ∑ⱼ λⱼ ûʲ₁`:

* `(B u)^k_m = -i m [ δωᵏ û_m + g₁ û_{m-1} + g₋₁ û_{m+1} + iκ M(u) q̂ᵏ_{m-1} - iκ conj M(u) q̂ᵏ_{m+1} ]`,
  i.e. `B u = -∂(u (δω + J∗q)) - ∂(q J∗u)`;
* `L = ½Δ + B`, with `½Δ` the multiplier `-m²/2`;
* `(B* v)^k_m = i m δωᵏ v̂_m + i (m-1) g₁ v̂_{m-1} + i (m+1) g₋₁ v̂_{m+1} - [m=1] iκ ... (J_c-term)`,
  i.e. `B* v = (δω + J∗q) ∂v - J_c[∑ λ q ∂v]`.

`Bop σ : Hd P →L[ℝ] Hd P` realises `B : H^σ → H^{σ-1}` (an `ℝ`-linear map: `conj M(u)` occurs);
`Lop_H σ`, `Ladj_H σ` realise `L, L* : H^σ → H^{σ-2}`. Their boundedness is part of the
construction, so `‖B u‖_{σ-1} ≤ ‖Bop σ‖ ‖u‖_σ`.
-/

@[expose] public section

noncomputable section

namespace Kuramoto
namespace T1

open scoped ComplexConjugate ENNReal

variable {P : Params}

/-! ## Per-class operators on `Hd P` -/

/-- Apply a (possibly class-dependent) bounded operator of `L2` to each class of `Hd P`. -/
def mapHk (A : Idx P.d → L2 →L[ℂ] L2) : Hd P →L[ℂ] Hd P :=
  LinearMap.mkContinuous
    { toFun := fun u => WithLp.toLp 2 (fun k => A k (WithLp.ofLp u k))
      map_add' := fun u v => by ext k : 1; simp
      map_smul' := fun c u => by ext k : 1; simp }
    (∑ k, ‖A k‖) (fun u => by
      have hS : ∀ k, ‖A k‖ ≤ ∑ j, ‖A j‖ := fun k =>
        Finset.single_le_sum (f := fun j => ‖A j‖) (fun j _ => norm_nonneg _) (Finset.mem_univ k)
      have hS0 : 0 ≤ ∑ j, ‖A j‖ := Finset.sum_nonneg fun j _ => norm_nonneg _
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
      rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ => by
        have h1 : ‖A k (WithLp.ofLp u k)‖ ≤ (∑ j, ‖A j‖) * ‖WithLp.ofLp u k‖ :=
          (A k).le_opNorm _ |>.trans (mul_le_mul_of_nonneg_right (hS k) (norm_nonneg _))
        simpa using pow_le_pow_left₀ (norm_nonneg _) h1 2 |>.trans_eq (mul_pow _ _ _))

lemma mapHk_apply (A : Idx P.d → L2 →L[ℂ] L2) (u : Hd P) (k : Idx P.d) :
    WithLp.ofLp (mapHk A u) k = A k (WithLp.ofLp u k) := rfl

/-! ## The profile -/

/-- A smooth profile, through its Fourier coefficients `q̂ᵏ_l` (`l ∈ ℤ`, including `l = 0`),
which decay faster than any power. (For a smooth periodic `q`, `qc k = fc (q k)`.) -/
structure Prof (P : Params) where
  /-- The Fourier coefficients `q̂ᵏ_l`. -/
  qc : Idx P.d → ℤ → ℂ
  /-- Rapid decay. -/
  decay : ∀ j : ℕ, ∃ C, 0 ≤ C ∧ ∀ k m, ‖qc k m‖ ≤ C / (1 + |(m : ℝ)|) ^ j

namespace Prof

variable (Q : Prof P)

/-- `κ = πK`. -/
def κ (P : Params) : ℝ := Real.pi * P.K

/-- `M_q = ∑ⱼ λⱼ q̂ʲ₁`. -/
def Mq : ℂ := ∑ j, (P.lam j : ℂ) * Q.qc j 1

/-- The mode `+1` of `J∗q`: `g₁ = iκ M_q`. -/
def g1 : ℂ := Complex.I * (κ P : ℂ) * Q.Mq

/-- The mode `-1` of `J∗q`: `g₋₁ = -iκ conj M_q`. -/
def gm1 : ℂ := -Complex.I * (κ P : ℂ) * conj Q.Mq

/-- The class-`k` coefficient vector `n ↦ (n+1)^τ q̂ᵏ_{n+1+h}` (a shift of `q̂` at level `τ`). -/
def vecS (τ : ℝ) (h : ℤ) (k : Idx P.d) : L2 :=
  ofMem (fun n : ℕ => ((freq n ^ τ : ℝ) : ℂ) * Q.qc k ((n : ℤ) + 1 + h))
    (memℓp_shift_of_decay (g := Q.qc k) (fun j => by
      obtain ⟨C, hC0, hC⟩ := Q.decay j
      exact ⟨C, hC0, fun m => hC k m⟩) τ h)

@[simp] lemma vecS_apply (τ : ℝ) (h : ℤ) (k : Idx P.d) (n : ℕ) :
    Q.vecS τ h k n = ((freq n ^ τ : ℝ) : ℂ) * Q.qc k ((n : ℤ) + 1 + h) := rfl

end Prof

/-! ## Weights of the shifts -/

/-- `((n+1)/n)^τ` for `n ≥ 1` (`0` at `n = 0`): the level change of the mode `m = n+1` read at
the mode `m - 1`. -/
def wUp (τ : ℝ) (n : ℕ) : ℝ := if n = 0 then 0 else (freq n / n) ^ τ

/-- `((n+1)/(n+2))^τ`: the level change of the mode `m` read at the mode `m + 1`. -/
def wDown (τ : ℝ) (n : ℕ) : ℝ := (freq n / freq (n + 1)) ^ τ

lemma norm_wUp_le (τ : ℝ) (n : ℕ) : ‖(wUp τ n : ℂ)‖ ≤ 2 ^ |τ| := by
  unfold wUp
  by_cases h : n = 0
  · simp [h]; positivity
  · rw [if_neg h, Complex.norm_real, Real.norm_eq_abs]
    have hn : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h
    have hn0 : (0 : ℝ) < n := by linarith
    have hf : freq n / n = ((n : ℝ) + 1) / n := rfl
    rw [abs_of_nonneg (Real.rpow_nonneg (div_nonneg (freq_pos n).le hn0.le) _)]
    refine rpow_le_two_pow_abs ?_ ?_ τ <;> rw [hf]
    · rw [le_div_iff₀ hn0]; linarith
    · rw [div_le_iff₀ hn0]; linarith

lemma norm_wDown_le (τ : ℝ) (n : ℕ) : ‖(wDown τ n : ℂ)‖ ≤ 2 ^ |τ| := by
  unfold wDown
  rw [Complex.norm_real, Real.norm_eq_abs]
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [abs_of_nonneg (by have := freq_pos n; have := freq_pos (n + 1); positivity)]
  refine rpow_le_two_pow_abs ?_ ?_ τ <;> simp only [freq] <;> push_cast
  · rw [le_div_iff₀ (by linarith)]; linarith
  · rw [div_le_iff₀ (by linarith)]; linarith

/-! ## The first-order band part -/

namespace Prof

variable (Q : Prof P) (δ : ℝ)

/-- The banded part of the class-`k` first-order operator, with sign/phase `ε` (`|ε| = 1`) and
level exponent `τ`: `α = ε δωᵏ`, `β = ε g₁ wUp τ`, `γ = ε g₋₁ wDown τ`. -/
def bandG (ε : ℂ) (hε : ‖ε‖ = 1) (τ : ℝ) (k : Idx P.d) : L2 →L[ℂ] L2 :=
  band (fun _ => ε * ((δ * P.ω k : ℝ) : ℂ)) (fun n => ε * Q.g1 * (wUp τ n : ℂ))
    (fun n => ε * Q.gm1 * (wDown τ n : ℂ)) |δ * P.ω k| (‖Q.g1‖ * 2 ^ |τ|) (‖Q.gm1‖ * 2 ^ |τ|)
    (fun n => by simp [hε, Complex.norm_real])
    (fun n => by
      rw [norm_mul, norm_mul, hε, one_mul]
      exact mul_le_mul_of_nonneg_left (norm_wUp_le τ n) (norm_nonneg _))
    (fun n => by
      rw [norm_mul, norm_mul, hε, one_mul]
      exact mul_le_mul_of_nonneg_left (norm_wDown_le τ n) (norm_nonneg _))

lemma bandG_apply (ε : ℂ) (hε : ‖ε‖ = 1) (τ : ℝ) (k : Idx P.d) (a : L2) (n : ℕ) :
    Q.bandG δ ε hε τ k a n = ε * ((δ * P.ω k : ℝ) : ℂ) * a n +
      (if n = 0 then 0 else ε * Q.g1 * (wUp τ n : ℂ) * a (n - 1)) +
      ε * Q.gm1 * (wDown τ n : ℂ) * a (n + 1) := by
  rw [bandG, band_apply]

end Prof

/-! ## The nonlocal (rank-two) parts -/

/-- The vector `E = (√λₖ δ_{n,0})ₖ`: `⟨E, u⟩_ℝ = Re M(u)`, `⟨iE, u⟩_ℝ = Im M(u)`, where
`M(u) = ∑ⱼ λⱼ ûʲ₁ = ∑ⱼ √λⱼ aʲ₀`. -/
def evec (P : Params) : Hd P :=
  WithLp.toLp 2 (fun k => ((Real.sqrt (P.lam k) : ℝ) : ℂ) • lp.single 2 0 (1 : ℂ))

namespace Prof

variable (Q : Prof P)

/-- The vector multiplying `Re M(u)` in `B u` (level `σ`): `κ √λₖ m^σ (q̂_{m-1} - q̂_{m+1})`. -/
def wRe (σ : ℝ) : Hd P :=
  WithLp.toLp 2 (fun k => (((κ P * Real.sqrt (P.lam k) : ℝ)) : ℂ) • (Q.vecS σ (-1) k - Q.vecS σ 1 k))

/-- The vector multiplying `Im M(u)` in `B u`: `iκ √λₖ m^σ (q̂_{m-1} + q̂_{m+1})`. -/
def wIm (σ : ℝ) : Hd P :=
  WithLp.toLp 2 (fun k => ((((κ P * Real.sqrt (P.lam k) : ℝ)) : ℂ) * Complex.I) •
    (Q.vecS σ (-1) k + Q.vecS σ 1 k))

/-- `Yc`: `∫ cos(∑ λ q ∂v) = 4π ⟨Yc σ, v⟩_ℝ` for `v` at level `σ`
(`Yc = √λₖ m^{1-σ} (-i/2)(q̂_{m-1} + q̂_{m+1})`). -/
def Yc (σ : ℝ) : Hd P :=
  WithLp.toLp 2 (fun k => (((Real.sqrt (P.lam k) : ℝ) : ℂ) * (-Complex.I / 2)) •
    (Q.vecS (1 - σ) (-1) k + Q.vecS (1 - σ) 1 k))

/-- `Ys`: `∫ sin(∑ λ q ∂v) = 4π ⟨Ys σ, v⟩_ℝ` (`Ys = -√λₖ m^{1-σ} (q̂_{m-1} - q̂_{m+1})/2`). -/
def Ys (σ : ℝ) : Hd P :=
  WithLp.toLp 2 (fun k => ((-(Real.sqrt (P.lam k)) / 2 : ℝ) : ℂ) •
    (Q.vecS (1 - σ) (-1) k - Q.vecS (1 - σ) 1 k))

variable (δ : ℝ)

/-- **The first-order part `B_δ = -∂(· (δω + J∗q)) - ∂(q J∗·)`**, as a bounded `ℝ`-linear map
`H^σ → H^{σ-1}` (both read through the representatives of `Hd P`). -/
def Bop (σ : ℝ) : Hd P →L[ℝ] Hd P :=
  ((mapHk fun k => Q.bandG δ (-Complex.I) (by simp) σ k).restrictScalars ℝ)
    + (innerSL ℝ (evec P)).smulRight (Q.wRe σ)
    + (innerSL ℝ (Complex.I • evec P)).smulRight (Q.wIm σ)

/-- **The first-order part of the adjoint**, `B*_δ v = (δω + J∗q) ∂v - J_c[∑ λ q ∂v]`, as a bounded
`ℝ`-linear map `H^σ → H^{σ-1}`. -/
def Badj (σ : ℝ) : Hd P →L[ℝ] Hd P :=
  ((mapHk fun k => Q.bandG δ Complex.I (by simp) (σ - 1) k).restrictScalars ℝ)
    + (innerSL ℝ (Q.Yc σ)).smulRight (((-2 * κ P : ℝ) : ℂ) • (Complex.I • evec P))
    + (innerSL ℝ (Q.Ys σ)).smulRight (((-2 * κ P : ℝ) : ℂ) • evec P)

/-- `L_δ : H^σ → H^{σ-2}` (`L = ½Δ + B`; `½Δ` is `-½` on the representatives). -/
def Lop_H (σ : ℝ) : Hd P →L[ℝ] Hd P :=
  (-(1 / 2 : ℝ)) • ContinuousLinearMap.id ℝ (Hd P) +
    ((inclH P (σ - 1) (σ - 2) (by linarith)).restrictScalars ℝ).comp (Q.Bop δ σ)

/-- `L*_δ : H^σ → H^{σ-2}`. -/
def Ladj_H (σ : ℝ) : Hd P →L[ℝ] Hd P :=
  (-(1 / 2 : ℝ)) • ContinuousLinearMap.id ℝ (Hd P) +
    ((inclH P (σ - 1) (σ - 2) (by linarith)).restrictScalars ℝ).comp (Q.Badj δ σ)

/-- **(ii)** `‖B u‖_{σ-1} ≤ C ‖u‖_σ` (and for `B*, L, L*`), with `C` the operator norm. -/
theorem norm_Bop_le (σ : ℝ) (u : Hd P) : ‖Q.Bop δ σ u‖ ≤ ‖Q.Bop δ σ‖ * ‖u‖ :=
  (Q.Bop δ σ).le_opNorm u

theorem norm_Badj_le (σ : ℝ) (u : Hd P) : ‖Q.Badj δ σ u‖ ≤ ‖Q.Badj δ σ‖ * ‖u‖ :=
  (Q.Badj δ σ).le_opNorm u

end Prof

/-! ## Coefficient formulas -/

/-- The representative `a = (√λ) m^σ û` of `u` at level `σ` (inverse of `Hd.coeff`). -/
lemma rep_eq (σ : ℝ) (u : Hd P) (k : Idx P.d) (n : ℕ) :
    WithLp.ofLp u k n =
      ((Real.sqrt (P.lam k) : ℝ) : ℂ) * ((freq n ^ σ : ℝ) : ℂ) * Hd.coeff P σ u k n := by
  have hl : (Real.sqrt (P.lam k)) ≠ 0 := (Real.sqrt_pos.mpr (P.lam_pos k)).ne'
  have hf := freq_pos n
  have hp : ((freq n ^ σ : ℝ) : ℂ) * ((freq n ^ (-σ) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add hf]; simp
  have hs : ((Real.sqrt (P.lam k) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hl
  simp only [Hd.coeff, coeff]
  push_cast
  field_simp
  linear_combination (-(WithLp.ofLp u k n)) * hp

lemma coeff_eq (τ : ℝ) (v : Hd P) (k : Idx P.d) (n : ℕ) :
    Hd.coeff P τ v k n = ((Real.sqrt (P.lam k) : ℝ) : ℂ)⁻¹ * (((freq n ^ (-τ) : ℝ) : ℂ) * WithLp.ofLp v k n) := by
  simp only [Hd.coeff, coeff]; push_cast; rfl

/-- `M(u) = ∑ⱼ λⱼ ûʲ₁` (any level: the mode `1` has weight `1`). -/
def Mfun (σ : ℝ) (u : Hd P) : ℂ := ∑ j, (P.lam j : ℂ) * Hd.coeff P σ u j 0

lemma inner_evec (σ : ℝ) (u : Hd P) :
    inner ℂ (evec P) u = Mfun σ u := by
  rw [PiLp.inner_apply, Mfun]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hl : (Real.sqrt (P.lam k) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (P.lam_pos k)).ne'
  have hs : ((Real.sqrt (P.lam k) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hl
  have hsq : ((Real.sqrt (P.lam k) : ℝ) : ℂ) ^ 2 = (P.lam k : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (P.lam_pos k).le]
  rw [coeff_eq]
  simp only [evec, inner_smul_left, lp.inner_single_left, Complex.conj_ofReal, one_mul]
  have : freq 0 ^ (-σ) = 1 := by simp [freq]
  rw [this]
  push_cast
  rw [← hsq]; field_simp
  simp [Complex.inner]

lemma inner_evec_re (σ : ℝ) (u : Hd P) : inner ℝ (evec P) u = (Mfun σ u).re := by
  rw [← re_inner_Hd, inner_evec]

lemma inner_I_evec_im (σ : ℝ) (u : Hd P) : inner ℝ (Complex.I • evec P) u = (Mfun σ u).im := by
  rw [← re_inner_Hd, inner_smul_left, inner_evec σ u]
  simp

namespace Prof

variable (Q : Prof P) (δ : ℝ)

lemma Bop_apply (σ : ℝ) (u : Hd P) (k : Idx P.d) (n : ℕ) :
    WithLp.ofLp (Q.Bop δ σ u) k n =
      Q.bandG δ (-Complex.I) (by simp) σ k (WithLp.ofLp u k) n +
        ((Mfun σ u).re : ℂ) * WithLp.ofLp (Q.wRe σ) k n +
        ((Mfun σ u).im : ℂ) * WithLp.ofLp (Q.wIm σ) k n := by
  simp [Bop, mapHk_apply]
  rw [inner_evec_re σ u, inner_I_evec_im σ u]
  erw [Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply]
  simp [Complex.real_smul]

end Prof

lemma freq_pred {n : ℕ} (hn : n ≠ 0) : freq (n - 1) = (n : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  simp [freq]

lemma up_alg (x τ y : ℝ) {n : ℕ} (hn : n ≠ 0) :
    ((freq n ^ x : ℝ) : ℂ) * (wUp τ n : ℂ) * ((freq (n - 1) ^ y : ℝ) : ℂ) =
      ((freq n ^ (x + τ) * (n : ℝ) ^ (y - τ) : ℝ) : ℂ) := by
  have hf := freq_pos n
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, freq_pred hn]
  congr 1
  rw [wUp, if_neg hn, Real.div_rpow hf.le hn0.le, Real.rpow_add hf, Real.rpow_sub hn0]
  field_simp

lemma down_alg (x τ y : ℝ) (n : ℕ) :
    ((freq n ^ x : ℝ) : ℂ) * (wDown τ n : ℂ) * ((freq (n + 1) ^ y : ℝ) : ℂ) =
      ((freq n ^ (x + τ) * (freq (n + 1)) ^ (y - τ) : ℝ) : ℂ) := by
  have hf := freq_pos n
  have hf1 := freq_pos (n + 1)
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1
  rw [wDown, Real.div_rpow hf.le hf1.le, Real.rpow_add hf, Real.rpow_sub hf1]
  field_simp

lemma freq_zero_rpow (x : ℝ) : freq 0 ^ x = 1 := by simp [freq]

lemma rpow_cancel (n : ℕ) (σ : ℝ) :
    ((freq n ^ (-(σ - 1)) : ℝ) : ℂ) * ((freq n ^ σ : ℝ) : ℂ) = (freq n : ℂ) := by
  have hf := freq_pos n
  rw [← Complex.ofReal_mul, ← Real.rpow_add hf]
  rw [show -(σ - 1) + σ = 1 by ring, Real.rpow_one]

namespace Prof

variable (Q : Prof P) (δ : ℝ)

lemma wRe_apply (σ : ℝ) (k : Idx P.d) (n : ℕ) :
    WithLp.ofLp (Q.wRe σ) k n = ((κ P * Real.sqrt (P.lam k) : ℝ) : ℂ) *
      (((freq n ^ σ : ℝ) : ℂ) * (Q.qc k ((n : ℤ) + 1 + -1) - Q.qc k ((n : ℤ) + 1 + 1))) := by
  simp [wRe, mul_sub]
  erw [Pi.smul_apply, Pi.sub_apply]
  simp [mul_sub]

lemma wIm_apply (σ : ℝ) (k : Idx P.d) (n : ℕ) :
    WithLp.ofLp (Q.wIm σ) k n = ((κ P * Real.sqrt (P.lam k) : ℝ) : ℂ) * Complex.I *
      (((freq n ^ σ : ℝ) : ℂ) * (Q.qc k ((n : ℤ) + 1 + -1) + Q.qc k ((n : ℤ) + 1 + 1))) := by
  simp [wIm, mul_add]
  erw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply]
  simp [mul_add]

lemma Yc_apply (σ : ℝ) (k : Idx P.d) (n : ℕ) :
    WithLp.ofLp (Q.Yc σ) k n = ((Real.sqrt (P.lam k) : ℝ) : ℂ) * (-Complex.I / 2) *
      (((freq n ^ (1 - σ) : ℝ) : ℂ) * (Q.qc k ((n : ℤ) + 1 + -1) + Q.qc k ((n : ℤ) + 1 + 1))) := by
  simp [Yc, mul_add]
  erw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply]
  simp [mul_add]

lemma Ys_apply (σ : ℝ) (k : Idx P.d) (n : ℕ) :
    WithLp.ofLp (Q.Ys σ) k n = ((-(Real.sqrt (P.lam k)) / 2 : ℝ) : ℂ) *
      (((freq n ^ (1 - σ) : ℝ) : ℂ) * (Q.qc k ((n : ℤ) + 1 + -1) - Q.qc k ((n : ℤ) + 1 + 1))) := by
  simp [Ys, mul_sub]
  erw [Pi.smul_apply, Pi.sub_apply]
  simp [mul_sub]

/-- **(i) Coefficient formula for `B_δ`.** For `u : Hd P` read at level `σ` (`c_m = ûᵏ_m`,
`c_0 = 0`), the mode `m = n+1` of `B u` (read at level `σ - 1`) is
`-i m [δωᵏ c_m + g₁ c_{m-1} + g₋₁ c_{m+1} + iκ M(u) q̂ᵏ_{m-1} - iκ conj M(u) q̂ᵏ_{m+1}]`. -/
theorem coeff_Bop (σ : ℝ) (u : Hd P) (k : Idx P.d) (n : ℕ) :
    Hd.coeff P (σ - 1) (Q.Bop δ σ u) k n =
      -Complex.I * (freq n : ℂ) *
        (((δ * P.ω k : ℝ) : ℂ) * Hd.coeff P σ u k n
          + Q.g1 * (if n = 0 then 0 else Hd.coeff P σ u k (n - 1))
          + Q.gm1 * Hd.coeff P σ u k (n + 1)
          + Complex.I * (κ P : ℂ) * Mfun σ u * Q.qc k (n : ℤ)
          - Complex.I * (κ P : ℂ) * conj (Mfun σ u) * Q.qc k ((n : ℤ) + 2)) := by
  have hl : ((Real.sqrt (P.lam k) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (P.lam_pos k)).ne'
  have hM : Mfun σ u = ((Mfun σ u).re : ℂ) + ((Mfun σ u).im : ℂ) * Complex.I := by
    exact (Complex.re_add_im _).symm
  have hMc : conj (Mfun σ u) = ((Mfun σ u).re : ℂ) - ((Mfun σ u).im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  have h3 := rpow_cancel n σ
  have h2 := down_alg (-(σ - 1)) σ σ n
  rw [show -(σ - 1) + σ = 1 by ring, show σ - σ = 0 by ring, Real.rpow_one, Real.rpow_zero,
    mul_one] at h2
  rw [coeff_eq, Bop_apply, bandG_apply, wRe_apply, wIm_apply, rep_eq σ u k n,
    rep_eq σ u k (n + 1)]
  simp only [Complex.ofReal_mul, show (n : ℤ) + 1 + -1 = n by ring,
    show (n : ℤ) + 1 + 1 = (n : ℤ) + 2 by ring]
  by_cases hn : n = 0
  · subst hn
    simp only [if_true, if_pos rfl]
    have f0 : freq 0 = 1 := by simp [freq]
    simp only [freq_zero_rpow, f0, Complex.ofReal_one, one_mul, Nat.cast_zero, zero_add,
      Int.cast_zero, one_mul, Real.one_rpow, Complex.ofReal_one] at h3 h2 ⊢
    rw [inv_mul_eq_iff_eq_mul₀ hl]
    linear_combination
      (-Complex.I * Q.gm1 * ((P.lam k).sqrt : ℂ) * Hd.coeff P σ u k 1) * h2
      + (-(κ P : ℂ) * ((P.lam k).sqrt : ℂ) * Q.qc k 0) * hM
      + ((κ P : ℂ) * ((P.lam k).sqrt : ℂ) * Q.qc k 2) * hMc
      + (((P.lam k).sqrt : ℂ) * (κ P : ℂ) *
          (Q.qc k 0 * Mfun σ u - Q.qc k 2 * conj (Mfun σ u))) * Complex.I_sq
  · have h1 := up_alg (-(σ - 1)) σ σ hn
    rw [show -(σ - 1) + σ = 1 by ring, show σ - σ = 0 by ring, Real.rpow_one, Real.rpow_zero,
      mul_one] at h1
    rw [if_neg hn, if_neg hn, rep_eq σ u k (n - 1), inv_mul_eq_iff_eq_mul₀ hl]
    linear_combination
      (-Complex.I * (δ : ℂ) * (P.ω k : ℂ) * ((P.lam k).sqrt : ℂ) * Hd.coeff P σ u k n
        + ((Mfun σ u).re : ℂ) * (κ P : ℂ) * ((P.lam k).sqrt : ℂ) * (Q.qc k n - Q.qc k ((n : ℤ) + 2))
        + ((Mfun σ u).im : ℂ) * (κ P : ℂ) * ((P.lam k).sqrt : ℂ) * Complex.I *
          (Q.qc k n + Q.qc k ((n : ℤ) + 2))) * h3
      + (-Complex.I * Q.g1 * ((P.lam k).sqrt : ℂ) * Hd.coeff P σ u k (n - 1)) * h1
      + (-Complex.I * Q.gm1 * ((P.lam k).sqrt : ℂ) * Hd.coeff P σ u k (n + 1)) * h2
      + (-(κ P : ℂ) * ((P.lam k).sqrt : ℂ) * (freq n : ℂ) * Q.qc k n) * hM
      + ((κ P : ℂ) * ((P.lam k).sqrt : ℂ) * (freq n : ℂ) * Q.qc k ((n : ℤ) + 2)) * hMc
      + (((P.lam k).sqrt : ℂ) * (κ P : ℂ) * (freq n : ℂ) *
          (Q.qc k n * Mfun σ u - Q.qc k ((n : ℤ) + 2) * conj (Mfun σ u))) * Complex.I_sq

end Prof

lemma hd_add_apply (x y : Hd P) (k : Idx P.d) (n : ℕ) :
    WithLp.ofLp (x + y) k n = WithLp.ofLp x k n + WithLp.ofLp y k n := rfl

lemma hd_smulC_apply (c : ℂ) (x : Hd P) (k : Idx P.d) (n : ℕ) :
    WithLp.ofLp (c • x) k n = c * WithLp.ofLp x k n := rfl

lemma hd_smulR_apply (r : ℝ) (x : Hd P) (k : Idx P.d) (n : ℕ) :
    WithLp.ofLp (r • x) k n = (r : ℂ) * WithLp.ofLp x k n := by
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), hd_smulC_apply]
  rfl

lemma evec_apply (k : Idx P.d) (n : ℕ) :
    WithLp.ofLp (evec P) k n = if n = 0 then ((Real.sqrt (P.lam k) : ℝ) : ℂ) else 0 := by
  show ((Real.sqrt (P.lam k) : ℝ) : ℂ) * (lp.single 2 0 (1 : ℂ) : L2) n = _
  by_cases h : n = 0
  · subst h; simp [lp.single_apply]
  · simp [lp.single_apply, h]

namespace Prof

variable (Q : Prof P) (δ : ℝ)

lemma Badj_apply (σ : ℝ) (v : Hd P) (k : Idx P.d) (n : ℕ) :
    WithLp.ofLp (Q.Badj δ σ v) k n =
      Q.bandG δ Complex.I (by simp) (σ - 1) k (WithLp.ofLp v k) n +
        (((-2 * κ P : ℝ) : ℂ) * (inner ℝ (Q.Yc σ) v : ℝ)) * (Complex.I * WithLp.ofLp (evec P) k n) +
        (((-2 * κ P : ℝ) : ℂ) * (inner ℝ (Q.Ys σ) v : ℝ)) * WithLp.ofLp (evec P) k n := by
  simp only [Badj, ContinuousLinearMap.add_apply, ContinuousLinearMap.smulRight_apply,
    hd_add_apply, hd_smulR_apply, hd_smulC_apply, ContinuousLinearMap.coe_restrictScalars',
    mapHk_apply, innerSL_apply_apply]
  ring

/-- **(i) Coefficient formula for `B*_δ`.** The mode `m = n+1` of `B* v` (level `σ - 1`) is
`i m δωᵏ v̂_m + i (m-1) g₁ v̂_{m-1} + i (m+1) g₋₁ v̂_{m+1}`, plus, at `m = 1` only,
`-2κ (i ⟨Yc, v⟩ + ⟨Ys, v⟩)` (the mode `1` of `-J_c[∑ λ q ∂v]`). -/
theorem coeff_Badj (σ : ℝ) (v : Hd P) (k : Idx P.d) (n : ℕ) :
    Hd.coeff P (σ - 1) (Q.Badj δ σ v) k n =
      Complex.I * (freq n : ℂ) * ((δ * P.ω k : ℝ) : ℂ) * Hd.coeff P σ v k n
        + Complex.I * Q.g1 * (if n = 0 then 0 else (n : ℂ) * Hd.coeff P σ v k (n - 1))
        + Complex.I * Q.gm1 * (freq (n + 1) : ℂ) * Hd.coeff P σ v k (n + 1)
        + (if n = 0 then ((-2 * κ P : ℝ) : ℂ) *
            (Complex.I * (inner ℝ (Q.Yc σ) v : ℝ) + (inner ℝ (Q.Ys σ) v : ℝ)) else 0) := by
  have hl : ((Real.sqrt (P.lam k) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (P.lam_pos k)).ne'
  have h3 := rpow_cancel n σ
  have h2 := down_alg (-(σ - 1)) (σ - 1) σ n
  rw [show -(σ - 1) + (σ - 1) = 0 by ring, show σ - (σ - 1) = 1 by ring, Real.rpow_zero,
    Real.rpow_one, one_mul] at h2
  rw [coeff_eq, Badj_apply, bandG_apply, evec_apply, rep_eq σ v k n, rep_eq σ v k (n + 1)]
  simp only [Complex.ofReal_mul]
  by_cases hn : n = 0
  · subst hn
    have f0 : freq 0 = 1 := by simp [freq]
    simp only [freq_zero_rpow, f0, Complex.ofReal_one, one_mul, Nat.cast_zero, zero_add,
      Real.one_rpow, if_true, Complex.ofReal_neg, zero_mul, Complex.ofReal_ofNat, mul_zero] at h3 h2 ⊢
    rw [inv_mul_eq_iff_eq_mul₀ hl]
    linear_combination
      (Complex.I * Q.gm1 * ((P.lam k).sqrt : ℂ) * Hd.coeff P σ v k 1) * h2
  · have h1 := up_alg (-(σ - 1)) (σ - 1) σ hn
    rw [show -(σ - 1) + (σ - 1) = 0 by ring, show σ - (σ - 1) = 1 by ring, Real.rpow_zero,
      Real.rpow_one, one_mul] at h1
    simp only [if_neg hn]
    rw [rep_eq σ v k (n - 1), inv_mul_eq_iff_eq_mul₀ hl]
    linear_combination
      (Complex.I * (δ : ℂ) * (P.ω k : ℂ) * ((P.lam k).sqrt : ℂ) * Hd.coeff P σ v k n) * h3
      + (Complex.I * Q.g1 * ((P.lam k).sqrt : ℂ) * Hd.coeff P σ v k (n - 1)) * h1
      + (Complex.I * Q.gm1 * ((P.lam k).sqrt : ℂ) * Hd.coeff P σ v k (n + 1)) * h2

end Prof

end T1
end Kuramoto
