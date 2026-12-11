module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import KuramotoLean.Basic

/-!
# Sobolev spaces on the circle, on the Fourier side (block A2)

A real distribution `u` on `𝕋 = ℝ/2πℤ` with zero mean is determined by its Fourier coefficients
`û_m = (2π)⁻¹ ∫ u(θ) e^{-imθ} dθ` for `m ≥ 1`, since `û_{-m} = conj û_m` and `û_0 = 0`.
We index the modes by `n : ℕ`, where index `n` stands for the mode `m = n + 1` (see `freq`).

**Convention.** At every Sobolev level `s` we use the *same* Hilbert space `L2 = ℓ²(ℕ; ℂ)`.
An element `a : L2` read at level `s` stands for the distribution with
`û_{n+1} = (n+1)^{-s} a n` (see `coeff`). So `‖a‖² = ∑ₘ m^{2s} |û_m|²`, which is
`(4π)⁻¹ ∫ |∂^s u|²` for integer `s ≥ 0`. Under this convention:

* completeness, the inner product and Bochner integrals come for free from Mathlib;
* the derivative `∂_θ` from level `s` to level `s - 1` is the isometry `a ↦ i • a`;
* the inclusion of level `s` into level `t ≤ s` is the diagonal multiplier `(n+1)^{t-s}`.

The type does not record the level. Every statement says at which level its arguments are read.

The vector spaces `H^s_d` of [LP, (2.3), App. A] use the `λ`-weighted pairing
`⟨m, F⟩_d = ∑ₖ λᵏ ⟨mᵏ, Fᵏ⟩`. In `Hd` the component `k` is additionally scaled by `√λᵏ`. The weighted
pairing of a level `-s` and a level `s` vector is then the real inner product of `Hd` (see
`Hd.coeff`).

The norms differ from those of [LP] by fixed constant factors. This is harmless, since we only
prove existential statements about constants.
-/

@[expose] public section

noncomputable section

open scoped ENNReal ComplexConjugate

namespace Kuramoto

/-- `ℓ²(ℕ; ℂ)`: normalised Fourier coefficients of a real, zero-mean distribution on `𝕋`. -/
abbrev L2 := lp (fun _ : ℕ => ℂ) 2

/-- The Fourier mode `m = n + 1` represented by index `n`. -/
def freq (n : ℕ) : ℝ := n + 1

lemma freq_pos (n : ℕ) : 0 < freq n := by unfold freq; positivity

lemma one_le_freq (n : ℕ) : 1 ≤ freq n := by unfold freq; simp

/-- The Fourier coefficient `û_{n+1}` of `a : L2` read at level `s`. -/
def coeff (s : ℝ) (a : L2) (n : ℕ) : ℂ := ((freq n ^ (-s) : ℝ) : ℂ) * a n

/-! ## Bounded diagonal multipliers -/

section Mult

variable (m : ℕ → ℂ) (C : ℝ) (hm : ∀ n, ‖m n‖ ≤ C)
include hm

lemma memℓp_mul (a : L2) : Memℓp (fun n => m n * a n) 2 :=
  ((lp.memℓp a).norm.const_mul C).mono fun n => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hm n) (norm_nonneg _)

omit hm in
lemma norm_sq_eq_tsum (a : L2) : ‖a‖ ^ 2 = ∑' n, ‖a n‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) a
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
  exact h

omit hm in
lemma summable_norm_sq (a : L2) : Summable fun n => ‖a n‖ ^ 2 := by
  have h := (lp.memℓp a).summable (p := 2) (by norm_num)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
  exact h

omit hm in
/-- Build an element of `L2` from a square-summable sequence. -/
def ofMem (f : ℕ → ℂ) (hf : Memℓp f 2) : L2 := ⟨(f : PreLp fun _ : ℕ => ℂ), hf⟩

omit hm in
@[simp] lemma ofMem_apply (f : ℕ → ℂ) (hf : Memℓp f 2) (n : ℕ) : ofMem f hf n = f n := rfl

lemma mult_bound_nonneg : 0 ≤ C := (norm_nonneg _).trans (hm 0)

/-- The linear map underlying `mult`. -/
def multₗ : L2 →ₗ[ℂ] L2 where
  toFun a := ofMem (fun n => m n * a n) (memℓp_mul m C hm a)
  map_add' a b := by ext n; simp [mul_add]
  map_smul' c a := by ext n; simp [mul_left_comm]

lemma norm_multₗ_le (a : L2) : ‖multₗ m C hm a‖ ≤ C * ‖a‖ := by
  have hC := mult_bound_nonneg m C hm
  refine lp.norm_le_of_tsum_le (p := 2) (by norm_num) (by positivity) ?_
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [mul_pow, norm_sq_eq_tsum, ← tsum_mul_left]
  have hs := summable_norm_sq (multₗ m C hm a)
  refine hs.tsum_le_tsum (fun n => ?_) ((summable_norm_sq a).mul_left _)
  change ‖m n * a n‖ ^ 2 ≤ C ^ 2 * ‖a n‖ ^ 2
  rw [norm_mul, mul_pow]
  gcongr
  exact hm n

/-- The diagonal multiplier `a ↦ (m n * a n)ₙ` with `‖m n‖ ≤ C`. -/
def mult : L2 →L[ℂ] L2 :=
  (multₗ m C hm).mkContinuous C (norm_multₗ_le m C hm)

@[simp] lemma mult_apply (a : L2) (n : ℕ) : mult m C hm a n = m n * a n := rfl

lemma norm_mult_le (a : L2) : ‖mult m C hm a‖ ≤ C * ‖a‖ := norm_multₗ_le m C hm a

end Mult

/-! ## Change of level, derivative, rotations -/

/-- Inclusion of level `s` into level `t ≤ s`: multiplication by `(n+1)^{t-s} ≤ 1`. -/
def incl (s t : ℝ) (hts : t ≤ s) : L2 →L[ℂ] L2 :=
  mult (fun n => ((freq n ^ (t - s) : ℝ) : ℂ)) 1 fun n => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by have := freq_pos n; positivity)]
    exact Real.rpow_le_one_of_one_le_of_nonpos (one_le_freq n) (by linarith)

/-- The inclusion does not change the distribution. -/
lemma coeff_incl (s t : ℝ) (hts : t ≤ s) (a : L2) (n : ℕ) :
    coeff t (incl s t hts a) n = coeff s a n := by
  have hf := freq_pos n
  have h : freq n ^ (-t) * freq n ^ (t - s) = freq n ^ (-s) := by
    rw [← Real.rpow_add hf]; ring_nf
  simp only [coeff, incl, mult_apply]
  rw [← mul_assoc, ← Complex.ofReal_mul, h]

lemma norm_incl_le (s t : ℝ) (hts : t ≤ s) (a : L2) : ‖incl s t hts a‖ ≤ ‖a‖ := by
  have h := norm_mult_le (fun n => ((freq n ^ (t - s) : ℝ) : ℂ)) 1 (fun n => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by have := freq_pos n; positivity)]
    exact Real.rpow_le_one_of_one_le_of_nonpos (one_le_freq n) (by linarith)) a
  rw [one_mul] at h
  exact h

/-- `∂_θ` from level `s` to level `s - 1`: the normalised coefficients get multiplied by `i`. -/
def deriv : L2 →L[ℂ] L2 := Complex.I • ContinuousLinearMap.id ℂ L2

lemma coeff_deriv (s : ℝ) (a : L2) (n : ℕ) :
    coeff (s - 1) (deriv a) n = Complex.I * freq n * coeff s a n := by
  have hf := freq_pos n
  simp only [coeff, deriv, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply,
    lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  rw [show -(s - 1) = -s + 1 by ring, Real.rpow_add hf, Real.rpow_one]
  push_cast
  ring

lemma norm_deriv (a : L2) : ‖deriv a‖ = ‖a‖ := by
  simp [deriv, lp.norm_const_smul (p := 2) (by norm_num)]

/-- Rotation `u ↦ u(· - ψ)`: the mode `m` gets multiplied by `e^{-imψ}`. -/
def rot (ψ : ℝ) : L2 →L[ℂ] L2 :=
  mult (fun n => Complex.exp (((-(freq n * ψ) : ℝ) : ℂ) * Complex.I)) 1 fun n => by
    rw [Complex.norm_exp_ofReal_mul_I]

lemma rot_apply (ψ : ℝ) (a : L2) (n : ℕ) :
    rot ψ a n = Complex.exp (((-(freq n * ψ)) : ℝ) * Complex.I) * a n := rfl

/-- Rotations are isometries. -/
lemma norm_rot (ψ : ℝ) (a : L2) : ‖rot ψ a‖ = ‖a‖ := by
  have h := norm_mult_le (fun n => Complex.exp (((-(freq n * ψ) : ℝ) : ℂ) * Complex.I)) 1
    (fun n => by rw [Complex.norm_exp_ofReal_mul_I]) a
  have h' := norm_mult_le (fun n => Complex.exp (((-(freq n * (-ψ)) : ℝ) : ℂ) * Complex.I)) 1
    (fun n => by rw [Complex.norm_exp_ofReal_mul_I]) (rot ψ a)
  have e : mult (fun n => Complex.exp (((-(freq n * (-ψ)) : ℝ) : ℂ) * Complex.I)) 1
      (fun n => by rw [Complex.norm_exp_ofReal_mul_I]) (rot ψ a) = a := by
    ext n
    rw [mult_apply, rot_apply, ← mul_assoc, ← Complex.exp_add]
    have : ((-(freq n * (-ψ)) : ℝ) : ℂ) * Complex.I + ((-(freq n * ψ) : ℝ) : ℂ) * Complex.I = 0 := by
      push_cast; ring
    rw [this, Complex.exp_zero, one_mul]
  rw [e] at h'
  rw [one_mul] at h h'
  exact le_antisymm h h'

/-- Rotation by `0` is the identity. -/
lemma rot_zero : rot 0 = ContinuousLinearMap.id ℂ L2 := by
  ext a n
  simp [rot_apply]

/-- Rotations compose additively. -/
lemma rot_add (ψ ψ' : ℝ) : rot (ψ + ψ') = (rot ψ).comp (rot ψ') := by
  ext a n
  simp only [ContinuousLinearMap.comp_apply, rot_apply]
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast; ring

/-- Rotation multiplies the `n`-th Fourier coefficient by `e^{-i (n+1) ψ}`, at every level. -/
lemma coeff_rot (s ψ : ℝ) (a : L2) (n : ℕ) :
    coeff s (rot ψ a) n = Complex.exp (((-(freq n * ψ)) : ℝ) * Complex.I) * coeff s a n := by
  simp only [coeff, rot_apply]
  ring

/-! ## Vector spaces `H^s_d` -/

/-- `H^s_d` [LP, (2.3), App. A]: one `L2` component per frequency class. Component `k` holds
`√λᵏ` times the normalised coefficients of `uᵏ` (see `Hd.coeff`). -/
abbrev Hd (P : Params) := PiLp 2 (fun _ : Idx P.d => L2)

/-- The Fourier coefficient `(uᵏ)^_{n+1}` of `u : Hd P` read at level `s`. -/
def Hd.coeff (P : Params) (s : ℝ) (u : Hd P) (k : Idx P.d) (n : ℕ) : ℂ :=
  ((Real.sqrt (P.lam k))⁻¹ : ℝ) * Kuramoto.coeff s (WithLp.ofLp u k) n

end Kuramoto
