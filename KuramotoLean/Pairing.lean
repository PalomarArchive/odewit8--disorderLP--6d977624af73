module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import KuramotoLean.Spaces

/-!
# The λ-weighted duality pairing as the inner product of `Hd`

For `u F : Hd P`, reading `u` at level `-s` and `F` at level `s`, the pairing
`⟨u, F⟩_d = ∑ₖ λᵏ ⟨uᵏ, Fᵏ⟩` of [LP, §3] (computed on the Fourier side) equals the real inner
product of `Hd P`. (Up to the constant `4π` from Parseval, which is absorbed in our normalisation.)
Hence the `λ`-weighted `H^{-s}`–`H^s` duality is just the inner product of `Hd`, and the
Cauchy–Schwarz inequality gives the duality bound.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate RealInnerProductSpace

namespace Kuramoto

/-- Pointwise product of the coefficients at levels `-s` and `s`: the weights cancel,
`λᵏ * conj (û_n) * F̂_n = conj (u k n) * F k n`. -/
lemma lam_mul_conj_coeff (P : Params) (s : ℝ) (u F : Hd P) (k : Idx P.d) (n : ℕ) :
    (P.lam k : ℂ) * (conj (Hd.coeff P (-s) u k n) * Hd.coeff P s F k n) =
      conj (WithLp.ofLp u k n) * WithLp.ofLp F k n := by
  have hf := freq_pos n
  have hl := P.lam_pos k
  have hsq : ((Real.sqrt (P.lam k) : ℝ) : ℂ) ^ 2 = (P.lam k : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hl.le]
  have hsq0 : ((Real.sqrt (P.lam k) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 hl).ne'
  have hp : freq n ^ (- -s) * freq n ^ (-s) = 1 := by
    rw [← Real.rpow_add hf]; simp
  have hpc : ((freq n ^ (- -s) : ℝ) : ℂ) * ((freq n ^ (-s) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, hp]; simp
  rw [neg_neg] at hpc
  simp only [Hd.coeff, coeff, neg_neg, map_mul, Complex.conj_ofReal]
  push_cast
  rw [← hsq]
  field_simp
  linear_combination (conj (WithLp.ofLp u k n) * WithLp.ofLp F k n *
    1) * hpc

/-- **Pairing identity.** The real inner product of `Hd P` is the `λ`-weighted pairing
`∑ₖ λᵏ ⟨uᵏ, Fᵏ⟩` of [LP, §3], computed on the Fourier side with `u` read at level `-s` and `F` at
level `s` (up to the Parseval constant `4π`). -/
theorem inner_Hd_eq_pairing (P : Params) (s : ℝ) (u F : Hd P) :
    inner ℝ u F = ∑ k, P.lam k *
      ∑' n, (conj (Hd.coeff P (-s) u k n) * Hd.coeff P s F k n).re := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [lp.inner_eq_tsum, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [← Complex.re_ofReal_mul, lam_mul_conj_coeff, Complex.inner]
  simp [mul_comm]

/-- Cauchy–Schwarz for the weighted pairing. -/
theorem abs_pairing_le (P : Params) (s : ℝ) (u F : Hd P) :
    |∑ k, P.lam k * ∑' n, (conj (Hd.coeff P (-s) u k n) * Hd.coeff P s F k n).re| ≤
      ‖u‖ * ‖F‖ := by
  rw [← inner_Hd_eq_pairing P s u F]
  exact abs_real_inner_le_norm u F

end Kuramoto
