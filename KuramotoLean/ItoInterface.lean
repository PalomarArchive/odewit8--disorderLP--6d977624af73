module

public import KuramotoLean.Particles
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The martingale problem for the particle system (block D2, `ItoInterface`)

Luçon–Poquet, arXiv:1505.00497, Prop. 3.1 (`prop:SPDE_weak`) and `eq:ZNF`.
Mathlib has Brownian motion but no Itô integral, so the stochastic facts are stated as fields
of a structure and everything else is proved around them.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Kuramoto
namespace Ito

/-! ## Partial derivatives and test functions -/

/-- Time derivative `∂_s g_s(θ)`. -/
def dt (g : ℝ → ℝ → ℝ) (s θ : ℝ) : ℝ := _root_.deriv (fun u => g u θ) s

/-- Angular _root_.derivative `∂_θ g_s(θ)`. -/
def dθ (g : ℝ → ℝ → ℝ) (s θ : ℝ) : ℝ := _root_.deriv (g s) θ

/-- Second angular _root_.derivative `∂²_θ g_s(θ)`. -/
def dθθ (g : ℝ → ℝ → ℝ) (s θ : ℝ) : ℝ := _root_.deriv (_root_.deriv (g s)) θ

/-- Admissible scalar test function: `g(t, θ)` jointly `C²` (which implies `C^{1,2}`),
`2π`-periodic in `θ`, with bounded `∂_θ g`. This is the scalar version of the test functions
of [LP, Prop. 3.1] (`prop:SPDE_weak`); the zero-mean condition is not needed for the
martingale problem. -/
def IsTest (g : ℝ → ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 (Function.uncurry g) ∧ (∀ t θ, g t (θ + 2 * Real.pi) = g t θ) ∧
    ∃ C : ℝ, ∀ t θ, |dθ g t θ| ≤ C

/-- Admissible vector test function `F_t = (F_t^k)_k`: every component is admissible. -/
def IsTestVec {d : ℕ} (F : ℝ → Idx d → ℝ → ℝ) : Prop :=
  ∀ k, IsTest (fun t θ => F t k θ)

lemma hasDerivAt_snd {v : ℝ × ℝ → ℝ} (hv : Differentiable ℝ v) (s θ : ℝ) :
    HasDerivAt (fun θ' => v (s, θ')) (fderiv ℝ v (s, θ) (0, 1)) θ :=
  (hv (s, θ)).hasFDerivAt.comp_hasDerivAt θ ((hasDerivAt_const θ s).prodMk (hasDerivAt_id' θ))

lemma hasDerivAt_fst {v : ℝ × ℝ → ℝ} (hv : Differentiable ℝ v) (s θ : ℝ) :
    HasDerivAt (fun s' => v (s', θ)) (fderiv ℝ v (s, θ) (1, 0)) s :=
  (hv (s, θ)).hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id' s).prodMk (hasDerivAt_const s θ))

section regularity

variable {g : ℝ → ℝ → ℝ} (hg : ContDiff ℝ 2 (Function.uncurry g))
include hg

lemma dθ_eq (s θ : ℝ) : dθ g s θ = fderiv ℝ (Function.uncurry g) (s, θ) (0, 1) :=
  (hasDerivAt_snd (hg.differentiable (by norm_num)) s θ).deriv

lemma dt_eq (s θ : ℝ) : dt g s θ = fderiv ℝ (Function.uncurry g) (s, θ) (1, 0) :=
  (hasDerivAt_fst (hg.differentiable (by norm_num)) s θ).deriv

lemma continuous_dθ : Continuous (Function.uncurry (dθ g)) := by
  have : Function.uncurry (dθ g) =
      fun p => fderiv ℝ (Function.uncurry g) p (0, 1) := by
    funext p; exact dθ_eq hg p.1 p.2
  rw [this]
  exact (hg.continuous_fderiv (by norm_num)).clm_apply continuous_const

lemma continuous_dt : Continuous (Function.uncurry (dt g)) := by
  have : Function.uncurry (dt g) =
      fun p => fderiv ℝ (Function.uncurry g) p (1, 0) := by
    funext p; exact dt_eq hg p.1 p.2
  rw [this]
  exact (hg.continuous_fderiv (by norm_num)).clm_apply continuous_const

lemma continuous_dθθ : Continuous (Function.uncurry (dθθ g)) := by
  set v : ℝ × ℝ → ℝ := fun p => fderiv ℝ (Function.uncurry g) p (0, 1) with hv
  have hv1 : ContDiff ℝ 1 v :=
    (hg.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have h1 : ∀ s, _root_.deriv (g s) = fun θ => v (s, θ) := fun s => by
    funext θ; exact dθ_eq hg s θ
  have : Function.uncurry (dθθ g) = fun p => fderiv ℝ v p (0, 1) := by
    funext p
    change _root_.deriv (_root_.deriv (g p.1)) p.2 = _
    rw [h1]
    exact (hasDerivAt_snd (hv1.differentiable (by norm_num)) p.1 p.2).deriv
  rw [this]
  exact (hv1.continuous_fderiv (by norm_num)).clm_apply continuous_const

end regularity

section regularity2

variable {g : ℝ → ℝ → ℝ} (hg : ContDiff ℝ 2 (Function.uncurry g))
include hg

lemma hasDerivAt_g_θ (s θ : ℝ) : HasDerivAt (g s) (dθ g s θ) θ := by
  rw [dθ_eq hg]
  exact hasDerivAt_snd (hg.differentiable (by norm_num)) s θ

lemma hasDerivAt_g_t (s θ : ℝ) : HasDerivAt (fun u => g u θ) (dt g s θ) s := by
  rw [dt_eq hg]
  exact hasDerivAt_fst (hg.differentiable (by norm_num)) s θ

lemma hasDerivAt_dθ (s θ : ℝ) : HasDerivAt (dθ g s) (dθθ g s θ) θ := by
  set v : ℝ × ℝ → ℝ := fun p => fderiv ℝ (Function.uncurry g) p (0, 1) with hv
  have hv1 : ContDiff ℝ 1 v :=
    (hg.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have h1 : dθ g s = fun θ => v (s, θ) := by
    funext θ; exact dθ_eq hg s θ
  have h2 : dθθ g s θ = fderiv ℝ v (s, θ) (0, 1) := by
    change _root_.deriv (_root_.deriv (g s)) θ = _
    have : _root_.deriv (g s) = dθ g s := rfl
    rw [this, h1]
    exact (hasDerivAt_snd (hv1.differentiable (by norm_num)) s θ).deriv
  rw [h1, h2]
  exact hasDerivAt_snd (hv1.differentiable (by norm_num)) s θ

end regularity2

/-! ## Linear combinations of test functions -/

/-- The linear combination `a g + b g'` of two scalar test functions. -/
def comb (a b : ℝ) (g g' : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ := fun t θ => a * g t θ + b * g' t θ

section comb

variable {g g' : ℝ → ℝ → ℝ} (hg : ContDiff ℝ 2 (Function.uncurry g))
  (hg' : ContDiff ℝ 2 (Function.uncurry g')) (a b : ℝ)
include hg hg'

lemma contDiff_comb : ContDiff ℝ 2 (Function.uncurry (comb a b g g')) :=
  (contDiff_const.mul hg).add (contDiff_const.mul hg')

lemma dt_comb (s θ : ℝ) : dt (comb a b g g') s θ = a * dt g s θ + b * dt g' s θ :=
  (((hasDerivAt_g_t hg s θ).const_mul a).add ((hasDerivAt_g_t hg' s θ).const_mul b)).deriv

lemma dθ_comb (s θ : ℝ) : dθ (comb a b g g') s θ = a * dθ g s θ + b * dθ g' s θ :=
  (((hasDerivAt_g_θ hg s θ).const_mul a).add ((hasDerivAt_g_θ hg' s θ).const_mul b)).deriv

lemma dθθ_comb (s θ : ℝ) :
    dθθ (comb a b g g') s θ = a * dθθ g s θ + b * dθθ g' s θ := by
  have h1 : _root_.deriv (comb a b g g' s) = fun θ => a * dθ g s θ + b * dθ g' s θ := by
    funext θ; exact dθ_comb hg hg' a b s θ
  change _root_.deriv (_root_.deriv (comb a b g g' s)) θ = _
  rw [h1]
  exact (((hasDerivAt_dθ hg s θ).const_mul a).add ((hasDerivAt_dθ hg' s θ).const_mul b)).deriv

end comb

/-! ## Pathwise martingale part and bracket -/

variable (P : Params) (δ : ℝ) (w : ℕ → Idx P.d) (N : ℕ)

/-- The integrand `(∂_s g + ½ ∂²_θ g + drift_j ∂_θ g)(s, x_j(s))` of the single-particle
Itô formula along the path `x` (`s ≥ 0`, extended to `ℝ` by `toNNReal`). -/
def genInt (g : ℝ → ℝ → ℝ) (x : ℝ≥0 → Fin N → ℝ) (j : Fin N) (s : ℝ) : ℝ :=
  dt g s (x s.toNNReal j) + 1 / 2 * dθθ g s (x s.toNNReal j) +
    drift P δ w N (x s.toNNReal) j * dθ g s (x s.toNNReal j)

/-- Pathwise martingale part of a single particle along the path `x`:
`g_t(x_j(t)) - g_0(x_j(0)) - ∫₀ᵗ (∂_s g + ½ ∂²_θ g + drift_j ∂_θ g)(s, x_j(s)) ds`.
By Itô's formula this is `∫₀ᵗ ∂_θ g_s(φ_j(s)) dB_j(s)` ([LP, proof of Prop. 3.1]). -/
def partMart (g : ℝ → ℝ → ℝ) (x : ℝ≥0 → Fin N → ℝ) (j : Fin N) (t : ℝ≥0) : ℝ :=
  g t (x t j) - g 0 (x 0 j) - ∫ s in (0 : ℝ)..t, genInt P δ w N g x j s

/-- The martingale part `M^F_t` of [LP, `eq:ZNF`], defined pathwise:
`∑_i (λ^i / N^i) ∑_{j in class i} partMart (F^i) x j t`. -/
def martPath (F : ℝ → Idx P.d → ℝ → ℝ) (x : ℝ≥0 → Fin N → ℝ) (t : ℝ≥0) : ℝ :=
  ∑ k : Idx P.d, P.lam k / classCount P w N k *
    ∑ j ∈ Finset.univ.filter (fun j : Fin N => w j = k),
      partMart P δ w N (fun s θ => F s k θ) x j t

/-- The bracket `A^F_t = ∑_i (λ^i/N^i)² ∑_{j in class i} ∫₀ᵗ (∂_θ F^i_s(x_j(s)))² ds`
(the quadratic variation of `M^F`, from [LP, `eq:ZNF`]). -/
def brPath (F : ℝ → Idx P.d → ℝ → ℝ) (x : ℝ≥0 → Fin N → ℝ) (t : ℝ≥0) : ℝ :=
  ∑ k : Idx P.d, (P.lam k / classCount P w N k) ^ 2 *
    ∑ j ∈ Finset.univ.filter (fun j : Fin N => w j = k),
      ∫ s in (0 : ℝ)..t, (dθ (fun s θ => F s k θ) s (x s.toNNReal j)) ^ 2

/-! ## Elementary properties of the pathwise definitions -/

section pathwise

variable {P δ w N}

lemma continuous_genInt {g : ℝ → ℝ → ℝ} (hg : ContDiff ℝ 2 (Function.uncurry g))
    {x : ℝ≥0 → Fin N → ℝ} (hx : Continuous x) (j : Fin N) :
    Continuous (genInt P δ w N g x j) := by
  have hxs : Continuous fun s : ℝ => x s.toNNReal := hx.comp continuous_real_toNNReal
  have hxj : Continuous fun s : ℝ => x s.toNNReal j := (continuous_apply j).comp hxs
  have hdr : Continuous fun s : ℝ => drift P δ w N (x s.toNNReal) j :=
    (continuous_apply j).comp ((drift_lipschitz P δ w N).continuous.comp hxs)
  unfold genInt
  exact (((continuous_dt hg).comp (continuous_id.prodMk hxj)).add
    (continuous_const.mul ((continuous_dθθ hg).comp (continuous_id.prodMk hxj)))).add
    (hdr.mul ((continuous_dθ hg).comp (continuous_id.prodMk hxj)))

/-- `M_0 = 0` for a single particle. -/
lemma partMart_zero (g : ℝ → ℝ → ℝ) (x : ℝ≥0 → Fin N → ℝ) (j : Fin N) :
    partMart P δ w N g x j 0 = 0 := by
  simp [partMart]

/-- `M^F_0 = 0` ([LP, `eq:ZNF`]). -/
lemma martPath_zero (F : ℝ → Idx P.d → ℝ → ℝ) (x : ℝ≥0 → Fin N → ℝ) :
    martPath P δ w N F x 0 = 0 := by
  simp [martPath, partMart_zero]

/-- `A^F_0 = 0`. -/
lemma brPath_zero (F : ℝ → Idx P.d → ℝ → ℝ) (x : ℝ≥0 → Fin N → ℝ) :
    brPath P w N F x 0 = 0 := by
  simp [brPath]

/-- The single-particle martingale part has continuous paths when `x` does. -/
lemma continuous_partMart {g : ℝ → ℝ → ℝ} (hg : ContDiff ℝ 2 (Function.uncurry g))
    {x : ℝ≥0 → Fin N → ℝ} (hx : Continuous x) (j : Fin N) :
    Continuous (partMart P δ w N g x j) := by
  unfold partMart
  have h1 : Continuous fun t : ℝ≥0 => g t (x t j) :=
    hg.continuous.comp (NNReal.continuous_coe.prodMk ((continuous_apply j).comp hx))
  have h2 : Continuous fun t : ℝ≥0 => ∫ s in (0 : ℝ)..t, genInt P δ w N g x j s :=
    (intervalIntegral.continuous_primitive
      (fun a b => (continuous_genInt hg hx j).intervalIntegrable a b) 0).comp
      NNReal.continuous_coe
  exact (h1.sub continuous_const).sub h2

/-- `M^F` has continuous paths when `x` does and `F` is admissible (path regularity in
`ItoInterface.mart`). -/
lemma continuous_martPath {F : ℝ → Idx P.d → ℝ → ℝ}
    (hF : ∀ k, ContDiff ℝ 2 (Function.uncurry fun t θ => F t k θ))
    {x : ℝ≥0 → Fin N → ℝ} (hx : Continuous x) :
    Continuous (martPath P δ w N F x) := by
  unfold martPath
  exact continuous_finsetSum _ fun k _ => continuous_const.mul
    (continuous_finsetSum _ fun j _ => continuous_partMart (hF k) hx j)

/-- Linearity of the single-particle martingale part in the test function. -/
lemma partMart_comb {g g' : ℝ → ℝ → ℝ} (hg : ContDiff ℝ 2 (Function.uncurry g))
    (hg' : ContDiff ℝ 2 (Function.uncurry g')) (a b : ℝ)
    {x : ℝ≥0 → Fin N → ℝ} (hx : Continuous x) (j : Fin N) (t : ℝ≥0) :
    partMart P δ w N (comb a b g g') x j t =
      a * partMart P δ w N g x j t + b * partMart P δ w N g' x j t := by
  have hgi : genInt P δ w N (comb a b g g') x j =
      fun s => a * genInt P δ w N g x j s + b * genInt P δ w N g' x j s := by
    funext s
    unfold genInt
    rw [dt_comb hg hg', dθ_comb hg hg', dθθ_comb hg hg']
    ring
  have i1 := (continuous_genInt (P := P) (δ := δ) (w := w) hg hx j).intervalIntegrable (μ := volume) 0 (t : ℝ)
  have i2 := (continuous_genInt (P := P) (δ := δ) (w := w) hg' hx j).intervalIntegrable (μ := volume) 0 (t : ℝ)
  unfold partMart
  rw [hgi, intervalIntegral.integral_add (i1.const_mul a) (i2.const_mul b),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  simp only [comb]
  ring

/-- **`M^F` is linear in `F`.** For admissible `F, G` and reals `a, b`, along a continuous
path, `M^{aF+bG} = a M^F + b M^G`. -/
theorem martPath_comb {F G : ℝ → Idx P.d → ℝ → ℝ}
    (hF : ∀ k, ContDiff ℝ 2 (Function.uncurry fun t θ => F t k θ))
    (hG : ∀ k, ContDiff ℝ 2 (Function.uncurry fun t θ => G t k θ)) (a b : ℝ)
    {x : ℝ≥0 → Fin N → ℝ} (hx : Continuous x) (t : ℝ≥0) :
    martPath P δ w N (fun s k θ => a * F s k θ + b * G s k θ) x t =
      a * martPath P δ w N F x t + b * martPath P δ w N G x t := by
  unfold martPath
  have h : ∀ k j, partMart P δ w N (fun s θ => a * F s k θ + b * G s k θ) x j t =
      a * partMart P δ w N (fun s θ => F s k θ) x j t +
        b * partMart P δ w N (fun s θ => G s k θ) x j t := fun k j =>
    partMart_comb (hF k) (hG k) a b hx j t
  simp only [h]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

lemma brPath_nonneg (F : ℝ → Idx P.d → ℝ → ℝ) (x : ℝ≥0 → Fin N → ℝ) (t : ℝ≥0) :
    0 ≤ brPath P w N F x t := by
  unfold brPath
  refine Finset.sum_nonneg fun k _ => mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun j _ => ?_)
  exact intervalIntegral.integral_nonneg t.2 (fun s _ => sq_nonneg _)

/-- **Bracket bound.** If `|∂_θ F^k| ≤ C` for all `k`, then
`A^F_t ≤ t · (∑_k (λ^k)²/N^k) · C²` ([LP, `eq:ZNF`]; item (i) of the route D5'). -/
theorem brPath_le (F : ℝ → Idx P.d → ℝ → ℝ) (x : ℝ≥0 → Fin N → ℝ) {C : ℝ}
    (hC : ∀ s k θ, |dθ (fun s θ => F s k θ) s θ| ≤ C) (t : ℝ≥0) :
    brPath P w N F x t ≤ t * (∑ k : Idx P.d, P.lam k ^ 2 / classCount P w N k) * C ^ 2 := by
  unfold brPath
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ => ?_
  have hint : ∀ j ∈ Finset.univ.filter (fun j : Fin N => w j = k),
      ∫ s in (0 : ℝ)..t, (dθ (fun s θ => F s k θ) s (x s.toNNReal j)) ^ 2 ≤ C ^ 2 * t := by
    intro j _
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t)
      (f := fun s => (dθ (fun s θ => F s k θ) s (x s.toNNReal j)) ^ 2) (C := C ^ 2)
      (fun s _ => by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hC _ _ _) 2)
    simpa [abs_of_nonneg t.2] using (le_abs_self _).trans this
  have hsum := (Finset.sum_le_sum hint).trans_eq (by
    rw [Finset.sum_const, card_filter_fin_eq_classCount, nsmul_eq_mul])
  by_cases h0 : classCount P w N k = 0
  · have : (Finset.univ.filter (fun j : Fin N => w j = k)) = ∅ := by
      rw [← Finset.card_eq_zero, card_filter_fin_eq_classCount, h0]
    simp [this, h0]
  · have hpos : (0 : ℝ) < classCount P w N k := by exact_mod_cast Nat.pos_of_ne_zero h0
    calc (P.lam k / classCount P w N k) ^ 2 *
          ∑ j ∈ Finset.univ.filter (fun j : Fin N => w j = k),
            ∫ s in (0 : ℝ)..t, (dθ (fun s θ => F s k θ) s (x s.toNNReal j)) ^ 2
        ≤ (P.lam k / classCount P w N k) ^ 2 * (classCount P w N k * (C ^ 2 * t)) := by
          gcongr
      _ = t * (P.lam k ^ 2 / classCount P w N k) * C ^ 2 := by
          field_simp

end pathwise

/-! ## Fourier test functions (item (i) of the route D5') -/

section fourier

variable {P}

/-- The test function `F^k_t(θ) = cos(n θ)` (same for all classes `k`, time-independent). -/
def fourierCos (n : ℕ) : ℝ → Idx P.d → ℝ → ℝ := fun _ _ θ => Real.cos (n * θ)

/-- The test function `F^k_t(θ) = sin(n θ)`. -/
def fourierSin (n : ℕ) : ℝ → Idx P.d → ℝ → ℝ := fun _ _ θ => Real.sin (n * θ)

lemma dθ_cos (n : ℕ) (s θ : ℝ) :
    dθ (fun _ θ => Real.cos (n * θ)) s θ = -(n * Real.sin (n * θ)) := by
  have h : HasDerivAt (fun θ : ℝ => Real.cos (n * θ)) (-Real.sin (n * θ) * (n * 1)) θ :=
    (((hasDerivAt_id' θ).const_mul (n : ℝ))).cos
  change _root_.deriv (fun θ : ℝ => Real.cos (n * θ)) θ = _
  rw [h.deriv]; ring

lemma dθ_sin (n : ℕ) (s θ : ℝ) :
    dθ (fun _ θ => Real.sin (n * θ)) s θ = n * Real.cos (n * θ) := by
  have h : HasDerivAt (fun θ : ℝ => Real.sin (n * θ)) (Real.cos (n * θ) * (n * 1)) θ :=
    (((hasDerivAt_id' θ).const_mul (n : ℝ))).sin
  change _root_.deriv (fun θ : ℝ => Real.sin (n * θ)) θ = _
  rw [h.deriv]; ring

/-- `sup |∂_θ cos(nθ)| ≤ n`. -/
lemma abs_dθ_fourierCos_le (n : ℕ) (s : ℝ) (k : Idx P.d) (θ : ℝ) :
    |dθ (fun s θ => fourierCos (P := P) n s k θ) s θ| ≤ n := by
  change |dθ (fun _ θ => Real.cos (n * θ)) s θ| ≤ n
  rw [dθ_cos, abs_neg, abs_mul, Nat.abs_cast]
  exact mul_le_of_le_one_right (Nat.cast_nonneg n) (Real.abs_sin_le_one _)

/-- `sup |∂_θ sin(nθ)| ≤ n`. -/
lemma abs_dθ_fourierSin_le (n : ℕ) (s : ℝ) (k : Idx P.d) (θ : ℝ) :
    |dθ (fun s θ => fourierSin (P := P) n s k θ) s θ| ≤ n := by
  change |dθ (fun _ θ => Real.sin (n * θ)) s θ| ≤ n
  rw [dθ_sin, abs_mul, Nat.abs_cast]
  exact mul_le_of_le_one_right (Nat.cast_nonneg n) (Real.abs_cos_le_one _)

lemma isTestVec_fourierCos (n : ℕ) : IsTestVec (fourierCos (P := P) n) := fun k =>
  ⟨(Real.contDiff_cos.comp (contDiff_const.mul contDiff_snd) : ContDiff ℝ 2
      fun p : ℝ × ℝ => Real.cos (n * p.2)),
    fun t θ => by
      show Real.cos (n * (θ + 2 * Real.pi)) = Real.cos (n * θ)
      rw [show (n : ℝ) * (θ + 2 * Real.pi) = n * θ + n * (2 * Real.pi) by ring,
        Real.cos_add_nat_mul_two_pi],
    ⟨n, fun s θ => abs_dθ_fourierCos_le n s k θ⟩⟩

lemma isTestVec_fourierSin (n : ℕ) : IsTestVec (fourierSin (P := P) n) := fun k =>
  ⟨(Real.contDiff_sin.comp (contDiff_const.mul contDiff_snd) : ContDiff ℝ 2
      fun p : ℝ × ℝ => Real.sin (n * p.2)),
    fun t θ => by
      show Real.sin (n * (θ + 2 * Real.pi)) = Real.sin (n * θ)
      rw [show (n : ℝ) * (θ + 2 * Real.pi) = n * θ + n * (2 * Real.pi) by ring,
        Real.sin_add_nat_mul_two_pi],
    ⟨n, fun s θ => abs_dθ_fourierSin_le n s k θ⟩⟩

variable {δ} {w} {N}

/-- **Item (i) of the route D5'** (cosine): the bracket of `M^{cos(n·)}` is at most
`n² t ∑_k (λ^k)²/N^k`. -/
theorem brPath_fourierCos_le (n : ℕ) (x : ℝ≥0 → Fin N → ℝ) (t : ℝ≥0) :
    brPath P w N (fourierCos n) x t ≤
      n ^ 2 * (t * ∑ k : Idx P.d, P.lam k ^ 2 / classCount P w N k) := by
  have := brPath_le (P := P) (w := w) (N := N) (fourierCos n) x (C := n)
    (fun s k θ => abs_dθ_fourierCos_le n s k θ) t
  linarith

/-- **Item (i) of the route D5'** (sine). -/
theorem brPath_fourierSin_le (n : ℕ) (x : ℝ≥0 → Fin N → ℝ) (t : ℝ≥0) :
    brPath P w N (fourierSin n) x t ≤
      n ^ 2 * (t * ∑ k : Idx P.d, P.lam k ^ 2 / classCount P w N k) := by
  have := brPath_le (P := P) (w := w) (N := N) (fourierSin n) x (C := n)
    (fun s k θ => abs_dθ_fourierSin_le n s k θ) t
  linarith

end fourier

/-! ## Fibre-wise rewriting of the class sums -/

section sums

variable {P δ w N}

/-- The weight `λ^{w j} / N^{w j}` of rotator `j`. -/
def wt (P : Params) (w : ℕ → Idx P.d) (N : ℕ) (j : Fin N) : ℝ :=
  P.lam (w j) / classCount P w N (w j)

lemma classSum_eq {M : Type*} [AddCommMonoid M] (f : Idx P.d → Fin N → M) :
    ∑ k : Idx P.d, ∑ j ∈ Finset.univ.filter (fun j : Fin N => w j = k), f k j =
      ∑ j : Fin N, f (w j) j := by
  rw [← Finset.sum_fiberwise Finset.univ (fun j : Fin N => w j) (fun j => f (w j) j)]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j hj => ?_
  obtain rfl := (Finset.mem_filter.mp hj).2
  rfl

/-- `M^F = ∑_j (λ^{w j}/N^{w j}) ∫ ∂_θ F^{w j}(φ_j) dB_j`: the class sums as a sum over rotators. -/
lemma martPath_eq_sum (F : ℝ → Idx P.d → ℝ → ℝ) (x : ℝ≥0 → Fin N → ℝ) (t : ℝ≥0) :
    martPath P δ w N F x t =
      ∑ j : Fin N, wt P w N j * partMart P δ w N (fun s θ => F s (w j) θ) x j t := by
  unfold martPath
  simp_rw [Finset.mul_sum]
  exact classSum_eq (fun k j => P.lam k / classCount P w N k *
    partMart P δ w N (fun s θ => F s k θ) x j t)

/-- The bracket as a sum over rotators. -/
lemma brPath_eq_sum (F : ℝ → Idx P.d → ℝ → ℝ) (x : ℝ≥0 → Fin N → ℝ) (t : ℝ≥0) :
    brPath P w N F x t = ∑ j : Fin N, wt P w N j ^ 2 *
      ∫ s in (0 : ℝ)..t, (dθ (fun s θ => F s (w j) θ) s (x s.toNNReal j)) ^ 2 := by
  unfold brPath
  simp_rw [Finset.mul_sum]
  exact classSum_eq (fun k j => (P.lam k / classCount P w N k) ^ 2 *
    ∫ s in (0 : ℝ)..t, (dθ (fun s θ => F s k θ) s (x s.toNNReal j)) ^ 2)

end sums

/-! ## Martingales: finite sums -/

section martingale

variable {Ω ι : Type*} [Preorder ι] {m : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ι m}

/-- Finite sums of martingales are martingales. -/
lemma martingale_finsetSum {κ : Type*} (s : Finset κ) (f : κ → ι → Ω → ℝ)
    (h : ∀ i ∈ s, Martingale (f i) ℱ μ) :
    Martingale (fun t ω => ∑ i ∈ s, f i t ω) ℱ μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact (martingale_zero ℝ ℱ μ : Martingale (0 : ι → Ω → ℝ) ℱ μ)
  | insert a s ha ih =>
    have h1 := (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    have e : (fun t ω => ∑ i ∈ insert a s, f i t ω) =
        f a + fun t ω => ∑ i ∈ s, f i t ω := by
      funext t ω; simp [Finset.sum_insert ha]
    rw [e]; exact h1

/-- Constant multiples of martingales are martingales (pointwise form). -/
lemma martingale_const_mul (c : ℝ) {f : ι → Ω → ℝ} (hf : Martingale f ℱ μ) :
    Martingale (fun t ω => c * f t ω) ℱ μ := hf.smul c

end martingale

/-! ## An abstract exponential tail bound -/

section tail

variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- One-sided Chernoff bound from the exponential supermartingale inequality
`𝔼 exp(α X - α²/2 Y) ≤ 1`, for `α = s x / v`, `s = ±1`, and `Y ≤ v`. -/
lemma tail_aux {X Y : Ω → ℝ} {v x : ℝ} (hv : 0 < v) (hx : 0 ≤ x) (s : ℝ) (hs : s ^ 2 = 1)
    (hint : Integrable (fun ω => Real.exp (s * x / v * X ω - (s * x / v) ^ 2 / 2 * Y ω)) μ)
    (hE : ∫ ω, Real.exp (s * x / v * X ω - (s * x / v) ^ 2 / 2 * Y ω) ∂μ ≤ 1)
    (hY : ∀ ω, Y ω ≤ v) :
    μ.real {ω | x ≤ s * X ω} ≤ Real.exp (-(x ^ 2 / (2 * v))) := by
  set Z : Ω → ℝ := fun ω => Real.exp (s * x / v * X ω - (s * x / v) ^ 2 / 2 * Y ω) with hZ
  have hα2 : (s * x / v) ^ 2 = x ^ 2 / v ^ 2 := by
    rw [div_pow, mul_pow, hs, one_mul]
  have hsub : {ω | x ≤ s * X ω} ⊆ {ω | Real.exp (x ^ 2 / (2 * v)) ≤ Z ω} := by
    intro ω hω
    simp only [mem_ofPred_eq] at hω ⊢
    rw [hZ]
    refine Real.exp_le_exp.mpr ?_
    have h1 : x ^ 2 / v ≤ s * x / v * X ω := by
      have : s * x / v * X ω = x / v * (s * X ω) := by ring
      rw [this, show x ^ 2 / v = x / v * x by ring]
      exact mul_le_mul_of_nonneg_left hω (div_nonneg hx hv.le)
    have h2 : (s * x / v) ^ 2 / 2 * Y ω ≤ x ^ 2 / (2 * v) := by
      calc (s * x / v) ^ 2 / 2 * Y ω ≤ (s * x / v) ^ 2 / 2 * v :=
            mul_le_mul_of_nonneg_left (hY ω) (by positivity)
        _ = x ^ 2 / (2 * v) := by rw [hα2]; field_simp
    have h3 : x ^ 2 / v - x ^ 2 / (2 * v) = x ^ 2 / (2 * v) := by field_simp; ring
    linarith
  have hmk := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun ω => (Real.exp_pos _).le) hint (Real.exp (x ^ 2 / (2 * v)))
  have hpos := Real.exp_pos (x ^ 2 / (2 * v))
  calc μ.real {ω | x ≤ s * X ω} ≤ μ.real {ω | Real.exp (x ^ 2 / (2 * v)) ≤ Z ω} :=
        measureReal_mono hsub
    _ ≤ Real.exp (-(x ^ 2 / (2 * v))) := by
        have h1 := hmk.trans hE
        rw [Real.exp_neg, ← one_div, le_div_iff₀ hpos]
        linarith

end tail

/-! ## The interface -/

section interface

variable {P δ w N} {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The single-particle martingale part `m^g_j(t, ω)` along the trajectory of `S`. -/
def partProc (S : ParticleSystem P δ w N μ) (g : ℝ → ℝ → ℝ) (j : Fin N) (t : ℝ≥0) (ω : Ω) : ℝ :=
  partMart P δ w N g (fun s => S.φ s ω) j t

/-- The martingale part `M^F_{N,t}(ω)` of [LP, `eq:ZNF`] along the trajectory of `S`. -/
def Mproc (S : ParticleSystem P δ w N μ) (F : ℝ → Idx P.d → ℝ → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  martPath P δ w N F (fun s => S.φ s ω) t

/-- The bracket `A^F_{N,t}(ω)` of `M^F_N` along the trajectory of `S`. -/
def Aproc (S : ParticleSystem P δ w N μ) (F : ℝ → Idx P.d → ℝ → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  brPath P w N F (fun s => S.φ s ω) t

/-- The candidate martingale `m^g_j m^{g'}_{j'} - 𝟙_{j=j'} ∫₀ᵗ ∂_θ g_s ∂_θ g'_s (φ_j(s)) ds`
(cross-variation of two single-particle martingale parts: independent Brownian motions have
zero covariation, and `d⟨B_j⟩ = dt`). -/
def covProc (S : ParticleSystem P δ w N μ) (g g' : ℝ → ℝ → ℝ) (j j' : Fin N) (t : ℝ≥0) (ω : Ω) :
    ℝ :=
  partProc S g j t ω * partProc S g' j' t ω -
    if j = j' then ∫ s in (0 : ℝ)..t, dθ g s (S.φ s.toNNReal ω j) * dθ g' s (S.φ s.toNNReal ω j)
    else 0

/-- **The martingale problem for the particle system** ([LP, Prop. 3.1] `prop:SPDE_weak` with
`eq:ZNF`, via Itô's formula applied to `F^i_t(φ_j(t))`).

Mathlib has no Itô integral, so the stochastic input is isolated here. The data are a filtration
`ℱ` to which the Brownian motions `B_j` and the angles `φ_j` are adapted and such that the
increments `B_j(t) - B_j(s)` are independent of `ℱ_s`; and three fields, stated for every
admissible test function, in terms of the pathwise objects `partMart`, `martPath`, `brPath`:

* `partMart_mart`: `m^g_j = ∫ ∂_θ g_s(φ_j) dB_j` is an `ℱ`-martingale (Itô's formula);
* `covariation`: `m^g_j m^{g'}_{j'} - δ_{jj'} ∫ ∂_θ g ∂_θ g' (φ_j) ds` is an `ℱ`-martingale
  (Itô's product rule; zero cross-variation of independent Brownian motions);
* `expMart`: for `M^F = ∑_j λ^{w j}/N^{w j} m^{F^{w j}}_j` and its bracket `A^F`,
  `exp(α M^F - α²/2 A^F)` is an `ℱ`-supermartingale (true martingale by Novikov, since the
  integrands are bounded; the supermartingale statement is weaker and suffices for moment bounds).

From these, `ItoInterface.mart` and `ItoInterface.bracket` (statements (a) and (b) for `M^F`)
are theorems. -/
structure ItoInterface (S : ParticleSystem P δ w N μ) where
  /-- The filtration. -/
  ℱ : Filtration ℝ≥0 m
  /-- Each `B_j(t)` is `ℱ_t`-measurable. -/
  adapted_B : ∀ (j : Fin N) (t : ℝ≥0), StronglyMeasurable[ℱ t] (S.B j t)
  /-- Each `φ_j(t)` is `ℱ_t`-measurable. -/
  adapted_φ : ∀ (j : Fin N) (t : ℝ≥0), StronglyMeasurable[ℱ t] (fun ω => S.φ t ω j)
  /-- `B_j(t) - B_j(s)` is independent of `ℱ_s` for `s ≤ t`. -/
  indep_incr : ∀ (j : Fin N) (s t : ℝ≥0), s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => S.B j t ω - S.B j s ω) inferInstance) (ℱ s) μ
  /-- Itô's formula for one particle: `m^g_j` is a martingale. -/
  partMart_mart : ∀ (g : ℝ → ℝ → ℝ), IsTest g → ∀ j : Fin N,
    Martingale (partProc S g j) ℱ μ
  /-- Itô's product rule and orthogonality of independent Brownian motions. -/
  covariation : ∀ (g g' : ℝ → ℝ → ℝ), IsTest g → IsTest g' → ∀ j j' : Fin N,
    Martingale (covProc S g g' j j') ℱ μ
  /-- The exponential supermartingale of `M^F` (replaces BDG, [LP, Lemma 4.3] `lem:moments Z`). -/
  expMart : ∀ F : ℝ → Idx P.d → ℝ → ℝ, IsTestVec F → ∀ α : ℝ,
    Supermartingale (fun t ω => Real.exp (α * Mproc S F t ω - α ^ 2 / 2 * Aproc S F t ω)) ℱ μ

namespace ItoInterface

variable {S : ParticleSystem P δ w N μ} (I : ItoInterface S)

lemma Mproc_eq_sum (F : ℝ → Idx P.d → ℝ → ℝ) (t : ℝ≥0) (ω : Ω) :
    Mproc S F t ω =
      ∑ j : Fin N, wt P w N j * partProc S (fun s θ => F s (w j) θ) j t ω :=
  martPath_eq_sum F _ t

/-- **(a) `M^F` is a martingale** ([LP, `eq:ZNF`]): statement (a), deduced from the
single-particle martingale property by linearity. -/
theorem mart {F : ℝ → Idx P.d → ℝ → ℝ} (hF : IsTestVec F) :
    Martingale (Mproc S F) I.ℱ μ := by
  have : Mproc S F = fun t ω =>
      ∑ j : Fin N, wt P w N j * partProc S (fun s θ => F s (w j) θ) j t ω := by
    funext t ω; exact Mproc_eq_sum F t ω
  rw [this]
  exact martingale_finsetSum _ _ fun j _ =>
    martingale_const_mul _ (I.partMart_mart _ (hF (w j)) j)

/-- Almost surely the paths of `M^F` are continuous (from continuity of `φ` and of the
integrals). -/
theorem ae_continuous {F : ℝ → Idx P.d → ℝ → ℝ} (hF : IsTestVec F) :
    ∀ᵐ ω ∂μ, Continuous fun t => Mproc S F t ω := by
  filter_upwards [S.solves] with ω hω
  exact continuous_martPath (fun k => (hF k).1) hω.1

/-- **(b) The bracket**: `(M^F_t)² - A^F_t` is a martingale ([LP, `eq:ZNF`], quadratic
variation `∑_i (λ^i/N^i)² ∑_j ∫ (∂_θ F^i)²`). Deduced from `covariation`. -/
theorem bracket {F : ℝ → Idx P.d → ℝ → ℝ} (hF : IsTestVec F) :
    Martingale (fun t ω => Mproc S F t ω ^ 2 - Aproc S F t ω) I.ℱ μ := by
  set G : Fin N → ℝ → ℝ → ℝ := fun j s θ => F s (w j) θ with hG
  have key : (fun t ω => Mproc S F t ω ^ 2 - Aproc S F t ω) = fun t ω =>
      ∑ j : Fin N, ∑ j' : Fin N, (wt P w N j * wt P w N j') * covProc S (G j) (G j') j j' t ω := by
    funext t ω
    rw [Mproc_eq_sum, Aproc, brPath_eq_sum, sq, Finset.sum_mul_sum]
    simp only [covProc, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
      simp only [partProc, hG]; ring
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_ite_eq]
      simp only [Finset.mem_univ, ite_true, hG]
      ring_nf
  rw [key]
  exact martingale_finsetSum _ _ fun j _ => martingale_finsetSum _ _ fun j' _ =>
    martingale_const_mul _ (I.covariation _ _ (hF (w j)) (hF (w j')) j j')

include I

/-- `E[exp(α M^F_t - α²/2 A^F_t)] ≤ 1`. -/
lemma integral_exp_le {F : ℝ → Idx P.d → ℝ → ℝ} (hF : IsTestVec F) (α : ℝ) (t : ℝ≥0) :
    ∫ ω, Real.exp (α * Mproc S F t ω - α ^ 2 / 2 * Aproc S F t ω) ∂μ ≤ 1 := by
  have h := (I.expMart F hF α).setIntegral_le (bot_le : (0:ℝ≥0) ≤ t) (MeasurableSet.univ)
  simp only [Measure.restrict_univ] at h
  have h0 : ∀ ω, Real.exp (α * Mproc S F 0 ω - α ^ 2 / 2 * Aproc S F 0 ω) = 1 := fun ω => by
    simp [Mproc, Aproc, martPath_zero, brPath_zero]
  simpa [h0] using h

/-- **Exponential tail bound** (replaces BDG in the route D5'): if `A^F_t ≤ v` surely, with
`v = t c`, then for `x ≥ 0`, `P(|M^F_t| ≥ x) ≤ 2 exp(-x²/(2v))`. -/
theorem tail_bound {F : ℝ → Idx P.d → ℝ → ℝ} (hF : IsTestVec F) (t : ℝ≥0) {v : ℝ} (hv : 0 < v)
    (hA : ∀ ω, Aproc S F t ω ≤ v) {x : ℝ} (hx : 0 ≤ x) :
    μ.real {ω | x ≤ |Mproc S F t ω|} ≤ 2 * Real.exp (-(x ^ 2 / (2 * v))) := by
  have one : ∀ s : ℝ, s ^ 2 = 1 → μ.real {ω | x ≤ s * Mproc S F t ω} ≤
      Real.exp (-(x ^ 2 / (2 * v))) := fun s hs =>
    tail_aux hv hx s hs ((I.expMart F hF _).integrable t) (I.integral_exp_le hF _ t) hA
  have hsub : {ω | x ≤ |Mproc S F t ω|} ⊆
      {ω | x ≤ 1 * Mproc S F t ω} ∪ {ω | x ≤ (-1) * Mproc S F t ω} := by
    intro ω hω
    simp only [mem_ofPred_eq, mem_union, one_mul, neg_mul] at hω ⊢
    rcases le_abs'.mp hω with h | h
    · exact Or.inr (by linarith)
    · exact Or.inl h
  calc μ.real {ω | x ≤ |Mproc S F t ω|}
      ≤ μ.real ({ω | x ≤ 1 * Mproc S F t ω} ∪ {ω | x ≤ (-1) * Mproc S F t ω}) :=
        measureReal_mono hsub
    _ ≤ μ.real {ω | x ≤ 1 * Mproc S F t ω} + μ.real {ω | x ≤ (-1) * Mproc S F t ω} :=
        measureReal_union_le _ _
    _ ≤ 2 * Real.exp (-(x ^ 2 / (2 * v))) := by
        have := one 1 (by norm_num); have := one (-1) (by norm_num); linarith

end ItoInterface

end interface

end Ito
end Kuramoto
