module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Parameters and disorder for the Luçon–Poquet model

Luçon–Poquet, *Long time dynamics and disorder-induced
traveling waves in the stochastic Kuramoto model*, arXiv:1505.00497, §1.4 and Def. 2.1.

The noise strength is normalised to `σ = 1`, as in [LP, Remark 1.1].
The `2d+1` frequency classes are labelled by `k ∈ {-d, …, d}`.
-/

@[expose] public section

open Filter Topology

namespace Kuramoto

/-- Class labels `k = -d, …, d`. -/
abbrev Idx (d : ℕ) := Finset.Icc (-(d : ℤ)) d

/-- The reflection `k ↦ -k` on class labels. -/
def Idx.neg {d : ℕ} (k : Idx d) : Idx d :=
  ⟨-k.1, by
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp k.2
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩

/-- Model parameters: coupling `K`, symmetric frequencies `ω` and symmetric class weights `lam`
(the law `λ` of the disorder). -/
structure Params where
  /-- Number of positive frequency classes. -/
  d : ℕ
  /-- Coupling strength. -/
  K : ℝ
  /-- Frequency of class `k`. -/
  ω : Idx d → ℝ
  /-- Probability `λᵏ` of class `k`. -/
  lam : Idx d → ℝ
  lam_pos : ∀ k, 0 < lam k
  sum_lam : ∑ k, lam k = 1
  ω_neg : ∀ k, ω (Idx.neg k) = -ω k
  lam_neg : ∀ k, lam (Idx.neg k) = lam k

variable (P : Params)

/-- `Nᵏ`: number of the first `N` rotators whose frequency class is `k`. -/
def classCount (w : ℕ → Idx P.d) (N : ℕ) (k : Idx P.d) : ℕ :=
  ((Finset.range N).filter (fun j => w j = k)).card

/-- Empirical proportion `λ_Nᵏ = Nᵏ / N`. -/
noncomputable def propN (w : ℕ → Idx P.d) (N : ℕ) (k : Idx P.d) : ℝ :=
  (classCount P w N k : ℝ) / N

/-- Disorder fluctuation `ξ_Nᵏ = √N (λ_Nᵏ - λᵏ)` [LP, (2.2)]. -/
noncomputable def xi (w : ℕ → Idx P.d) (N : ℕ) (k : Idx P.d) : ℝ :=
  Real.sqrt N * (propN P w N k - P.lam k)

/-- Admissible disorder sequence [LP, Def. 2.1]. -/
def Admissible (w : ℕ → Idx P.d) : Prop :=
  (∀ k, Tendsto (fun N => propN P w N k) atTop (𝓝 (P.lam k))) ∧
    ∀ ζ > (0 : ℝ), ∀ᶠ N : ℕ in atTop, ∀ k, |xi P w N k| ≤ (N : ℝ) ^ ζ

/-- The class counts add up to `N`. -/
theorem sum_classCount (w : ℕ → Idx P.d) (N : ℕ) : ∑ k, classCount P w N k = N := by
  unfold classCount
  rw [← Finset.card_eq_sum_card_fiberwise (f := w) (by simp)]
  simp

/-- The fluctuations sum to zero: `∑ₖ ξ_Nᵏ = 0` [LP, after (2.2)]. -/
theorem sum_xi (w : ℕ → Idx P.d) (N : ℕ) (hN : 0 < N) : ∑ k, xi P w N k = 0 := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hc : ∑ k, (classCount P w N k : ℝ) = N := by exact_mod_cast sum_classCount P w N
  have hp : ∑ k, propN P w N k = 1 := by
    simp_rw [propN, div_eq_mul_inv, ← Finset.sum_mul, hc, mul_inv_cancel₀ hN']
  simp_rw [xi, ← Finset.mul_sum, Finset.sum_sub_distrib, hp, P.sum_lam, sub_self, mul_zero]

end Kuramoto
