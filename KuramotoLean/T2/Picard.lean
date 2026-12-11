module

public import KuramotoLean.Particles
public import Mathlib.Topology.Algebra.Order.Floor
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Picard iterates of the pathwise particle equation (packet T2-1, part 2a)

For a continuous driving path `b` the Picard iterates `X_{k+1}(s) = x0 + ∫₀ˢ drift(X_k) + b(s)`
converge, uniformly on compacts, to any continuous solution `y` of the integral equation, with
the factorial rate `C (L s)^k / k!` (`L = 2|K|` is the Lipschitz constant of the drift).
This replaces the port of the measurable flow map of Y. Lei's propagation-of-chaos project
(Apache-2.0): our drift is explicit, so Gronwall/Picard is shorter than a general flow theory.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal

namespace Kuramoto
namespace Ito
namespace Aug

variable (P : Params) (δ : ℝ) (w : ℕ → Idx P.d) (N : ℕ)

/-- Picard iterates of `x(s) = x0 + ∫₀ˢ drift(x) + b(s)`, started at the constant `x0`. -/
def picardD (x0 : Fin N → ℝ) (b : Fin N → ℝ → ℝ) : ℕ → ℝ → Fin N → ℝ
  | 0 => fun _ => x0
  | k + 1 => fun s j => x0 j + (∫ u in (0 : ℝ)..s, drift P δ w N (picardD x0 b k u) j) + b j s

variable {P δ w N}

lemma continuous_picardD {x0 : Fin N → ℝ} {b : Fin N → ℝ → ℝ} (hb : ∀ j, Continuous (b j)) :
    ∀ k, Continuous (picardD P δ w N x0 b k)
  | 0 => continuous_const
  | k + 1 => by
    have ih := continuous_picardD (x0 := x0) hb k
    refine continuous_pi fun j => ?_
    have hf : Continuous fun u => drift P δ w N (picardD P δ w N x0 b k u) j :=
      (continuous_apply j).comp ((drift_lipschitz P δ w N).continuous.comp ih)
    exact (continuous_const.add
      (intervalIntegral.continuous_primitive (fun a c => hf.intervalIntegrable a c) 0)).add (hb j)

lemma drift_dist_le (x y : Fin N → ℝ) (j : Fin N) :
    |drift P δ w N x j - drift P δ w N y j| ≤ 2 * |P.K| * dist x y := by
  have h := (drift_lipschitz P δ w N).dist_le_mul x y
  rw [Real.coe_toNNReal _ (by positivity)] at h
  calc |drift P δ w N x j - drift P δ w N y j|
      = dist (drift P δ w N x j) (drift P δ w N y j) := (Real.dist_eq _ _).symm
    _ ≤ dist (drift P δ w N x) (drift P δ w N y) := dist_le_pi_dist _ _ j
    _ ≤ _ := h

/-- Factorial rate of the Picard iterates towards a continuous solution `y` on `[0, T]`. -/
lemma picardD_dist_le {x0 : Fin N → ℝ} {b : Fin N → ℝ → ℝ} {y : ℝ → Fin N → ℝ} {T C : ℝ}
    (hT : 0 ≤ T) (hb : ∀ j, Continuous (b j)) (hyc : ContinuousOn y (Icc 0 T))
    (hy : ∀ s ∈ Icc (0 : ℝ) T, ∀ j,
      y s j = x0 j + (∫ u in (0 : ℝ)..s, drift P δ w N (y u) j) + b j s)
    (hC : ∀ s ∈ Icc (0 : ℝ) T, dist x0 (y s) ≤ C) :
    ∀ k : ℕ, ∀ s ∈ Icc (0 : ℝ) T,
      dist (picardD P δ w N x0 b k s) (y s) ≤ C * ((2 * |P.K| * s) ^ k / (k.factorial : ℝ)) := by
  set L : ℝ := 2 * |P.K| with hL
  have hL0 : 0 ≤ L := by positivity
  have hC0 : 0 ≤ C := (dist_nonneg).trans (hC 0 ⟨le_rfl, hT⟩)
  intro k
  induction k with
  | zero =>
    intro s hs
    simpa [picardD] using hC s hs
  | succ k ih =>
    intro s hs
    have hs0 : 0 ≤ s := hs.1
    have hsub : Icc (0 : ℝ) s ⊆ Icc 0 T := Icc_subset_Icc_right hs.2
    have hX := continuous_picardD (P := P) (δ := δ) (w := w) (x0 := x0) hb k
    refine (dist_pi_le_iff (by positivity)).2 fun j => ?_
    have hfX : Continuous fun u => drift P δ w N (picardD P δ w N x0 b k u) j :=
      (continuous_apply j).comp ((drift_lipschitz P δ w N).continuous.comp hX)
    have hfy : ContinuousOn (fun u => drift P δ w N (y u) j) (uIcc 0 s) := by
      rw [uIcc_of_le hs0]
      exact ((continuous_apply j).comp (drift_lipschitz P δ w N).continuous).comp_continuousOn
        (hyc.mono hsub)
    have hdiff : picardD P δ w N x0 b (k + 1) s j - y s j =
        ∫ u in (0 : ℝ)..s, (drift P δ w N (picardD P δ w N x0 b k u) j -
          drift P δ w N (y u) j) := by
      rw [intervalIntegral.integral_sub (hfX.intervalIntegrable 0 s) (hfy.intervalIntegrable),
        hy s hs j]
      simp only [picardD]
      ring
    have hbound : ∀ u ∈ Ioc (0 : ℝ) s,
        ‖drift P δ w N (picardD P δ w N x0 b k u) j - drift P δ w N (y u) j‖ ≤
          C * L ^ (k + 1) / (k.factorial : ℝ) * u ^ k := by
      intro u hu
      have hu' : u ∈ Icc (0 : ℝ) T := ⟨hu.1.le, hu.2.trans hs.2⟩
      rw [Real.norm_eq_abs]
      refine (drift_dist_le _ _ j).trans ?_
      have := ih u hu'
      calc 2 * |P.K| * dist (picardD P δ w N x0 b k u) (y u) ≤ L * (C * ((L * u) ^ k /
            (k.factorial : ℝ))) := by rw [← hL]; gcongr
        _ = _ := by rw [mul_pow]; ring
    have hint : ∫ u in (0 : ℝ)..s, C * L ^ (k + 1) / (k.factorial : ℝ) * u ^ k =
        C * ((L * s) ^ (k + 1) / ((k + 1).factorial : ℝ)) := by
      rw [intervalIntegral.integral_const_mul, integral_pow, Nat.factorial_succ]
      push_cast
      have : (k.factorial : ℝ) ≠ 0 := by positivity
      field_simp
      ring
    calc dist (picardD P δ w N x0 b (k + 1) s j) (y s j)
        = ‖picardD P δ w N x0 b (k + 1) s j - y s j‖ := by rw [Real.dist_eq, Real.norm_eq_abs]
      _ = ‖∫ u in (0 : ℝ)..s, (drift P δ w N (picardD P δ w N x0 b k u) j -
          drift P δ w N (y u) j)‖ := by rw [hdiff]
      _ ≤ ∫ u in (0 : ℝ)..s, C * L ^ (k + 1) / (k.factorial : ℝ) * u ^ k :=
          intervalIntegral.norm_integral_le_of_norm_le hs0 (Filter.Eventually.of_forall hbound)
            ((continuous_const.mul (continuous_pow k)).intervalIntegrable 0 s)
      _ = _ := hint

lemma tendsto_picardD {x0 : Fin N → ℝ} {b : Fin N → ℝ → ℝ} {y : ℝ → Fin N → ℝ} {T C : ℝ}
    (hT : 0 ≤ T) (hb : ∀ j, Continuous (b j)) (hyc : ContinuousOn y (Icc 0 T))
    (hy : ∀ s ∈ Icc (0 : ℝ) T, ∀ j,
      y s j = x0 j + (∫ u in (0 : ℝ)..s, drift P δ w N (y u) j) + b j s)
    (hC : ∀ s ∈ Icc (0 : ℝ) T, dist x0 (y s) ≤ C) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) T) :
    Tendsto (fun k => picardD P δ w N x0 b k s) atTop (𝓝 (y s)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun k => dist_nonneg) (fun k => picardD_dist_le hT hb hyc hy hC k s hs) ?_
  simpa using (FloorSemiring.tendsto_pow_div_factorial_atTop (2 * |P.K| * s)).const_mul C

end Aug
end Ito
end Kuramoto
