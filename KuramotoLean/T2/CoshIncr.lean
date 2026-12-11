module

public import KuramotoLean.T2.CoshGen

/-!
# T2-4b, part 2: the Pinelis cosh supermartingale bound `E[cosh(λ‖M_t‖) e^{-λ²/2 ΣA_t}] ≤ 1`
-/

@[expose] public section

noncomputable section

namespace Kuramoto.T2

open MeasureTheory ProbabilityTheory Filter Topology Set Ito
open scoped NNReal ENNReal

section State

variable {P : Params} {δ : ℝ} {w : ℕ → Idx P.d} {N n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] (S : ParticleSystem P δ w N μ)
  (F : Fin n → ℝ → Idx P.d → ℝ → ℝ) (hF : ∀ i, IsTestVec (F i)) (lam : ℝ)
include hF

/-- The Pinelis functional along the augmented state equals `cosh(λ‖M‖) exp(-(λ²/2) ΣA)`. -/
lemma F4_Yst {T t : ℝ≥0} (ht : t ≤ T) (ω : Ω) :
    F4 (wt P w N) lam (fun i => Gf w N (F i)) t
      (Yst S (Cc (wt P w N) (fun i => Gf w N (F i)))
        (Hc P δ w N (wt P w N) (fun i => Gf w N (F i))) T t ω) =
    Real.cosh (lam * Real.sqrt (∑ i, (Mproc S (F i) t ω) ^ 2)) *
      Real.exp (-(lam ^ 2 / 2) * ∑ i, Aproc S (F i) t ω) := by
  have hg : ∀ i j, IsTest (Gf w N (F i) j) := fun i j => hF i (w j)
  have hm : mvec (wt P w N) (fun i => Gf w N (F i)) t
      (Yst S (Cc (wt P w N) (fun i => Gf w N (F i)))
        (Hc P δ w N (wt P w N) (fun i => Gf w N (F i))) T t ω) =
      WithLp.toLp 2 fun i => Mproc S (F i) t ω := by
    unfold mvec
    congr 1
    funext i
    rw [Mproc_formula S (hF i)]
    simp only [Yst, Ust, Cc, Hc, Fin.cons_succ]
    rw [integral_clamp (fun r x => ∑ j, wt P w N j * gi P δ w N (Gf w N (F i) j) j r x)
      (fun r => S.φ r.toNNReal ω) ht]
  have hv : (Yst S (Cc (wt P w N) (fun i => Gf w N (F i)))
        (Hc P δ w N (wt P w N) (fun i => Gf w N (F i))) T t ω).2 0 = ∑ i, Aproc S (F i) t ω := by
    simp only [Yst, Ust, Cc, Hc, Fin.cons_zero, zero_add]
    rw [integral_clamp (fun r x => ∑ i, ∑ j, wt P w N j ^ 2 *
        (dθ (Gf w N (F i) j) r (x j)) ^ 2) (fun r => S.φ r.toNNReal ω) ht]
    simp only [Aproc_formula S (hF _)]
    refine intervalIntegral.integral_finsetSum fun i _ => ?_
    refine Continuous.intervalIntegrable ?_ _ _
    exact continuous_finsetSum _ fun j _ => (continuous_dθ_path S (hg i j) j ω).const_mul _
  unfold F4
  rw [hm, hv]
  simp only [coshFun, EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs]

end State


section Zero

variable {P : Params} {δ : ℝ} {w : ℕ → Idx P.d} {N n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {S : ParticleSystem P δ w N μ} (FD : FiltData S)
include FD

/-- **Pinelis' cosh bound from time `0`**, for any filtered particle system. -/
theorem cosh_zero (F : Fin n → ℝ → Idx P.d → ℝ → ℝ) (hF : ∀ i, IsTestVec (F i)) (lam : ℝ)
    (t : ℝ≥0) :
    ∫⁻ ω, ENNReal.ofReal (Real.cosh (lam * Real.sqrt (∑ i, (Mproc S (F i) t ω) ^ 2)) *
      Real.exp (-(lam ^ 2 / 2) * ∑ i, Aproc S (F i) t ω)) ∂μ ≤ 1 := by
  have hg : ∀ i j, IsTest (Gf w N (F i) j) := fun i j => hF i (w j)
  obtain ⟨Gm, hGm, hG0, hle⟩ := master_le FD (c := Cc (wt P w N) (fun i => Gf w N (F i)))
    (h := Hc P δ w N (wt P w N) (fun i => Gf w N (F i))) (Cc_cont hg) (Cc_per hg) (Hc_cont hg)
    (Hc_per hg) (Smooth2.of_contDiff (contDiff_F4 (lam := lam) fun i j => (hg i j).1))
    (xper_F4 hg) t (hL_cosh hg t)
  have h1 : ∀ ω, F4 (wt P w N) lam (fun i => Gf w N (F i)) 0
      (Yst S (Cc (wt P w N) (fun i => Gf w N (F i)))
        (Hc P δ w N (wt P w N) (fun i => Gf w N (F i))) t 0 ω) = 1 := fun ω => by
    have e := F4_Yst S F hF lam (T := t) (t := 0) (bot_le : (0 : ℝ≥0) ≤ t) ω
    rw [NNReal.coe_zero] at e
    rw [e]
    simp [Mproc, Aproc, martPath_zero, brPath_zero]
  have hint : Integrable (fun ω => 1 + Gm t ω) μ := (integrable_const (1 : ℝ)).add (hGm.integrable t)
  have hI : ∫ ω, (1 + Gm t ω) ∂μ = 1 := by
    have e := hGm.setIntegral_eq (bot_le : (0 : ℝ≥0) ≤ t) MeasurableSet.univ
    simp only [Measure.restrict_univ, bot_eq_zero', hG0, integral_zero] at e
    rw [integral_add (integrable_const _) (hGm.integrable t), ← e]
    simp
  have hpt : ∀ ω, Real.cosh (lam * Real.sqrt (∑ i, (Mproc S (F i) t ω) ^ 2)) *
      Real.exp (-(lam ^ 2 / 2) * ∑ i, Aproc S (F i) t ω) ≤ 1 + Gm t ω := fun ω => by
    have := hle t le_rfl ω
    rw [F4_Yst S F hF lam le_rfl ω, h1 ω] at this
    linarith
  have hnn : ∀ ω, 0 ≤ Real.cosh (lam * Real.sqrt (∑ i, (Mproc S (F i) t ω) ^ 2)) *
      Real.exp (-(lam ^ 2 / 2) * ∑ i, Aproc S (F i) t ω) := fun ω =>
    mul_nonneg (Real.cosh_pos _).le (Real.exp_pos _).le
  calc _ ≤ ∫⁻ ω, ENNReal.ofReal (1 + Gm t ω) ∂μ :=
        lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (hpt ω)
    _ = ENNReal.ofReal (∫ ω, (1 + Gm t ω) ∂μ) :=
        (ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun ω =>
          (hnn ω).trans (hpt ω))).symm
    _ = 1 := by rw [hI]; simp

end Zero

end Kuramoto.T2
