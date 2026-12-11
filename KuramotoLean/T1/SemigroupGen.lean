module

public import KuramotoLean.T1.SemigroupLinear
public import Mathlib.Analysis.Normed.Group.Tannery

/-!
# The generator of the Dyson-Duhamel semigroup (T1-3)

`d/dt|_{0^+} N^{-2} T(t) w = -½ w + N^{-1} B w` for every `w` (in the weaker topology of level
`σ - 2`), proved from the Duhamel identity.
-/

@[expose] public section

noncomputable section

namespace Kuramoto
namespace T1

open Real Set Filter Topology MeasureTheory intervalIntegral

variable {P : Params}

/-- The scalar `t⁻¹ x⁻¹ (e^{-xt/2} - 1) + 1/2` (`x = m²`). -/
def gA (t : ℝ) (n : ℕ) : ℝ :=
  t⁻¹ * (freq n ^ 2)⁻¹ * (Real.exp (-(freq n ^ 2 * t / 2)) - 1) + 1 / 2

lemma gA_bounds {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    0 ≤ t⁻¹ * x⁻¹ * (Real.exp (-(x * t / 2)) - 1) + 1 / 2 ∧
      t⁻¹ * x⁻¹ * (Real.exp (-(x * t / 2)) - 1) + 1 / 2 ≤ 1 / 2 := by
  have hxt : 0 < x * t := mul_pos hx ht
  have e : t⁻¹ * x⁻¹ = (x * t)⁻¹ := by field_simp
  rw [e]
  have h1 : -(x * t / 2) + 1 ≤ Real.exp (-(x * t / 2)) := by
    have := Real.add_one_le_exp (-(x * t / 2)); linarith
  have h2 : Real.exp (-(x * t / 2)) ≤ 1 := by
    rw [Real.exp_le_one_iff]; linarith
  have hc : 0 < (x * t)⁻¹ := inv_pos.2 hxt
  constructor
  · have : (x * t)⁻¹ * (-(x * t / 2)) = -1 / 2 := by field_simp
    nlinarith [mul_le_mul_of_nonneg_left (show -(x * t / 2) ≤ Real.exp (-(x * t / 2)) - 1 by linarith) hc.le]
  · nlinarith [mul_nonpos_of_nonneg_of_nonpos hc.le (show Real.exp (-(x * t / 2)) - 1 ≤ 0 by linarith)]

lemma gA_tendsto (n : ℕ) : Tendsto (fun t => gA t n) (𝓝[>] 0) (𝓝 0) := by
  have hx : 0 < freq n ^ 2 := by have := freq_pos n; positivity
  have hx0 : freq n ≠ 0 := (freq_pos n).ne'
  have hd : HasDerivAt (fun t : ℝ => Real.exp (-(freq n ^ 2 * t / 2))) (-(freq n ^ 2 / 2)) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => -(freq n ^ 2 * t / 2)) (-(freq n ^ 2 / 2)) 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).const_mul (freq n ^ 2) |>.div_const 2).neg
      convert this using 1
      · funext t; simp
      · simp
    simpa using h1.exp
  have hs := (hasDerivAt_iff_tendsto_slope.1 hd).mono_left
    (nhdsWithin_mono (0 : ℝ) (fun t (ht : t ∈ Ioi (0 : ℝ)) => ne_of_gt ht))
  have h2 := hs.const_mul (freq n ^ 2)⁻¹
  have h3 := h2.add_const (1 / 2 : ℝ)
  have e : (freq n ^ 2)⁻¹ * (-(freq n ^ 2 / 2)) + 1 / 2 = 0 := by field_simp; ring
  rw [e] at h3
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp only [gA, slope_def_field, sub_zero, mul_zero, zero_div, neg_zero, Real.exp_zero]
  field_simp


lemma hd_sub_apply (x y : Hd P) (k : Idx P.d) (n : ℕ) :
    WithLp.ofLp (x - y) k n = WithLp.ofLp x k n - WithLp.ofLp y k n := rfl

lemma freq_rpow_two (σ : ℝ) (n : ℕ) : freq n ^ (σ - 2 - σ) = (freq n ^ 2)⁻¹ := by
  rw [show σ - 2 - σ = -(2 : ℝ) by ring, Real.rpow_neg (freq_pos n).le, Real.rpow_two]

/-- The coordinates of the difference quotient of the free part. -/
lemma gA_coord {σ : ℝ} (w : Hd P) {t : ℝ} (ht : 0 < t) (k : Idx P.d) (n : ℕ) :
    WithLp.ofLp ((t⁻¹ : ℝ) • (((inclH P σ (σ - 2) (by linarith)).restrictScalars ℝ) (sop P t w) -
        ((inclH P σ (σ - 2) (by linarith)).restrictScalars ℝ) w) - (-(1 / 2 : ℝ)) • w) k n =
      (gA t n : ℂ) * WithLp.ofLp w k n := by
  simp only [hd_sub_apply, hd_smulR_apply, ContinuousLinearMap.coe_restrictScalars', inclH_apply,
    sop_apply, Heat.heatMult, max_eq_left ht.le, freq_rpow_two, gA]
  push_cast
  ring_nf

lemma sop_gen_tendsto {σ : ℝ} (w : Hd P) :
    Tendsto (fun t : ℝ => (t⁻¹ : ℝ) • (((inclH P σ (σ - 2) (by linarith)).restrictScalars ℝ) (sop P t w) -
        ((inclH P σ (σ - 2) (by linarith)).restrictScalars ℝ) w)) (𝓝[>] 0)
      (𝓝 ((-(1 / 2 : ℝ)) • w)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto (fun t : ℝ => ∑ k : Idx P.d, ∑' n : ℕ, ‖(gA t n : ℂ) * WithLp.ofLp w k n‖ ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
    have hk : ∀ k : Idx P.d, Tendsto (fun t : ℝ => ∑' n : ℕ, ‖(gA t n : ℂ) * WithLp.ofLp w k n‖ ^ 2)
        (𝓝[>] 0) (𝓝 0) := by
      intro k
      have := tendsto_tsum_of_dominated_convergence (𝓕 := 𝓝[>] (0 : ℝ))
        (f := fun t n => ‖(gA t n : ℂ) * WithLp.ofLp w k n‖ ^ 2) (g := fun _ => (0 : ℝ))
        (bound := fun n => ‖WithLp.ofLp w k n‖ ^ 2) (summable_norm_sq _) (fun n => ?_) ?_
      · simpa using this
      · have := ((gA_tendsto n).ofReal.mul_const (WithLp.ofLp w k n)).norm.pow 2
        simpa using this
      · filter_upwards [self_mem_nhdsWithin] with t ht n
        have ht' : 0 < t := ht
        have hb := gA_bounds (x := freq n ^ 2) (t := t) (by have := freq_pos n; positivity) ht'
        rw [Real.norm_of_nonneg (by positivity), norm_mul, mul_pow, Complex.norm_real,
          Real.norm_eq_abs, sq_abs]
        have : gA t n ^ 2 ≤ 1 := by
          have h1 : 0 ≤ gA t n := hb.1
          have h2 : gA t n ≤ 1 / 2 := hb.2
          nlinarith
        exact mul_le_of_le_one_left (sq_nonneg _) this
    simpa using tendsto_finsetSum Finset.univ (fun k _ => hk k)
  have h2 := (Real.continuous_sqrt.tendsto 0).comp hsq
  simp only [Real.sqrt_zero] at h2
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp only [Function.comp]
  have hn : ‖(t⁻¹ : ℝ) • (((inclH P σ (σ - 2) (by linarith)).restrictScalars ℝ) (sop P t w) -
        ((inclH P σ (σ - 2) (by linarith)).restrictScalars ℝ) w) - (-(1 / 2 : ℝ)) • w‖ =
      Real.sqrt (∑ k : Idx P.d, ∑' n : ℕ, ‖(gA t n : ℂ) * WithLp.ofLp w k n‖ ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), Heat.norm_sq_eq_sum_tsum]
    congr 2
    funext k
    refine tsum_congr fun n => ?_
    rw [gA_coord w ht k n]
  exact hn.symm


lemma J2_kop (σ : ℝ) {τ : ℝ} (hτ : 0 < τ) (u : Hd P) :
    ((inclH P σ (σ - 2) (by linarith)).restrictScalars ℝ) (kop P τ u) =
      sop P τ (((inclH P (σ - 1) (σ - 2) (by linarith)).restrictScalars ℝ) u) := by
  ext k n
  simp only [ContinuousLinearMap.coe_restrictScalars', inclH_apply, kop_apply hτ, sop_apply, kMult]
  have e : freq n ^ (σ - 2 - σ) * freq n = freq n ^ (σ - 2 - (σ - 1)) := by
    rw [← Real.rpow_add_one (freq_pos n).ne']; congr 1; ring
  have e' : ((freq n ^ (σ - 2 - σ) : ℝ) : ℂ) * (freq n : ℂ) = ((freq n ^ (σ - 2 - (σ - 1)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, e]
  linear_combination (Heat.heatMult τ n * WithLp.ofLp u k n) * e'

/-- **Generator**: `d/dt|_{0^+} N^{-2} T(t) w = -½ w + N^{-1} B w`. -/
theorem semi_generator (B : Hd P →L[ℝ] Hd P) (σ : ℝ) (w : Hd P) :
    HasDerivWithinAt (fun t => ((inclH P σ (σ - 2) (by linarith)).restrictScalars ℝ)
        ((semi P B).Tmap t w))
      ((-(1 / 2 : ℝ)) • w + ((inclH P (σ - 1) (σ - 2) (by linarith)).restrictScalars ℝ) (B w))
      (Ici 0) 0 := by
  refine HasDerivWithinAt.Ici_of_Ioi ?_
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)]
  set D := semi P B with hD
  set J2 := (inclH P σ (σ - 2) (by linarith)).restrictScalars ℝ with hJ2
  set J1 := (inclH P (σ - 1) (σ - 2) (by linarith)).restrictScalars ℝ with hJ1
  have hG : ContinuousOn (fun r => J1 (B (D.Tmap r w))) (Ici 0) :=
    (J1.continuous.comp B.continuous).comp_continuousOn (D.Tmap_cont w)
  have hB := D.avg_flow hG
  rw [D.Tmap_zero] at hB
  simp only [ContinuousLinearMap.id_apply] at hB
  have hA := sop_gen_tendsto (σ := σ) w
  refine (hA.add hB).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : 0 < t := ht
  have hd := D.Tmap_duhamel w ht0.le
  have hint := D.V_integrable (D.Tmap_cont w) ht0.le
  have hJ : J2 (D.Tmap t w) = J2 (sop P t w) + ∫ r in (0 : ℝ)..t, D.S (t - r) (J1 (B (D.Tmap r w))) := by
    rw [hd, map_add, ← ContinuousLinearMap.intervalIntegral_comp_comm J2 hint]
    congr 1
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(Set.countable_singleton t).ae_notMem (volume : Measure ℝ)] with r hrt hr
    rw [uIoc_of_le ht0.le] at hr
    have hr' : 0 < t - r := by
      have : r < t := lt_of_le_of_ne hr.2 (fun h => hrt (by simp [h]))
      linarith
    exact J2_kop σ hr' _
  rw [slope_def_module, sub_zero, D.Tmap_zero, hJ]
  simp only [ContinuousLinearMap.id_apply, smul_add, smul_sub]
  abel

end T1
end Kuramoto
