module

public import KuramotoLean.T1.SpectrumEnergy

/-! # T1-4: weighted Poincaré comparison for the scalar BGP form

A primitive anchored at zero is bounded by the weighted energy of its derivative,
since the stationary density has mass one. Subtracting the weighted mean of a primitive
minimizes its squared weighted norm. The resulting comparison uses normalized Haar
measure for the BGP pairing and ordinary Lebesgue measure for the Dirichlet integral.
-/

@[expose] public section

noncomputable section

open Real MeasureTheory intervalIntegral

namespace Kuramoto.SpecEnergy

/-- A Poincaré comparison constant in the normalized Haar convention. -/
def poincareConst (K r : ℝ) : ℝ := (2 * π)⁻¹ * Wt K r

theorem poincareConst_pos (K r : ℝ) : 0 < poincareConst K r :=
  mul_pos (by positivity) (Wt_pos K r)

/-- Cauchy–Schwarz against the unit-mass density on each subinterval. -/
private theorem prim_sq_le_energy (K r : ℝ) {f : ℝ → ℝ} (hf : Continuous f)
    {t : ℝ} (ht : t ∈ Set.Icc 0 (2 * π)) :
    prim f t ^ 2 ≤ ∫ x in (0 : ℝ)..(2 * π), f x ^ 2 / q0LP K r x := by
  let a := prim f t
  let q := q0LP K r
  let F := fun x => f x ^ 2 / q x
  have hq : Continuous q := continuous_q0LP K r
  have hpos : ∀ x, 0 < q x := q0LP_pos K r
  have hF : Continuous F := (hf.pow 2).div hq fun x => (hpos x).ne'
  have hm : (∫ x in (0 : ℝ)..t, q x) ≤ 1 := by
    calc _ ≤ ∫ x in (0 : ℝ)..(2 * π), q x :=
          integral_mono_interval le_rfl ht.1 ht.2 (ae_of_all _ fun x => (hpos x).le)
            (hq.intervalIntegrable _ _)
         _ = 1 := SpecKer.int_q
  have he := integral_mono_interval (μ := volume) (f := F) le_rfl ht.1 ht.2
    (ae_of_all _ fun x => div_nonneg (sq_nonneg (f x)) (hpos x).le) (hF.intervalIntegrable _ _)
  have hn := intervalIntegral.integral_nonneg_of_forall (μ := volume) ht.1
    (fun x => div_nonneg (sq_nonneg (f x - a * q x)) (hpos x).le)
  have hx (x : ℝ) : (f x - a * q x) ^ 2 / q x = F x - (2 * a) * f x + a ^ 2 * q x := by
    dsimp [F]
    field_simp [(hpos x).ne']
    ring
  simp_rw [hx] at hn
  rw [intervalIntegral.integral_add (f := fun x => F x - 2 * a * f x) (g := fun x => a ^ 2 * q x) (hF.sub (continuous_const.mul hf) |>.intervalIntegrable _ _)
      ((continuous_const.mul hq).intervalIntegrable _ _),
    intervalIntegral.integral_sub (f := F) (g := fun x => 2 * a * f x) (hF.intervalIntegrable _ _) ((continuous_const.mul hf).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hn
  change 0 ≤ _ - 2 * a * a + _ at hn
  change a ^ 2 ≤ _
  exact (show a ^ 2 ≤ ∫ x in (0 : ℝ)..t, F x by
    nlinarith only [hn, mul_le_mul_of_nonneg_left hm (sq_nonneg a)]).trans he

/-- Replacing the anchored primitive by the BGP primitive reduces its weighted norm. -/
private theorem integral_bp_sq_le_prim_sq (K r : ℝ) {f : ℝ → ℝ} (hf : SPer f)
    (h0 : ∫ x in (0 : ℝ)..(2 * π), f x = 0) :
    (∫ x in (0 : ℝ)..(2 * π), bp K r f x * bp K r f x * Wf K r x) ≤
      ∫ x in (0 : ℝ)..(2 * π), prim f x ^ 2 * Wf K r x := by
  let c := (2 * π)⁻¹ * (∫ t in (0 : ℝ)..(2 * π), prim f t) +
    (∫ t in (0 : ℝ)..(2 * π), prim0 f t * Wf K r t) / Wt K r
  have hprim (x : ℝ) : prim f x = bp K r f x + c := by dsimp only [c, bp, prim0]; ring
  have hx (x : ℝ) : prim f x ^ 2 * Wf K r x =
      bp K r f x * bp K r f x * Wf K r x +
      (2 * c) * (bp K r f x * Wf K r x) + c ^ 2 * Wf K r x := by
    rw [hprim]; ring
  have hb := (sper_bp K r hf h0).cont
  have hw := (sper_Wf K r).cont
  have h1 := (hb.mul hb).mul hw
  have h2 : Continuous (fun x => (2 * c) * (bp K r f x * Wf K r x)) :=
    continuous_const.mul (hb.mul hw)
  simp_rw [hx]
  rw [intervalIntegral.integral_add (f := fun x => bp K r f x * bp K r f x * Wf K r x + 2 * c * (bp K r f x * Wf K r x))
      (g := fun x => c ^ 2 * Wf K r x) ((h1.add h2).intervalIntegrable _ _) ((continuous_const.mul hw).intervalIntegrable _ _),
    intervalIntegral.integral_add (f := fun x => bp K r f x * bp K r f x * Wf K r x)
      (g := fun x => 2 * c * (bp K r f x * Wf K r x)) (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, integral_bp K r hf h0, intervalIntegral.integral_const_mul, mul_zero, add_zero]
  exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg c) (Wt_pos K r).le)

/-- Weighted Poincaré comparison at level minus one for one smooth mean-zero class. -/
theorem QB_funL2_le (K r : ℝ) {f : ℝ → ℝ} (hf : SPer f)
    (h0 : ∫ θ in (0 : ℝ)..(2 * π), f θ = 0) :
    QB K r (funL2 (-1) hf) (funL2 (-1) hf) ≤
      poincareConst K r * ∫ θ in (0 : ℝ)..(2 * π), f θ ^ 2 / q0LP K r θ := by
  let E := ∫ θ in (0 : ℝ)..(2 * π), f θ ^ 2 / q0LP K r θ
  rw [QB_funL2 K r hf hf h0 h0, ← bp_mul_form K r hf hf h0 h0]
  have hw := (sper_Wf K r).cont
  have h : (∫ x in (0 : ℝ)..(2 * π), prim f x ^ 2 * Wf K r x) ≤ E * Wt K r := by
    change _ ≤ E * ∫ x in (0 : ℝ)..(2 * π), Wf K r x
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on (by positivity)
      ((((sper_prim hf h0).cont.pow 2).mul hw).intervalIntegrable _ _)
      ((continuous_const.mul hw).intervalIntegrable _ _)
      (fun x hx => mul_le_mul_of_nonneg_right (prim_sq_le_energy K r hf.cont hx) (Wf_pos K r x).le)
  calc _ ≤ (2 * π)⁻¹ * (E * Wt K r) := mul_le_mul_of_nonneg_left
          ((integral_bp_sq_le_prim_sq K r hf h0).trans h) (by positivity)
       _ = _ := by unfold poincareConst E; ring

end Kuramoto.SpecEnergy
