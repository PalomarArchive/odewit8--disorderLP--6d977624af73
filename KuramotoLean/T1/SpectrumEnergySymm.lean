module

public import KuramotoLean.T1.SpectrumEnergyForm
public import KuramotoLean.T1.DualDensity

/-!
# Symmetry of the zero-disorder generator for the BGP form

Integration by parts with two independent inputs identifies the mixed energy pairing.
-/

@[expose] public section
noncomputable section

open MeasureTheory Real intervalIntegral

namespace Kuramoto.SpecEnergy

variable {P : Params}

private theorem ibp_mixed (K r : ℝ) {u v : ℝ → ℝ} (hu : SPer u) (hv : SPer v) (hu0 : ∫ θ in (0 : ℝ)..(2 * π), u θ = 0) (Ac Bs : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * π), bp K r u θ *
        ((1 / 2 * _root_.deriv v θ - v θ * (-K * r * Real.sin θ) -
          q0LP K r θ * (-K * (Real.sin θ * Ac - Real.cos θ * Bs))) * Wf K r θ) =
      -(1 / 2) * (∫ θ in (0 : ℝ)..(2 * π), u θ * v θ * Wf K r θ) +
        K * (Ac * (∫ θ in (0 : ℝ)..(2 * π), Real.cos θ * u θ) +
          Bs * ∫ θ in (0 : ℝ)..(2 * π), Real.sin θ * u θ) := by
  have hb := sper_bp K r hu hu0
  have hdb := deriv_bp K r hu hu0
  have hUw : SPer (fun θ => v θ * Wf K r θ) := hv.mul (sper_Wf K r)
  have hW := sper_Wmode K Ac Bs
  have hdU : ∀ θ, _root_.deriv (fun θ => v θ * Wf K r θ) θ =
      _root_.deriv v θ * Wf K r θ + v θ * (2 * K * r * Real.sin θ * Wf K r θ) := fun θ => by
    have : HasDerivAt (fun θ => v θ * Wf K r θ)
        (_root_.deriv v θ * Wf K r θ + v θ * _root_.deriv (Wf K r) θ) θ :=
      (hv.hasDerivAt θ).mul ((sper_Wf K r).hasDerivAt θ)
    rw [this.deriv, deriv_Wf]
  have hdW : ∀ θ, _root_.deriv (fun θ => K * (Real.cos θ * Ac + Real.sin θ * Bs)) θ =
      -K * (Real.sin θ * Ac - Real.cos θ * Bs) := fun θ => (hasDerivAt_Wmode K Ac Bs θ).deriv
  have e : ∀ θ, bp K r u θ * ((1 / 2 * _root_.deriv v θ - v θ * (-K * r * Real.sin θ) -
          q0LP K r θ * (-K * (Real.sin θ * Ac - Real.cos θ * Bs))) * Wf K r θ) =
      1 / 2 * (_root_.deriv (fun θ => v θ * Wf K r θ) θ * bp K r u θ) -
        _root_.deriv (fun θ => K * (Real.cos θ * Ac + Real.sin θ * Bs)) θ * bp K r u θ := fun θ => by
    rw [hdU, hdW]
    have := q_mul_Wf K r θ
    linear_combination (bp K r u θ * (-K * (Real.sin θ * Ac - Real.cos θ * Bs))) * (-this)
  simp_rw [e]
  have c1 : IntervalIntegrable (fun θ => _root_.deriv (fun θ => v θ * Wf K r θ) θ * bp K r u θ)
      MeasureTheory.volume 0 (2 * π) := (hUw.deriv.cont.mul hb.cont).intervalIntegrable _ _
  have c2 : IntervalIntegrable (fun θ => _root_.deriv (fun θ => K * (Real.cos θ * Ac + Real.sin θ * Bs)) θ * bp K r u θ)
      MeasureTheory.volume 0 (2 * π) := (hW.deriv.cont.mul hb.cont).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub (c1.const_mul (1 / 2)) c2, intervalIntegral.integral_const_mul,
    SPer.integral_deriv_mul hUw hb, SPer.integral_deriv_mul hW hb, hdb]
  have i1 : ∫ θ in (0 : ℝ)..(2 * π), v θ * Wf K r θ * u θ = ∫ θ in (0 : ℝ)..(2 * π), u θ * v θ * Wf K r θ :=
    intervalIntegral.integral_congr fun θ _ => by ring
  have i2 : ∫ θ in (0 : ℝ)..(2 * π), K * (Real.cos θ * Ac + Real.sin θ * Bs) * u θ =
      K * (Ac * (∫ θ in (0 : ℝ)..(2 * π), Real.cos θ * u θ) +
        Bs * ∫ θ in (0 : ℝ)..(2 * π), Real.sin θ * u θ) := by
    have hc := SpecKer.sper_cos.cont
    have hs := SpecKer.sper_sin.cont
    have := hu.cont
    rw [← intervalIntegral.integral_const_mul Ac, ← intervalIntegral.integral_const_mul Bs,
      ← intervalIntegral.integral_add, ← intervalIntegral.integral_const_mul]
    · exact intervalIntegral.integral_congr fun θ _ => by ring
    · exact ((continuous_const.mul (hc.mul this)).intervalIntegrable _ _)
    · exact ((continuous_const.mul (hs.mul this)).intervalIntegrable _ _)
  rw [i1, i2]; ring


private theorem QB_Lop_mixed (hr : momC P (qv0 P r) = r) {u v : Idx P.d → ℝ → ℝ} (hu : SmoothPer P u) (hv : SmoothPer P v)
    (hLv : SmoothPer P (Lop P 0 (qv0 P r) v))
    (hmean : ∀ k, ∫ θ in (0 : ℝ)..(2 * π), u k θ = 0) (k : Idx P.d) :
    ∫ θ in (0 : ℝ)..(2 * π), (Lop P 0 (qv0 P r) v k θ) = 0 ∧
    QB P.K r (funL2 (-1) (hu k)) (funL2 (-1) (hLv k)) =
      (2 * π)⁻¹ * (-(1 / 2) * (∫ θ in (0 : ℝ)..(2 * π), u k θ * v k θ * Wf P.K r θ) +
        P.K * (momC P v * (∫ θ in (0 : ℝ)..(2 * π), Real.cos θ * u k θ) +
          momS P v * ∫ θ in (0 : ℝ)..(2 * π), Real.sin θ * u k θ)) := by
  obtain ⟨hGs, hGd⟩ := Gop_spec hr hv k
  have hL0 : ∫ θ in (0 : ℝ)..(2 * π), (Lop P 0 (qv0 P r) v k θ) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := Gop hr v k) (fun x _ => hGd x)
      ((hLv k).cont.intervalIntegrable _ _)]
    have := hGs.per 0
    rw [zero_add] at this
    rw [this, sub_self]
  refine ⟨hL0, ?_⟩
  set g0 := (∫ θ in (0 : ℝ)..(2 * π), Gop hr v k θ * Wf P.K r θ) / Wt P.K r with hg0
  have hcw := (sper_Wf P.K r).cont
  have hint : ∫ θ in (0 : ℝ)..(2 * π), (Gop hr v k θ - g0) * Wf P.K r θ = 0 := by
    have e : ∀ θ, (Gop hr v k θ - g0) * Wf P.K r θ = Gop hr v k θ * Wf P.K r θ - g0 * Wf P.K r θ :=
      fun θ => by ring
    simp_rw [e]
    rw [intervalIntegral.integral_sub (f := fun θ => Gop hr v k θ * Wf P.K r θ)
      (g := fun θ => g0 * Wf P.K r θ) (hGs.cont.mul hcw |>.intervalIntegrable _ _)
      ((continuous_const.mul hcw).intervalIntegrable _ _), intervalIntegral.integral_const_mul]
    have hW : ∫ θ in (0 : ℝ)..(2 * π), Wf P.K r θ = Wt P.K r := rfl
    rw [hW, hg0]
    have := (Wt_pos P.K r).ne'
    field_simp; ring
  have hbp := eq_bp P.K r (hLv k) hL0 (H := fun θ => Gop hr v k θ - g0)
    (fun θ => (hGd θ).sub_const g0) hint
  rw [QB_funL2 P.K r (hu k) (hLv k) (hmean k) hL0, ← bp_mul_form P.K r (hu k) (hLv k) (hmean k) hL0,
    ← hbp]
  congr 1
  have hb := sper_bp P.K r (hu k) (hmean k)
  have e : ∀ θ, bp P.K r (u k) θ * (Gop hr v k θ - g0) * Wf P.K r θ =
      bp P.K r (u k) θ * (Gop hr v k θ * Wf P.K r θ) - g0 * (bp P.K r (u k) θ * Wf P.K r θ) :=
    fun θ => by ring
  simp_rw [e]
  rw [intervalIntegral.integral_sub (f := fun θ => bp P.K r (u k) θ * (Gop hr v k θ * Wf P.K r θ))
    (g := fun θ => g0 * (bp P.K r (u k) θ * Wf P.K r θ))
    ((hb.cont.mul (hGs.cont.mul hcw)).intervalIntegrable _ _)
    ((continuous_const.mul (hb.cont.mul hcw)).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, integral_bp P.K r (hu k) (hmean k), mul_zero, sub_zero]
  exact ibp_mixed P.K r (hu k) (hv k) (hmean k) (momC P v) (momS P v)


/-- The mixed integration-by-parts identity for the stationary zero-disorder generator. -/
theorem formBGP_Lop_mixed (hr : momC P (qv0 P r) = r) {u v : Idx P.d → ℝ → ℝ} (hu : SmoothPer P u) (hv : SmoothPer P v)
    (hLv : SmoothPer P (Lop P 0 (qv0 P r) v))
    (hmean : ∀ k, ∫ θ in (0 : ℝ)..(2 * π), u k θ = 0) :
    formBGP P.K r (funH P (-1) u hu) (funH P (-1) (Lop P 0 (qv0 P r) v) hLv) =
      (2 * π)⁻¹ * (-(1 / 2) * (∑ k, P.lam k * ∫ θ in (0 : ℝ)..(2 * π), u k θ * v k θ * Wf P.K r θ) +
        P.K * (momC P v * momC P u + momS P v * momS P u)) := by
  rw [formBGP_funH]
  have h : ∀ k, P.lam k * QB P.K r (funL2 (-1) (hu k)) (funL2 (-1) (hLv k)) =
      (2 * π)⁻¹ * (-(1 / 2) * (P.lam k * ∫ θ in (0 : ℝ)..(2 * π), u k θ * v k θ * Wf P.K r θ) +
        P.K * (momC P v * (P.lam k * ∫ θ in (0 : ℝ)..(2 * π), Real.cos θ * u k θ) +
          momS P v * (P.lam k * ∫ θ in (0 : ℝ)..(2 * π), Real.sin θ * u k θ))) := fun k => by
    rw [(QB_Lop_mixed hr hu hv hLv hmean k).2]; ring
  simp_rw [h]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hC : ∑ k, P.lam k * ∫ θ in (0 : ℝ)..(2 * π), Real.cos θ * u k θ = momC P u := rfl
  have hS : ∑ k, P.lam k * ∫ θ in (0 : ℝ)..(2 * π), Real.sin θ * u k θ = momS P u := rfl
  rw [hC, hS]

/-- The zero-disorder generator is symmetric for the BGP pairing on its level-one domain. -/
theorem formBGP_Lop_H_symm (hr : momC P (qv0 P r) = r) (u v : Hd P) :
    formBGP P.K r (inclH P 1 (-1) (by norm_num) u)
        ((T1.Prof.ofSmooth (smoothPer_qvec (P := P) 0 (2 * P.K * r))).Lop_H 0 1 v) =
      formBGP P.K r (inclH P 1 (-1) (by norm_num) v)
        ((T1.Prof.ofSmooth (smoothPer_qvec (P := P) 0 (2 * P.K * r))).Lop_H 0 1 u) := by
  let B := formBGPCLM (P := P) P.K r
  let I := (inclH P 1 (-1) (by norm_num)).restrictScalars ℝ
  let L := (T1.Prof.ofSmooth (smoothPer_qvec (P := P) 0 (2 * P.K * r))).Lop_H 0 1
  let e (p : BIdx P) := funH P 1 (gBas p) (smoothPer_gBas p)
  have onBasis (p q : BIdx P) : B (I (e p)) (L (e q)) = B (I (e q)) (L (e p)) := by
    have hq := T1.Lop_H_funH (smoothPer_qvec (P := P) 0 (2 * P.K * r)) (smoothPer_gBas q)
      (T1.gBas_mean q) 0 1
    have hp := T1.Lop_H_funH (smoothPer_qvec (P := P) 0 (2 * P.K * r)) (smoothPer_gBas p)
      (T1.gBas_mean p) 0 1
    rw [show (1 : ℝ) - 2 = -1 by norm_num] at hq hp
    dsimp only [B, I, L, e, ContinuousLinearMap.coe_restrictScalars', formBGPCLM_apply]
    rw [funH_incl, funH_incl, hp, hq,
      formBGP_Lop_mixed hr (smoothPer_gBas p) (smoothPer_gBas q) _ (T1.gBas_mean p),
      formBGP_Lop_mixed hr (smoothPer_gBas q) (smoothPer_gBas p) _ (T1.gBas_mean q)]
    simp only [mul_comm (gBas p _ _) (gBas q _ _), mul_comm (momC P (gBas p)) (momC P (gBas q)),
      mul_comm (momS P (gBas p)) (momS P (gBas q))]
  have onRightBasis (q : BIdx P) : B (I u) (L (e q)) = B (I (e q)) (L u) :=
    DFunLike.congr_fun (T1.clm_ext_gBas 1
      (ℓ₁ := (B.flip (L (e q))).comp I) (ℓ₂ := (B (I (e q))).comp L)
      (fun p => onBasis p q)) u
  exact DFunLike.congr_fun (T1.clm_ext_gBas 1
    (ℓ₁ := (B (I u)).comp L) (ℓ₂ := (B.flip (L u)).comp I) onRightBasis) v

end Kuramoto.SpecEnergy
