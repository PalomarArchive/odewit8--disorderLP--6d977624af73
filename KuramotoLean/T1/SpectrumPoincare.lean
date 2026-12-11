module

public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.LinearAlgebra.SesquilinearForm.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Tactic.Module

/-!
# Spectral-gap combination step (T1-4, packet C)

* (C1) BGP Lemma `Francesco` in abstract form: two symmetric positive forms `A` (`L²_{1/q}`) and
  `B` (`H^{-1}_{1/q}`) with the Poincaré bound `B x x ≤ P A x x`, a unit vector `e` for `A`
  (`e = q'/‖q'‖`) and `β = B e e`.  Then
  `β/(P(P+β)) · B(u-Πu) ≤ A(u-u_{1/2})` with `Πu = (B u e/β) e`, `u_{1/2} = A u e · e`.
  `gap_of_stable` composes with a bound `D(u) ≥ c A(u-u_{1/2})` (from `dirichlet_stable`).
* (C2) Gronwall in integral form: `E t ≤ E s - 2c∫_s^t E` for `s ≤ t` gives `E t ≤ e^{-2ct} E 0`.
* (C3) vector reduction: class average + differences.
-/

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory intervalIntegral

namespace Kuramoto
namespace SpecPoincare

section Francesco

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable (A B : LinearMap.BilinForm ℝ V)

/-- Abstract BGP Lemma `Francesco`. -/
theorem francesco (hA : ∀ x, 0 ≤ A x x) (hAs : ∀ x y, A x y = A y x) (hB : ∀ x, 0 ≤ B x x) (hBs : ∀ x y, B x y = B y x)
    {P β : ℝ} (hP : 0 < P) (hβ : 0 < β) (e : V) (he : A e e = 1) (hBe : B e e = β)
    (hpoin : ∀ x, B x x ≤ P * A x x) (u : V) :
    β / (P * (P + β)) * B (u - (B u e / β) • e) (u - (B u e / β) • e) ≤
      A (u - A u e • e) (u - A u e • e) := by
  set w := u - A u e • e with hw
  set s := A u e - B u e / β with hs
  have hdec : u - (B u e / β) • e = w + s • e := by
    rw [hw, hs]; module
  rw [hdec]
  have hAwe : A w e = 0 := by
    rw [hw]; simp [LinearMap.map_sub, he]
  have hAee : A e w = 0 := by rw [hAs]; exact hAwe
  have hAsum : A (w + s • e) (w + s • e) = A w w + s ^ 2 := by
    simp [map_add, map_smul, hAwe, hAee, he]; ring
  have hBwe : B w e = B u e - A u e * β := by
    rw [hw]; simp [map_sub, map_smul, hBe]
  have hs2 : s * β = - B w e := by
    rw [hBwe, hs]; field_simp; ring
  have hcs := B.apply_sq_le_of_symm hB ⟨fun x y => by simpa using hBs x y⟩ w e
  have hBww := hpoin w
  have hs3 : (s * β) ^ 2 ≤ P * A w w * β := by
    rw [hs2, neg_sq]
    calc B w e ^ 2 ≤ B w w * B e e := hcs
      _ ≤ P * A w w * β := by rw [hBe]; exact mul_le_mul_of_nonneg_right hBww hβ.le
  have hs4 : s ^ 2 * β ≤ P * A w w := by
    have : (s * β) ^ 2 = (s ^ 2 * β) * β := by ring
    rw [this] at hs3
    nlinarith
  have hmain : B (w + s • e) (w + s • e) ≤ P * (A w w + s ^ 2) := by
    have := hpoin (w + s • e); rwa [hAsum] at this
  have hAw0 := hA w
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have hs5 : s ^ 2 * (P * β) ≤ P * (P * A w w) := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hmain hβ.le]

/-- Combination with a Dirichlet-form bound `D u ≥ c · A(u-u_{1/2})`:
`D u ≥ c β/(P(P+β)) · B(u-Πu)`. -/
theorem gap_of_stable (hA : ∀ x, 0 ≤ A x x) (hAs : ∀ x y, A x y = A y x) (hB : ∀ x, 0 ≤ B x x)
    (hBs : ∀ x y, B x y = B y x) {P β c : ℝ} (hP : 0 < P) (hβ : 0 < β) (hc : 0 ≤ c) (e : V) (he : A e e = 1)
    (hBe : B e e = β) (hpoin : ∀ x, B x x ≤ P * A x x) (D : V → ℝ) (u : V)
    (hD : c * A (u - A u e • e) (u - A u e • e) ≤ D u) :
    c * (β / (P * (P + β))) * B (u - (B u e / β) • e) (u - (B u e / β) • e) ≤ D u := by
  have := francesco A B hA hAs hB hBs hP hβ e he hBe hpoin u
  calc c * (β / (P * (P + β))) * B (u - (B u e / β) • e) (u - (B u e / β) • e)
      = c * (β / (P * (P + β)) * B (u - (B u e / β) • e) (u - (B u e / β) • e)) := by ring
    _ ≤ c * A (u - A u e • e) (u - A u e • e) := mul_le_mul_of_nonneg_left this hc
    _ ≤ D u := hD

/-- Instance of the hypothesis of `gap_of_stable` from `SpecKer.dirichlet_stable`:
with `A u u = E`, `A u e ^ 2 = 2 K b ^ 2` (`u_{1/2}` is the projection on `q₀ sin`), `A e e = 1`,
`(1-K(1-r²))(E - 2Kb²) ≤ ½E - K(a²+b²) = D u` is exactly `c · A(u-u_{1/2}) ≤ D u`. -/
theorem hD_of_stable (hAs : ∀ x y, A x y = A y x) {c E a b K Du : ℝ} (e u : V) (he : A e e = 1)
    (hE : A u u = E) (hproj : A u e ^ 2 = 2 * K * b ^ 2) (hDu : Du = (1 / 2) * E - K * (a ^ 2 + b ^ 2))
    (hst : c * (E - 2 * K * b ^ 2) ≤ (1 / 2) * E - K * (a ^ 2 + b ^ 2)) :
    c * A (u - A u e • e) (u - A u e • e) ≤ Du := by
  have : A (u - A u e • e) (u - A u e • e) = E - 2 * K * b ^ 2 := by
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, he, hE]
    rw [hAs e u]; nlinarith [hproj]
  rw [this, hDu]; exact hst

end Francesco

section Gronwall

/-- **(C2)** Integral-form Gronwall: `E t ≤ E s - 2c ∫_s^t E` for `0 ≤ s ≤ t` ⇒ `E t ≤ e^{-2ct} E 0`. -/
theorem decay_of_integral_ineq {E : ℝ → ℝ} {c : ℝ} (hc : 0 ≤ c) (hE : Continuous E)
    (h : ∀ s t, 0 ≤ s → s ≤ t → E t ≤ E s - 2 * c * ∫ x in s..t, E x) :
    ∀ t, 0 ≤ t → E t ≤ Real.exp (-(2 * c) * t) * E 0 := by
  intro T hT
  have key := le_gronwallBound_of_liminf_deriv_right_le (f := E) (f' := fun x => -(2 * c) * E x)
    (δ := E 0) (K := -(2 * c)) (ε := 0) (a := 0) (b := T) hE.continuousOn ?_ le_rfl
    (fun x _ => by simp)
  · have := key T ⟨hT, le_rfl⟩
    rw [gronwallBound_ε0, sub_zero] at this
    linarith [mul_comm (E 0) (Real.exp (-(2 * c) * T))]
  · intro x hx r hr
    have hd : 0 < r + 2 * c * E x := by linarith
    set η := (r + 2 * c * E x) / (2 * c + 1) with hη
    have hη0 : 0 < η := by positivity
    have hlt : -(2 * c) * (E x - η) < r := by
      have : 2 * c * η < r + 2 * c * E x := by
        rw [hη, ← mul_div_assoc, div_lt_iff₀ (by positivity)]
        nlinarith
      linarith
    have hev : ∀ᶠ y in 𝓝 x, E x - η < E y :=
      (hE.continuousAt).eventually (lt_mem_nhds (by linarith))
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
    have : ∀ᶠ z in 𝓝[>] x, z ∈ Ioo x (x + ε) := Ioo_mem_nhdsGT (by linarith)
    · refine (this.mono fun z hz => ?_).frequently
      have hxz := hz.1
      have hint : (z - x) * (E x - η) ≤ ∫ y in x..z, E y := by
        have := intervalIntegral.integral_mono_on hxz.le (intervalIntegrable_const (μ := MeasureTheory.volume) (c := E x - η))
          (hE.intervalIntegrable (μ := MeasureTheory.volume) x z) (fun y hy => by
            apply le_of_lt; apply hball
            rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2, hz.2])
        simp only [intervalIntegral.integral_const, smul_eq_mul] at this
        linarith
      have hh := h x z hx.1 hxz.le
      have hpos : 0 < z - x := by linarith
      rw [inv_mul_lt_iff₀ hpos]
      nlinarith

end Gronwall

section Vector

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {ι : Type*} [Fintype ι]

/-- **(C3)** Vector reduction.  `u : ι → V` are the classes, `lam` the class weights (`Σ lam = 1`).
If the scalar problem for the class average `ū = Σ lam_k u_k` satisfies
`D₁ ū ≥ c · B(ū-Πū)` where `D₁ v = ½ A v v - R v`, then the vector form
`D u = ½ Σ lam_k A(u_k,u_k) - R ū` satisfies
`D u ≥ min(c, 1/(2P)) · Σ lam_k B(u_k-Πū, u_k-Πū)`: differences between classes are damped at the
heat rate (`D = ½A` there, `A ≥ B/P`). -/
theorem vector_reduction (A B : LinearMap.BilinForm ℝ V) (hAs : ∀ x y, A x y = A y x) (hBs : ∀ x y, B x y = B y x)
    (hB : ∀ x, 0 ≤ B x x) {P : ℝ} (hP : 0 < P) (hpoin : ∀ x, B x x ≤ P * A x x)
    (lam : ι → ℝ) (hl0 : ∀ k, 0 ≤ lam k) (hl1 : ∑ k, lam k = 1)
    (Pi' : V → V) (R : V → ℝ) {c : ℝ} (hc : 0 ≤ c) (u : ι → V)
    (hscal : c * B (∑ k, lam k • u k - Pi' (∑ k, lam k • u k))
        (∑ k, lam k • u k - Pi' (∑ k, lam k • u k)) ≤
      (1 / 2) * A (∑ k, lam k • u k) (∑ k, lam k • u k) - R (∑ k, lam k • u k)) :
    min c (1 / (2 * P)) * ∑ k, lam k * B (u k - Pi' (∑ j, lam j • u j)) (u k - Pi' (∑ j, lam j • u j)) ≤
      (1 / 2) * ∑ k, lam k * A (u k) (u k) - R (∑ k, lam k • u k) := by
  set ub := ∑ k, lam k • u k with hub
  set p := Pi' ub
  have hzero : ∑ k, lam k • (u k - ub) = 0 := by
    simp [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hl1, hub]
  -- cross term: Σ lam_k F(u_k - ub) = 0 for linear F
  have hcross : ∀ F : V →ₗ[ℝ] ℝ, ∑ k, lam k * F (u k - ub) = 0 := by
    intro F
    have := congrArg F hzero
    simpa [map_sum, map_smul] using this
  have hexpandA : ∑ k, lam k * A (u k) (u k) =
      A ub ub + ∑ k, lam k * A (u k - ub) (u k - ub) := by
    have h1 : ∀ k, A (u k) (u k) = A ub ub + 2 * A ub (u k - ub) + A (u k - ub) (u k - ub) := by
      intro k
      have : u k = ub + (u k - ub) := by abel
      conv_lhs => rw [this]
      simp only [map_add, LinearMap.add_apply]
      rw [hAs (u k - ub) ub]; ring
    have hc1 := hcross (A ub)
    simp_rw [h1, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hl1, one_mul,
      mul_left_comm _ (2:ℝ), ← Finset.mul_sum, hc1]
    ring
  have hexpandB : ∑ k, lam k * B (u k - p) (u k - p) =
      B (ub - p) (ub - p) + ∑ k, lam k * B (u k - ub) (u k - ub) := by
    have h1 : ∀ k, B (u k - p) (u k - p) =
        B (ub - p) (ub - p) + 2 * B (ub - p) (u k - ub) + B (u k - ub) (u k - ub) := by
      intro k
      have : u k - p = (ub - p) + (u k - ub) := by abel
      rw [this]
      simp only [map_add, LinearMap.add_apply]
      rw [hBs (u k - ub) (ub - p)]; ring
    have hc1 := hcross (B (ub - p))
    simp_rw [h1, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hl1, one_mul,
      mul_left_comm _ (2:ℝ), ← Finset.mul_sum, hc1]
    ring
  rw [hexpandA, hexpandB]
  have hdiff : ∑ k, lam k * (B (u k - ub) (u k - ub)) ≤
      P * ∑ k, lam k * A (u k - ub) (u k - ub) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => by
      rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left (hpoin _) (hl0 k)
  have hm1 : min c (1 / (2 * P)) ≤ c := min_le_left _ _
  have hm2 : min c (1 / (2 * P)) ≤ 1 / (2 * P) := min_le_right _ _
  have hm0 : 0 ≤ min c (1 / (2 * P)) := le_min hc (by positivity)
  have hSB : 0 ≤ ∑ k, lam k * B (u k - ub) (u k - ub) :=
    Finset.sum_nonneg fun k _ => mul_nonneg (hl0 k) (hB _)
  have hB0 := hB (ub - p)
  have h2 : min c (1 / (2 * P)) * ∑ k, lam k * B (u k - ub) (u k - ub) ≤
      (1 / 2) * ∑ k, lam k * A (u k - ub) (u k - ub) := by
    have : (1 / (2 * P)) * ∑ k, lam k * B (u k - ub) (u k - ub) ≤
        (1 / 2) * ∑ k, lam k * A (u k - ub) (u k - ub) := by
      have := mul_le_mul_of_nonneg_left hdiff (by positivity : (0:ℝ) ≤ 1 / (2 * P))
      calc _ ≤ _ := this
        _ = _ := by field_simp
    exact (mul_le_mul_of_nonneg_right hm2 hSB).trans this
  nlinarith [mul_le_mul_of_nonneg_right hm1 hB0]

end Vector

end SpecPoincare
end Kuramoto

