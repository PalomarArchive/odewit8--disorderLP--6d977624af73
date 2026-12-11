module

public import KuramotoLean.StationaryDelta
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# The linearised operator `L_δ` and its adjoint (block C1)

Luçon–Poquet, arXiv:1505.00497, §2.3, (2.13), App. B, Prop. B.3.

For a profile `q = (qᵏ)ₖ` (vector of smooth `2π`-periodic functions) and a perturbation `u`,
with `J = -K sin` and `(J∗v)(θ) = ∑ⱼ λʲ ∫₀^{2π} J(θ-θ') vʲ(θ') dθ'`,
`(L u)ᵏ = ½ (uᵏ)'' - ∂_θ[uᵏ (δωᵏ + J∗q)] - ∂_θ[qᵏ (J∗u)]`.
The weight `λʲ` sits in the convolution `J∗`, as the mean-field interaction averages over the
classes with the law `λ`.

We prove, for smooth periodic functions:

* `Jstar_eq`: `J∗v` only involves the modes `±1`;
* `Lop_adjoint`: `⟨L u, v⟩ = ⟨u, L* v⟩` for the `λ`-weighted `L²` pairing;
* `Lop_deriv_profile`: `L (∂_θ q) = 0` for a stationary self-consistent `q`
  (the translation mode, [LP, App. B, Prop. B.3]);
* `Lop_rotate`: rotation covariance.

The profile `qv` is generic; `qv_stationary` shows that `q δ (ωᵏ) x` from `StationaryDelta` fits.
-/

@[expose] public section

noncomputable section

open Real MeasureTheory intervalIntegral
open scoped ContDiff

namespace Kuramoto

variable (P : Params)

/-- The interaction kernel `J(θ) = -K sin θ`. -/
def Jker (K θ : ℝ) : ℝ := -K * sin θ

/-- Single-class convolution `θ ↦ ∫₀^{2π} J(θ-θ') v(θ') dθ'`. -/
def Jc (K : ℝ) (v : ℝ → ℝ) (θ : ℝ) : ℝ :=
  ∫ θ' in (0 : ℝ)..(2 * π), Jker K (θ - θ') * v θ'

/-- The mean-field convolution `(J∗v)(θ) = ∑ⱼ λʲ ∫ J(θ-θ') vʲ(θ') dθ'` [LP, (2.13)]. -/
def Jstar (v : Idx P.d → ℝ → ℝ) (θ : ℝ) : ℝ := ∑ j, P.lam j * Jc P.K (v j) θ

/-- The linearised operator `L_δ` around the profile `qv`, [LP, (2.13)]. -/
def Lop (δ : ℝ) (qv u : Idx P.d → ℝ → ℝ) (k : Idx P.d) (θ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * deriv (deriv (u k)) θ
    - deriv (fun t => u k t * (δ * P.ω k + Jstar P qv t)) θ
    - deriv (fun t => qv k t * Jstar P u t) θ

/-- The `λ`-weighted `L²` pairing `∑ₖ λᵏ ∫₀^{2π} uᵏ vᵏ`. -/
def wpair (u v : Idx P.d → ℝ → ℝ) : ℝ :=
  ∑ k, P.lam k * ∫ θ in (0 : ℝ)..(2 * π), u k θ * v k θ

/-- The formal adjoint `L*` of `L_δ` for `wpair`:
`(L* v)ʲ = ½ (vʲ)'' + (δωʲ + J∗q) (vʲ)' - J_c[∑ₖ λᵏ qᵏ (vᵏ)']`
(`J_c` is the unweighted convolution; the sign comes from the antisymmetry of `J`). -/
def Ladj (δ : ℝ) (qv v : Idx P.d → ℝ → ℝ) (k : Idx P.d) (θ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * deriv (deriv (v k)) θ + (δ * P.ω k + Jstar P qv θ) * deriv (v k) θ
    - Jc P.K (fun t => ∑ i, P.lam i * (qv i t * deriv (v i) t)) θ

/-- Moment `∑ⱼ λʲ ∫ cos θ vʲ`. -/
def momC (v : Idx P.d → ℝ → ℝ) : ℝ :=
  ∑ j, P.lam j * ∫ θ in (0 : ℝ)..(2 * π), cos θ * v j θ

/-- Moment `∑ⱼ λʲ ∫ sin θ vʲ`. -/
def momS (v : Idx P.d → ℝ → ℝ) : ℝ :=
  ∑ j, P.lam j * ∫ θ in (0 : ℝ)..(2 * π), sin θ * v j θ

/-! ### Elementary tools -/

/-- A `2π`-periodic function. -/
abbrev Per (f : ℝ → ℝ) : Prop := Function.Periodic f (2 * π)

lemma Per.deriv {f : ℝ → ℝ} (h : Per f) : Per (deriv f) := fun x => by
  have := deriv_comp_add_const (f := f) (a := 2 * π) (x := x)
  rw [← this]
  congr 1
  funext y; exact h y

lemma Per.mul {f g : ℝ → ℝ} (hf : Per f) (hg : Per g) : Per (fun x => f x * g x) :=
  fun x => by simp [hf x, hg x]

lemma cd_deriv {f : ℝ → ℝ} {n : ℕ} (h : ContDiff ℝ (n + 1 : ℕ) f) : ContDiff ℝ n (deriv f) := by
  have := (contDiff_succ_iff_deriv (n := (n : ℕ∞ω)) (f := f)).1 (by exact_mod_cast h)
  exact_mod_cast this.2.2

lemma cd_diff {f : ℝ → ℝ} {n : ℕ} (h : ContDiff ℝ (n + 1 : ℕ) f) : Differentiable ℝ f :=
  h.differentiable (by exact_mod_cast Nat.succ_ne_zero n)

/-- Integration by parts over a period for `C¹` periodic functions. -/
theorem ibp {f g : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (pf : Per f) (pg : Per g) :
    ∫ θ in (0 : ℝ)..(2 * π), deriv f θ * g θ = -∫ θ in (0 : ℝ)..(2 * π), f θ * deriv g θ := by
  have hf' : Differentiable ℝ f := cd_diff (n := 0) (by simpa using hf)
  have hg' : Differentiable ℝ g := cd_diff (n := 0) (by simpa using hg)
  have hdf : Continuous (deriv f) := (cd_deriv (n := 0) (by simpa using hf)).continuous
  have hdg : Continuous (deriv g) := (cd_deriv (n := 0) (by simpa using hg)).continuous
  have := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := 2 * π) (u := f)
    (v := g) (u' := deriv f) (v' := deriv g) (fun x _ => (hf' x).hasDerivAt)
    (fun x _ => (hg' x).hasDerivAt) (hdf.intervalIntegrable _ _) (hdg.intervalIntegrable _ _)
  have e : f (2 * π) * g (2 * π) - f 0 * g 0 = 0 := by
    have h1 := pf 0; have h2 := pg 0
    simp only [zero_add] at h1 h2
    rw [h1, h2]; ring
  rw [e] at this
  linarith

/-- `Jc` is a combination of the modes `±1`. -/
theorem Jc_eq (K : ℝ) {v : ℝ → ℝ} (hv : Continuous v) (θ : ℝ) :
    Jc K v θ = -K * (sin θ * (∫ t in (0 : ℝ)..(2 * π), cos t * v t)
      - cos θ * (∫ t in (0 : ℝ)..(2 * π), sin t * v t)) := by
  unfold Jc Jker
  have h : ∀ t, -K * sin (θ - t) * v t =
      (-K * sin θ) * (cos t * v t) + (K * cos θ) * (sin t * v t) := fun t => by
    rw [sin_sub]; ring
  simp_rw [h]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  · ring
  · exact (by fun_prop : Continuous fun t => (-K * sin θ) * (cos t * v t)).intervalIntegrable _ _
  · exact (by fun_prop : Continuous fun t => (K * cos θ) * (sin t * v t)).intervalIntegrable _ _

/-- `J∗v` only involves the modes `±1`: `J∗v = -K (sin θ ∑ λ ∫cos v - cos θ ∑ λ ∫ sin v)`. -/
theorem Jstar_eq {v : Idx P.d → ℝ → ℝ} (hv : ∀ j, Continuous (v j)) (θ : ℝ) :
    Jstar P v θ = -P.K * (sin θ * momC P v - cos θ * momS P v) := by
  unfold Jstar momC momS
  simp_rw [Jc_eq P.K (hv _)]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- `J∗v` is smooth. -/
theorem Jstar_contDiff {v : Idx P.d → ℝ → ℝ} (hv : ∀ j, Continuous (v j)) :
    ContDiff ℝ ⊤ (Jstar P v) := by
  have : Jstar P v = fun θ => -P.K * (sin θ * momC P v - cos θ * momS P v) :=
    funext (Jstar_eq P hv)
  rw [this]; fun_prop

theorem Jstar_per {v : Idx P.d → ℝ → ℝ} (hv : ∀ j, Continuous (v j)) : Per (Jstar P v) := by
  intro θ
  rw [Jstar_eq P hv, Jstar_eq P hv]
  simp [sin_add_two_pi, cos_add_two_pi]

/-- Antisymmetry of the convolution: `∫ (J_c f) w = -∫ f (J_c w)`. -/
theorem Jc_antisymm (K : ℝ) {f w : ℝ → ℝ} (hf : Continuous f) (hw : Continuous w) :
    ∫ θ in (0 : ℝ)..(2 * π), Jc K f θ * w θ = -∫ θ in (0 : ℝ)..(2 * π), f θ * Jc K w θ := by
  simp_rw [Jc_eq K hf, Jc_eq K hw]
  have e1 : ∀ θ, -K * (sin θ * (∫ t in (0 : ℝ)..(2 * π), cos t * f t)
      - cos θ * (∫ t in (0 : ℝ)..(2 * π), sin t * f t)) * w θ =
      (-K * (∫ t in (0 : ℝ)..(2 * π), cos t * f t)) * (sin θ * w θ)
        + (K * (∫ t in (0 : ℝ)..(2 * π), sin t * f t)) * (cos θ * w θ) := fun θ => by ring
  have e2 : ∀ θ, f θ * (-K * (sin θ * (∫ t in (0 : ℝ)..(2 * π), cos t * w t)
      - cos θ * (∫ t in (0 : ℝ)..(2 * π), sin t * w t))) =
      (-K * (∫ t in (0 : ℝ)..(2 * π), cos t * w t)) * (sin θ * f θ)
        + (K * (∫ t in (0 : ℝ)..(2 * π), sin t * w t)) * (cos θ * f θ) := fun θ => by ring
  simp_rw [e1, e2]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_add,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  · ring
  all_goals exact (by fun_prop : Continuous fun t => _).intervalIntegrable _ _

/-- Smoothness hypothesis: `C²` and `2π`-periodic. -/
structure Smooth2 (f : ℝ → ℝ) : Prop where
  cd : ContDiff ℝ 2 f
  per : Per f

lemma cd1_dcont {f : ℝ → ℝ} (h : ContDiff ℝ 1 f) : Continuous (deriv f) :=
  (cd_deriv (n := 0) (by simpa using h)).continuous

lemma Smooth2.cont {f : ℝ → ℝ} (h : Smooth2 f) : Continuous f := h.cd.continuous

lemma Smooth2.cd1 {f : ℝ → ℝ} (h : Smooth2 f) : ContDiff ℝ 1 f := h.cd.of_le (by norm_num)

lemma Smooth2.d_cd1 {f : ℝ → ℝ} (h : Smooth2 f) : ContDiff ℝ 1 (deriv f) :=
  cd_deriv (n := 1) (by simpa using h.cd)

lemma Smooth2.d_cont {f : ℝ → ℝ} (h : Smooth2 f) : Continuous (deriv f) := h.d_cd1.continuous

lemma Smooth2.d_per {f : ℝ → ℝ} (h : Smooth2 f) : Per (deriv f) := h.per.deriv

lemma Smooth2.dd_cont {f : ℝ → ℝ} (h : Smooth2 f) : Continuous (deriv (deriv f)) :=
  (cd_deriv (n := 0) (by simpa using h.d_cd1)).continuous

lemma Smooth2.dd_per {f : ℝ → ℝ} (h : Smooth2 f) : Per (deriv (deriv f)) := h.per.deriv.deriv

/-- The three integrations by parts for one class. -/
lemma pair_k (δ : ℝ) {qv u v : Idx P.d → ℝ → ℝ} (hq : ∀ k, Smooth2 (qv k))
    (hu : ∀ k, Smooth2 (u k)) (hv : ∀ k, Smooth2 (v k)) (k : Idx P.d) :
    ∫ θ in (0 : ℝ)..(2 * π), Lop P δ qv u k θ * v k θ =
      (1 / 2 : ℝ) * (∫ θ in (0 : ℝ)..(2 * π), u k θ * deriv (deriv (v k)) θ)
      + (∫ θ in (0 : ℝ)..(2 * π), u k θ * (δ * P.ω k + Jstar P qv θ) * deriv (v k) θ)
      + ∫ θ in (0 : ℝ)..(2 * π), qv k θ * Jstar P u θ * deriv (v k) θ := by
  have hJq : ContDiff ℝ 1 (Jstar P qv) :=
    (Jstar_contDiff P fun j => (hq j).cont).of_le (by simp)
  have hJu : ContDiff ℝ 1 (Jstar P u) :=
    (Jstar_contDiff P fun j => (hu j).cont).of_le (by simp)
  have pJq := Jstar_per P fun j => (hq j).cont
  have pJu := Jstar_per P fun j => (hu j).cont
  have c1 : ContDiff ℝ 1 (fun t => u k t * (δ * P.ω k + Jstar P qv t)) :=
    (hu k).cd1.mul (contDiff_const.add hJq)
  have c2 : ContDiff ℝ 1 (fun t => qv k t * Jstar P u t) := (hq k).cd1.mul hJu
  have p1 : Per (fun t => u k t * (δ * P.ω k + Jstar P qv t)) :=
    (hu k).per.mul (fun x => by simp [pJq x])
  have p2 : Per (fun t => qv k t * Jstar P u t) := (hq k).per.mul pJu
  have i1 := ibp (hu k).d_cd1 (hv k).cd1 (hu k).d_per (hv k).per
  have i1' := ibp (hu k).cd1 (hv k).d_cd1 (hu k).per (hv k).d_per
  have i2 := ibp c1 (hv k).cd1 p1 (hv k).per
  have i3 := ibp c2 (hv k).cd1 p2 (hv k).per
  have ct : ∀ f : ℝ → ℝ, Continuous f → IntervalIntegrable f volume 0 (2 * π) :=
    fun f hf => hf.intervalIntegrable _ _
  have cJq : Continuous (Jstar P qv) := hJq.continuous
  have cJu : Continuous (Jstar P u) := hJu.continuous
  have a1 := (hu k).cont; have a2 := (hu k).d_cont; have a3 := (hu k).dd_cont
  have b1 := (hv k).cont; have b2 := (hv k).d_cont; have b3 := (hv k).dd_cont
  have d1 := (hq k).cont
  have dc1 := cd1_dcont c1
  have dc2 := cd1_dcont c2
  have h1 : ∀ θ, Lop P δ qv u k θ * v k θ =
      (1 / 2 : ℝ) * (deriv (deriv (u k)) θ * v k θ)
        - deriv (fun t => u k t * (δ * P.ω k + Jstar P qv t)) θ * v k θ
        - deriv (fun t => qv k t * Jstar P u t) θ * v k θ := fun θ => by unfold Lop; ring
  simp_rw [h1]
  rw [intervalIntegral.integral_sub, intervalIntegral.integral_sub,
    intervalIntegral.integral_const_mul, i1, i2, i3]
  · have e1 : ∫ θ in (0 : ℝ)..(2 * π), deriv (u k) θ * deriv (v k) θ
        = -∫ θ in (0 : ℝ)..(2 * π), u k θ * deriv (deriv (v k)) θ := i1'
    rw [e1]
    ring
  all_goals (apply Continuous.intervalIntegrable; fun_prop)

/-- The coupling terms of both sides agree, by the antisymmetry of `J`. -/
lemma coupling {qv u v : Idx P.d → ℝ → ℝ} (hq : ∀ k, Smooth2 (qv k))
    (hu : ∀ k, Smooth2 (u k)) (hv : ∀ k, Smooth2 (v k)) :
    ∑ k, P.lam k * ∫ θ in (0 : ℝ)..(2 * π), qv k θ * Jstar P u θ * deriv (v k) θ =
      -∑ k, P.lam k * ∫ θ in (0 : ℝ)..(2 * π),
        u k θ * Jc P.K (fun t => ∑ i, P.lam i * (qv i t * deriv (v i) t)) θ := by
  have cJu : Continuous (Jstar P u) := (Jstar_contDiff P fun j => (hu j).cont).continuous
  have cw : Continuous (fun t => ∑ i, P.lam i * (qv i t * deriv (v i) t)) :=
    continuous_finsetSum _ fun i _ =>
      continuous_const.mul ((hq i).cont.mul (hv i).d_cont)
  have step1 : ∑ k, P.lam k * ∫ θ in (0 : ℝ)..(2 * π), qv k θ * Jstar P u θ * deriv (v k) θ =
      ∫ θ in (0 : ℝ)..(2 * π), Jstar P u θ *
        ∑ i, P.lam i * (qv i θ * deriv (v i) θ) := by
    simp_rw [Finset.mul_sum]
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      ring
    · intro k _
      have := (hq k).cont; have := (hv k).d_cont
      exact (by fun_prop : Continuous fun θ => Jstar P u θ * (P.lam k * (qv k θ * deriv (v k) θ))).intervalIntegrable _ _
  rw [step1]
  unfold Jstar
  simp_rw [Finset.sum_mul]
  rw [intervalIntegral.integral_finsetSum]
  · rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp_rw [mul_assoc]
    rw [intervalIntegral.integral_const_mul, Jc_antisymm P.K (hu j).cont cw]
    ring
  · intro j _
    have := (hu j).cont
    refine Continuous.intervalIntegrable ?_ _ _
    have h2 : Continuous (Jc P.K (u j)) := by
      have : Jc P.K (u j) = fun θ => -P.K * (sin θ * (∫ t in (0 : ℝ)..(2 * π), cos t * u j t)
        - cos θ * (∫ t in (0 : ℝ)..(2 * π), sin t * u j t)) := funext (Jc_eq P.K (hu j).cont)
      rw [this]; fun_prop
    exact (continuous_const.mul h2).mul cw

/-- **Adjoint identity** [LP, App. B]: `⟨L u, v⟩ = ⟨u, L* v⟩` for the `λ`-weighted `L²` pairing,
for `C²` `2π`-periodic `q`, `u`, `v`. -/
theorem Lop_adjoint (δ : ℝ) {qv u v : Idx P.d → ℝ → ℝ} (hq : ∀ k, Smooth2 (qv k))
    (hu : ∀ k, Smooth2 (u k)) (hv : ∀ k, Smooth2 (v k)) :
    wpair P (Lop P δ qv u) v = wpair P u (Ladj P δ qv v) := by
  have cJq : Continuous (Jstar P qv) := (Jstar_contDiff P fun j => (hq j).cont).continuous
  have cw : Continuous (fun t => ∑ i, P.lam i * (qv i t * deriv (v i) t)) :=
    continuous_finsetSum _ fun i _ =>
      continuous_const.mul ((hq i).cont.mul (hv i).d_cont)
  have cJc : Continuous (Jc P.K (fun t => ∑ i, P.lam i * (qv i t * deriv (v i) t))) := by
    have : Jc P.K (fun t => ∑ i, P.lam i * (qv i t * deriv (v i) t)) = fun θ => -P.K *
      (sin θ * (∫ t in (0 : ℝ)..(2 * π), cos t * ∑ i, P.lam i * (qv i t * deriv (v i) t))
        - cos θ * (∫ t in (0 : ℝ)..(2 * π), sin t * ∑ i, P.lam i * (qv i t * deriv (v i) t))) :=
      funext (Jc_eq P.K cw)
    rw [this]; fun_prop
  have hL : wpair P (Lop P δ qv u) v = ∑ k, P.lam k *
      ((1 / 2 : ℝ) * (∫ θ in (0 : ℝ)..(2 * π), u k θ * deriv (deriv (v k)) θ)
      + (∫ θ in (0 : ℝ)..(2 * π), u k θ * (δ * P.ω k + Jstar P qv θ) * deriv (v k) θ)
      + ∫ θ in (0 : ℝ)..(2 * π), qv k θ * Jstar P u θ * deriv (v k) θ) := by
    unfold wpair
    exact Finset.sum_congr rfl fun k _ => by rw [pair_k P δ hq hu hv k]
  have hR : wpair P u (Ladj P δ qv v) = ∑ k, P.lam k *
      ((1 / 2 : ℝ) * (∫ θ in (0 : ℝ)..(2 * π), u k θ * deriv (deriv (v k)) θ)
      + (∫ θ in (0 : ℝ)..(2 * π), u k θ * (δ * P.ω k + Jstar P qv θ) * deriv (v k) θ)
      - ∫ θ in (0 : ℝ)..(2 * π),
        u k θ * Jc P.K (fun t => ∑ i, P.lam i * (qv i t * deriv (v i) t)) θ) := by
    unfold wpair
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    have h1 : ∀ θ, u k θ * Ladj P δ qv v k θ =
        (1 / 2 : ℝ) * (u k θ * deriv (deriv (v k)) θ)
        + u k θ * (δ * P.ω k + Jstar P qv θ) * deriv (v k) θ
        - u k θ * Jc P.K (fun t => ∑ i, P.lam i * (qv i t * deriv (v i) t)) θ :=
      fun θ => by unfold Ladj; ring
    simp_rw [h1]
    have a1 := (hu k).cont; have a2 := (hv k).dd_cont; have a3 := (hv k).d_cont
    rw [intervalIntegral.integral_sub, intervalIntegral.integral_add,
      intervalIntegral.integral_const_mul]
    · exact (by fun_prop : Continuous fun θ => (1 / 2 : ℝ) * (u k θ * deriv (deriv (v k)) θ)).intervalIntegrable _ _
    · exact (by fun_prop : Continuous fun θ => u k θ * (δ * P.ω k + Jstar P qv θ) * deriv (v k) θ).intervalIntegrable _ _
    · exact (by fun_prop : Continuous fun θ => (1 / 2 : ℝ) * (u k θ * deriv (deriv (v k)) θ)
        + u k θ * (δ * P.ω k + Jstar P qv θ) * deriv (v k) θ).intervalIntegrable _ _
    · exact (by fun_prop : Continuous fun θ => u k θ *
        Jc P.K (fun t => ∑ i, P.lam i * (qv i t * deriv (v i) t)) θ).intervalIntegrable _ _
  rw [hL, hR]
  have hc := coupling P hq hu hv
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hc]
  ring

/-! ### The translation mode -/

lemma int_cos_deriv {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (pf : Per f) :
    ∫ t in (0 : ℝ)..(2 * π), cos t * deriv f t = ∫ t in (0 : ℝ)..(2 * π), sin t * f t := by
  have := ibp (f := f) (g := cos) hf (by fun_prop) pf (fun x => by simp)
  have e : deriv cos = fun x => -sin x := by funext x; simp
  rw [e] at this
  simp_rw [mul_comm (cos _)]
  rw [this, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun t _ => ?_
  ring

lemma int_sin_deriv {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (pf : Per f) :
    ∫ t in (0 : ℝ)..(2 * π), sin t * deriv f t = -∫ t in (0 : ℝ)..(2 * π), cos t * f t := by
  have := ibp (f := f) (g := sin) hf (by fun_prop) pf (fun x => by simp)
  have e : deriv sin = cos := by funext x; simp
  rw [e] at this
  simp_rw [mul_comm (sin _)]
  rw [this]
  congr 1
  refine intervalIntegral.integral_congr fun t _ => ?_
  ring

/-- **`L (∂_θ q) = 0`** [LP, App. B, Prop. B.3]. Let each `pᵏ` be `C³`, `2π`-periodic, satisfy the
self-consistency `∑ λ ∫ cos p = r`, `∑ λ ∫ sin p = 0` and the stationary flux equation
`½ (pᵏ)' = pᵏ (δωᵏ - Kr sin θ) + cᵏ` (this is `½ p'' = ∂θ[p (δω + J∗p)]` integrated once, with
`J∗p = -Kr sin θ`). Then `L (∂_θ p) = 0`. -/
theorem Lop_deriv_profile (δ r : ℝ) {p : Idx P.d → ℝ → ℝ} (c : Idx P.d → ℝ)
    (hp : ∀ k, ContDiff ℝ 3 (p k)) (pp : ∀ k, Per (p k))
    (hC : momC P p = r) (hS : momS P p = 0)
    (hflux : ∀ k θ, (1 / 2 : ℝ) * deriv (p k) θ =
      p k θ * (δ * P.ω k - P.K * r * sin θ) + c k) (k : Idx P.d) (θ : ℝ) :
    Lop P δ p (fun k => deriv (p k)) k θ = 0 := by
  have hp1 : ∀ j, ContDiff ℝ 1 (p j) := fun j => (hp j).of_le (by norm_num)
  have hcont : ∀ j, Continuous (p j) := fun j => (hp j).continuous
  have hdp : ∀ j, ContDiff ℝ 2 (deriv (p j)) := fun j => cd_deriv (n := 2) (by simpa using hp j)
  have hdcont : ∀ j, Continuous (deriv (p j)) := fun j => (hdp j).continuous
  -- the convolutions
  have J1 : ∀ t, Jstar P p t = -(P.K * r * sin t) := fun t => by
    rw [Jstar_eq P hcont, hC, hS]; ring
  have mC : momC P (fun j => deriv (p j)) = 0 := by
    unfold momC
    simp_rw [int_cos_deriv (hp1 _) (pp _)]
    exact hS
  have mS : momS P (fun j => deriv (p j)) = -r := by
    unfold momS
    simp_rw [int_sin_deriv (hp1 _) (pp _), mul_neg, Finset.sum_neg_distrib]
    exact congrArg Neg.neg hC
  have J2 : ∀ t, Jstar P (fun j => deriv (p j)) t = -(P.K * r * cos t) := fun t => by
    rw [Jstar_eq P hdcont, mC, mS]; ring
  -- derivatives of f = p k
  set f := p k with hf
  have hf1 : Differentiable ℝ f := cd_diff (n := 2) (by simpa using hp k)
  have hf2 : Differentiable ℝ (deriv f) := cd_diff (n := 1) (by simpa using hdp k)
  have hf3 : Differentiable ℝ (deriv (deriv f)) :=
    cd_diff (n := 0) (by simpa using cd_deriv (n := 1) (by simpa using hdp k))
  have hb : ∀ t, HasDerivAt (fun s => δ * P.ω k - P.K * r * sin s) (-(P.K * r * cos t)) t :=
    fun t => by
      simpa using ((hasDerivAt_sin t).const_mul (P.K * r)).const_sub (δ * P.ω k)
  have hb' : ∀ t, HasDerivAt (fun s => -(P.K * r * cos s)) (P.K * r * sin t) t := fun t => by
    exact (((hasDerivAt_cos t).const_mul (P.K * r)).neg).congr_deriv (by ring)
  have e1 : (fun s => (1 / 2 : ℝ) * deriv f s) =
      fun s => f s * (δ * P.ω k - P.K * r * sin s) + c k := funext (hflux k)
  have e2 : ∀ t, (1 / 2 : ℝ) * deriv (deriv f) t =
      deriv f t * (δ * P.ω k - P.K * r * sin t) + f t * (-(P.K * r * cos t)) := fun t => by
    have h := (hf2 t).hasDerivAt.const_mul (1 / 2 : ℝ)
    rw [e1] at h
    exact h.unique (((hf1 t).hasDerivAt.mul (hb t)).add_const (c k))
  have e3 : (1 / 2 : ℝ) * deriv (deriv (deriv f)) θ =
      deriv (deriv f) θ * (δ * P.ω k - P.K * r * sin θ) + deriv f θ * (-(P.K * r * cos θ))
        + (deriv f θ * (-(P.K * r * cos θ)) + f θ * (P.K * r * sin θ)) := by
    have h := (hf3 θ).hasDerivAt.const_mul (1 / 2 : ℝ)
    have e2' : (fun s => (1 / 2 : ℝ) * deriv (deriv f) s) = fun s =>
        deriv f s * (δ * P.ω k - P.K * r * sin s) + f s * (-(P.K * r * cos s)) := funext e2
    rw [e2'] at h
    refine h.unique ?_
    exact ((hf2 θ).hasDerivAt.mul (hb θ)).add ((hf1 θ).hasDerivAt.mul (hb' θ))
  unfold Lop
  have k1 : (fun t => deriv (p k) t * (δ * P.ω k + Jstar P p t)) =
      fun t => deriv f t * (δ * P.ω k - P.K * r * sin t) := funext fun t => by
    rw [J1]; ring
  have k2 : (fun t => p k t * Jstar P (fun j => deriv (p j)) t) =
      fun t => f t * (-(P.K * r * cos t)) := funext fun t => by rw [J2]
  simp only []
  rw [k1, k2]
  have d1 : HasDerivAt (fun t => deriv f t * (δ * P.ω k - P.K * r * sin t))
      (deriv (deriv f) θ * (δ * P.ω k - P.K * r * sin θ) + deriv f θ * (-(P.K * r * cos θ))) θ :=
    (hf2 θ).hasDerivAt.mul (hb θ)
  have d2 : HasDerivAt (fun t => f t * -(P.K * r * cos t))
      (deriv f θ * (-(P.K * r * cos θ)) + f θ * (P.K * r * sin θ)) θ :=
    (hf1 θ).hasDerivAt.mul (hb' θ)
  rw [d1.deriv, d2.deriv, ← hf]
  linarith

/-! ### The stationary profiles of `StationaryDelta` fit the hypotheses -/

/-- `Fa` is smooth. -/
lemma Fa_contDiff (a x : ℝ) : ∀ n : ℕ, ContDiff ℝ n (Fa a x) := by
  intro n
  induction n with
  | zero =>
    exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun θ => (Fa_hasDerivAt a x θ).continuousAt)
  | succ n ih =>
    refine (contDiff_succ_iff_deriv (n := (n : ℕ∞ω))).2 ⟨fun θ => (Fa_hasDerivAt a x θ).differentiableAt,
      fun h => absurd h (by simp), ?_⟩
    have : deriv (Fa a x) = fun u => exp (-x * cos u - a * u) :=
      funext fun u => (Fa_hasDerivAt a x u).deriv
    rw [this]
    exact (by fun_prop : ContDiff ℝ (n : ℕ∞ω) fun u : ℝ => exp (-x * cos u - a * u))

lemma Fa_shift (a x θ : ℝ) :
    Fa a x (θ + 2 * π) = Fa a x (2 * π) + exp (-(2 * π * a)) * Fa a x θ := by
  unfold Fa
  have h := integral_add_adjacent_intervals
    ((integrand_continuous a x).intervalIntegrable (μ := volume) 0 (2 * π))
    ((integrand_continuous a x).intervalIntegrable (μ := volume) (2 * π) (θ + 2 * π))
  rw [← h]
  congr 1
  have := intervalIntegral.integral_comp_add_right (a := 0) (b := θ)
    (fun u => exp (-x * cos u - a * u)) (2 * π)
  rw [zero_add] at this
  rw [← this, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun u _ => ?_
  simp only [cos_add_two_pi]
  rw [← exp_add]; congr 1; ring

/-- `S_a` is `2π`-periodic on all of `ℝ`. -/
theorem Sa_periodic (a x : ℝ) : Per (Sa a x) := fun θ => by
  unfold Sa
  rw [Fa_shift, cos_add_two_pi]
  have e1 : exp (x * cos θ + a * (θ + 2 * π)) = exp (x * cos θ + a * θ) * exp (2 * π * a) := by
    rw [← exp_add]; congr 1; ring
  have e2 : exp (2 * π * a) * exp (-(2 * π * a)) = 1 := by rw [← exp_add]; simp
  rw [e1]
  generalize exp (2 * π * a) = E at *
  generalize exp (-(2 * π * a)) = E' at *
  generalize exp (x * cos θ + a * θ) = G
  linear_combination (G * (1 - E) * Fa a x θ) * e2

theorem S_periodic (δ ω₀ x : ℝ) : Per (fun θ => S δ ω₀ θ x) := by
  have : (fun θ => S δ ω₀ θ x) = Sa (2 * δ * ω₀) x := funext fun θ => S_eq_Sa δ ω₀ θ x
  rw [this]; exact Sa_periodic _ _

theorem q_periodic (δ ω₀ x : ℝ) : Per (q δ ω₀ x) := fun θ => by
  unfold q
  have h : S δ ω₀ (θ + 2 * π) x = S δ ω₀ θ x := S_periodic δ ω₀ x θ
  rw [h]

theorem q_contDiff (δ ω₀ x : ℝ) (n : ℕ) : ContDiff ℝ n (q δ ω₀ x) := by
  have : q δ ω₀ x = fun θ => Sa (2 * δ * ω₀) x θ / Z δ ω₀ x := by
    funext θ; unfold q; rw [S_eq_Sa]
  rw [this]
  refine ContDiff.div_const ?_ _
  unfold Sa
  exact (by fun_prop : ContDiff ℝ n fun θ => exp (x * cos θ + 2 * δ * ω₀ * θ)).mul
    (((contDiff_const.mul (Fa_contDiff _ x n)).add contDiff_const))

/-- The normalised profile satisfies the integrated stationary equation (flux form)
`½ q' = q (δω - (x/2) sin θ) + c`, with `c = (1 - e^{4πδω}) / (2 Z)`, from `S_flux`. -/
theorem q_flux (δ ω₀ x θ : ℝ) :
    (1 / 2 : ℝ) * deriv (q δ ω₀ x) θ =
      q δ ω₀ x θ * (δ * ω₀ - x / 2 * sin θ) + (1 - exp (4 * π * δ * ω₀)) / (2 * Z δ ω₀ x) := by
  have hZ := (Z_pos δ ω₀ x).ne'
  have hd : deriv (q δ ω₀ x) θ = deriv (fun θ => S δ ω₀ θ x) θ / Z δ ω₀ x := by
    unfold q
    exact deriv_div_const (Z δ ω₀ x)
  rw [hd]
  have h := S_flux δ ω₀ x θ
  have e : (1 / 2 : ℝ) * (deriv (fun θ => S δ ω₀ θ x) θ / Z δ ω₀ x) =
      ((1 / 2 : ℝ) * deriv (fun θ => S δ ω₀ θ x) θ) / Z δ ω₀ x := by ring
  rw [e, h]
  unfold q
  field_simp

/-- The profile vector `k ↦ q δ (ωᵏ) x`. -/
def qvec (δ x : ℝ) : Idx P.d → ℝ → ℝ := fun k => q δ (P.ω k) x

/-- **`L_δ ∂_θ q = 0`** for the stationary profile of [LP, (1.8)–(1.11)]: given the
self-consistency `∑ λ ∫ cos q = r` (the sine moment vanishes by `sum_lam_integral_sin_q`), with
`x = 2Kr`. -/
theorem Lop_deriv_q (δ r : ℝ) (hr : momC P (qvec P δ (2 * P.K * r)) = r) (k : Idx P.d) (θ : ℝ) :
    Lop P δ (qvec P δ (2 * P.K * r)) (fun k => deriv (qvec P δ (2 * P.K * r) k)) k θ = 0 := by
  have hS : momS P (qvec P δ (2 * P.K * r)) = 0 := sum_lam_integral_sin_q P δ _
  refine Lop_deriv_profile P δ r
    (fun k => (1 - exp (4 * π * δ * P.ω k)) / (2 * Z δ (P.ω k) (2 * P.K * r)))
    (fun k => q_contDiff _ _ _ 3) (fun k => q_periodic _ _ _) hr hS ?_ k θ
  intro k θ
  show (1 / 2 : ℝ) * deriv (q δ (P.ω k) (2 * P.K * r)) θ = _
  rw [q_flux]
  congr 2; ring

/-! ### Rotation covariance -/

/-- Rotation of a profile vector: `(R_ψ v)ᵏ = vᵏ(· - ψ)`. -/
def rotv (ψ : ℝ) (v : Idx P.d → ℝ → ℝ) : Idx P.d → ℝ → ℝ := fun k t => v k (t - ψ)

/-- The convolution `J_c` commutes with rotations (for periodic `v`). -/
theorem Jc_rot (K ψ : ℝ) {v : ℝ → ℝ} (pv : Per v) (θ : ℝ) :
    Jc K (fun t => v (t - ψ)) θ = Jc K v (θ - ψ) := by
  unfold Jc
  set g : ℝ → ℝ := fun s => Jker K (θ - ψ - s) * v s with hg
  have pg : Per g := fun s => by
    simp only [hg, Jker]
    rw [pv s]
    have : sin (θ - ψ - (s + 2 * π)) = sin (θ - ψ - s) := by
      rw [show θ - ψ - (s + 2 * π) = (θ - ψ - s) - 2 * π by ring, sin_sub_two_pi]
    rw [this]
  have e : ∀ t, Jker K (θ - t) * v (t - ψ) = g (t - ψ) := fun t => by
    simp only [hg]; congr 2; ring
  simp_rw [e]
  rw [intervalIntegral.integral_comp_sub_right g ψ]
  have := pg.intervalIntegral_add_eq (-ψ) 0
  rw [show -ψ + 2 * π = 2 * π - ψ by ring, zero_add] at this
  rw [zero_sub, this]

theorem Jstar_rot (ψ : ℝ) {v : Idx P.d → ℝ → ℝ} (pv : ∀ k, Per (v k)) (θ : ℝ) :
    Jstar P (rotv P ψ v) θ = Jstar P v (θ - ψ) := by
  unfold Jstar rotv
  exact Finset.sum_congr rfl fun j _ => by rw [Jc_rot P.K ψ (pv j)]

/-- **Rotation covariance of `L_δ`**: rotating the profile and the perturbation together rotates
`L u`. -/
theorem Lop_rotate (δ ψ : ℝ) {qv u : Idx P.d → ℝ → ℝ} (pq : ∀ k, Per (qv k))
    (pu : ∀ k, Per (u k)) (k : Idx P.d) (θ : ℝ) :
    Lop P δ (rotv P ψ qv) (rotv P ψ u) k θ = Lop P δ qv u k (θ - ψ) := by
  unfold Lop
  have d1 : deriv (rotv P ψ u k) = fun t => deriv (u k) (t - ψ) :=
    funext fun t => deriv_comp_sub_const (f := u k) (a := ψ) (x := t)
  have d2 : deriv (fun t => rotv P ψ u k t * (δ * P.ω k + Jstar P (rotv P ψ qv) t)) =
      fun t => deriv (fun s => u k s * (δ * P.ω k + Jstar P qv s)) (t - ψ) := by
    have : (fun t => rotv P ψ u k t * (δ * P.ω k + Jstar P (rotv P ψ qv) t)) =
        fun t => (fun s => u k s * (δ * P.ω k + Jstar P qv s)) (t - ψ) :=
      funext fun t => by simp only [rotv]; rw [Jstar_rot P ψ pq]
    rw [this]
    exact funext fun t => deriv_comp_sub_const (f := fun s => u k s * (δ * P.ω k + Jstar P qv s))
      (a := ψ) (x := t)
  have d3 : deriv (fun t => rotv P ψ qv k t * Jstar P (rotv P ψ u) t) =
      fun t => deriv (fun s => qv k s * Jstar P u s) (t - ψ) := by
    have : (fun t => rotv P ψ qv k t * Jstar P (rotv P ψ u) t) =
        fun t => (fun s => qv k s * Jstar P u s) (t - ψ) :=
      funext fun t => by simp only [rotv]; rw [Jstar_rot P ψ pu]
    rw [this]
    exact funext fun t => deriv_comp_sub_const (f := fun s => qv k s * Jstar P u s)
      (a := ψ) (x := t)
  have d0 : deriv (deriv (rotv P ψ u k)) θ = deriv (deriv (u k)) (θ - ψ) := by
    rw [d1]
    exact deriv_comp_sub_const (f := deriv (u k)) (a := ψ) (x := θ)
  rw [d0, d2, d3]

end Kuramoto

end
