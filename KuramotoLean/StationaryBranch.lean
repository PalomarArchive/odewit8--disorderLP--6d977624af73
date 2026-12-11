module

public import KuramotoLean.Bessel
public import KuramotoLean.StationaryDelta
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# The disordered branch `r_δ`

Luçon–Poquet, arXiv:1505.00497, Lemma D.1 and §1.2.

We prove `Ψ_0 = Ψ`, evenness of `Ψ_δ` in `δ`, smoothness of `(δ, x) ↦ Ψ_δ(x)`, and, for `K > 1`,
the existence of a smooth branch `δ ↦ r_δ` of solutions of `r = Ψ_δ(2Kr)` near `δ = 0`, with
`r_δ - r₀ = O(δ²)`.
-/

@[expose] public section

open Real MeasureTheory intervalIntegral Set Filter Topology
open scoped ContDiff

namespace Kuramoto

/-! ### Smoothness -/

/-- The variable-endpoint integral is smooth in `(δ, θ, x)`. -/
theorem contDiff_Gint (ω₀ : ℝ) (n : ℕ∞) :
    ContDiff ℝ n (fun p : ℝ × ℝ × ℝ =>
      ∫ u in (0 : ℝ)..p.2.1, exp (-p.2.2 * cos u - 2 * p.1 * ω₀ * u)) := by
  have h : (fun p : ℝ × ℝ × ℝ => ∫ u in (0 : ℝ)..p.2.1, exp (-p.2.2 * cos u - 2 * p.1 * ω₀ * u)) =
      fun p => ∫ t in (0 : ℝ)..1, p.2.1 *
        exp (-p.2.2 * cos (p.2.1 * t) - 2 * p.1 * ω₀ * (p.2.1 * t)) := by
    funext p
    by_cases h0 : p.2.1 = 0
    · simp [h0]
    · have := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1)
        (fun u => exp (-p.2.2 * cos u - 2 * p.1 * ω₀ * u)) h0
      simp only [mul_zero, mul_one] at this
      rw [intervalIntegral.integral_const_mul, this, smul_eq_mul, ← mul_assoc,
        mul_inv_cancel₀ h0, one_mul]
  rw [h]
  exact ContDiff.parametric_intervalIntegral (f := fun q : (ℝ × ℝ × ℝ) × ℝ =>
    q.1.2.1 * exp (-q.1.2.2 * cos (q.1.2.1 * q.2) - 2 * q.1.1 * ω₀ * (q.1.2.1 * q.2))) (by fun_prop)

/-- `S` is smooth in `(δ, θ, x)`. -/
theorem contDiff_S (ω₀ : ℝ) (n : ℕ∞) :
    ContDiff ℝ n (fun p : ℝ × ℝ × ℝ => S p.1 ω₀ p.2.1 p.2.2) := by
  have h1 := contDiff_Gint ω₀ n
  have h2 : ContDiff ℝ n (fun p : ℝ × ℝ × ℝ => ∫ u in (0 : ℝ)..(2 * π),
      exp (-p.2.2 * cos u - 2 * p.1 * ω₀ * u)) := by
    have := (contDiff_Gint ω₀ n).comp
      (show ContDiff ℝ n (fun p : ℝ × ℝ × ℝ => ((p.1, 2 * π, p.2.2) : ℝ × ℝ × ℝ)) by fun_prop)
    exact this
  unfold S
  fun_prop

/-- `(δ, x) ↦ ∫₀^{2π} cos θ · S δ ω₀ θ x` is smooth. -/
theorem contDiff_num (ω₀ : ℝ) (n : ℕ∞) :
    ContDiff ℝ n (fun p : ℝ × ℝ => ∫ θ in (0 : ℝ)..(2 * π), cos θ * S p.1 ω₀ θ p.2) := by
  refine ContDiff.parametric_intervalIntegral (f := fun q : (ℝ × ℝ) × ℝ =>
    cos q.2 * S q.1.1 ω₀ q.2 q.1.2) ?_
  have := (contDiff_S ω₀ n).comp
    (show ContDiff ℝ n (fun q : (ℝ × ℝ) × ℝ => ((q.1.1, q.2, q.1.2) : ℝ × ℝ × ℝ)) by fun_prop)
  exact (contDiff_cos.comp contDiff_snd).mul this

/-- `Z` is smooth in `(δ, x)`. -/
theorem contDiff_Z (ω₀ : ℝ) (n : ℕ∞) :
    ContDiff ℝ n (fun p : ℝ × ℝ => Z p.1 ω₀ p.2) := by
  unfold Z
  refine ContDiff.parametric_intervalIntegral (f := fun q : (ℝ × ℝ) × ℝ =>
    S q.1.1 ω₀ q.2 q.1.2) ?_
  exact (contDiff_S ω₀ n).comp
    (show ContDiff ℝ n (fun q : (ℝ × ℝ) × ℝ => ((q.1.1, q.2, q.1.2) : ℝ × ℝ × ℝ)) by fun_prop)

/-- **Smoothness of `Ψ_δ`** in `(δ, x)`. -/
theorem contDiff_Ψδ (P : Params) (n : ℕ∞) :
    ContDiff ℝ n (fun p : ℝ × ℝ => Ψδ P p.1 p.2) := by
  unfold Ψδ
  refine ContDiff.sum fun k _ => ?_
  exact (contDiff_const.mul (contDiff_num (P.ω k) n)).div (contDiff_Z (P.ω k) n)
    fun p => (Z_pos _ _ _).ne'

/-! ### Reduction at `δ = 0` and evenness -/

/-- **`Ψ_0 = Ψ`.** -/
theorem Ψδ_zero (P : Params) (x : ℝ) : Ψδ P 0 x = Ψ x := by
  have hI : (∫ u in (0 : ℝ)..(2 * π), exp (x * cos u)) ≠ 0 := by
    have := I0_pos x
    unfold I0 at this
    intro h; rw [h] at this; simp at this
  have key : ∀ ω₀ : ℝ, (∫ θ in (0 : ℝ)..(2 * π), cos θ * S 0 ω₀ θ x) / Z 0 ω₀ x = Ψ x := by
    intro ω₀
    have h1 : (∫ θ in (0 : ℝ)..(2 * π), cos θ * S 0 ω₀ θ x) / Z 0 ω₀ x =
        ∫ θ in (0 : ℝ)..(2 * π), cos θ * q 0 ω₀ x θ := by
      unfold q
      simp_rw [mul_div_assoc']
      rw [intervalIntegral.integral_div]
    rw [h1]
    simp_rw [q_zero, mul_div_assoc']
    rw [intervalIntegral.integral_div]
    unfold Ψ I1 I0
    simp_rw [mul_comm (cos _)]
    have hπ : (2 * π)⁻¹ ≠ 0 := by positivity
    field_simp
  unfold Ψδ
  have : ∀ k, P.lam k * (∫ θ in (0 : ℝ)..(2 * π), cos θ * S 0 (P.ω k) θ x) / Z 0 (P.ω k) x =
      P.lam k * Ψ x := fun k => by rw [mul_div_assoc, key]
  simp_rw [this]
  rw [← Finset.sum_mul, P.sum_lam, one_mul]

/-- `S` depends on `(δ, ω₀)` only through `δ ω₀`. -/
theorem S_neg_left (δ ω₀ θ x : ℝ) : S (-δ) ω₀ θ x = S δ (-ω₀) θ x := by
  have e1 : 2 * -δ * ω₀ = 2 * δ * -ω₀ := by ring
  have e2 : 4 * π * -δ * ω₀ = 4 * π * δ * -ω₀ := by ring
  simp only [S, e1, e2]

/-- `Z` depends on `(δ, ω₀)` only through `δ ω₀`. -/
theorem Z_neg_left (δ ω₀ x : ℝ) : Z (-δ) ω₀ x = Z δ (-ω₀) x := by
  simp only [Z, S_neg_left]

/-- `q (-δ) ω₀ = q δ (-ω₀)`. -/
theorem q_neg_left (δ ω₀ x θ : ℝ) : q (-δ) ω₀ x θ = q δ (-ω₀) x θ := by
  simp only [q, S_neg_left, Z_neg_left]

/-- **Evenness** of `Ψ_δ` in `δ`. -/
theorem Ψδ_neg (P : Params) (δ x : ℝ) : Ψδ P (-δ) x = Ψδ P δ x := by
  let e : Idx P.d ≃ Idx P.d :=
    ⟨Idx.neg, Idx.neg, fun k => Subtype.ext (by simp [Idx.neg]),
      fun k => Subtype.ext (by simp [Idx.neg])⟩
  set f : Idx P.d → ℝ := fun k =>
    P.lam k * (∫ θ in (0 : ℝ)..(2 * π), cos θ * S δ (P.ω k) θ x) / Z δ (P.ω k) x with hf
  have h1 : ∑ k, f (e k) = ∑ k, f k := Equiv.sum_comp e f
  unfold Ψδ
  rw [← h1]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [hf, e, Equiv.coe_fn_mk, P.lam_neg, P.ω_neg, S_neg_left, Z_neg_left]


/-! ### The implicit branch -/

/-- The defect function `F(δ, r) = r - Ψ_δ(2Kr)`. -/
noncomputable def Fbranch (P : Params) (p : ℝ × ℝ) : ℝ := p.2 - Ψδ P p.1 (2 * P.K * p.2)

/-- `F` is smooth. -/
theorem contDiff_Fbranch (P : Params) (n : ℕ∞) : ContDiff ℝ n (Fbranch P) := by
  have hg : ContDiff ℝ n (fun p : ℝ × ℝ => ((p.1, 2 * P.K * p.2) : ℝ × ℝ)) := by fun_prop
  have h0 := (contDiff_Ψδ P n).comp hg
  have h1 : ContDiff ℝ n (fun p : ℝ × ℝ => Ψδ P p.1 (2 * P.K * p.2)) := h0
  have h2 : ContDiff ℝ n (fun p : ℝ × ℝ => p.2) := contDiff_snd
  exact h2.sub h1

/-- `F(-δ, r) = F(δ, r)`. -/
theorem Fbranch_neg (P : Params) (δ r : ℝ) : Fbranch P (-δ, r) = Fbranch P (δ, r) := by
  simp [Fbranch, Ψδ_neg]

/-- **Existence of a smooth even branch** [LP, Lemma D.1, §1.2]. For `K > 1`, with `r₀` the
positive fixed point of `r = Ψ(2Kr)`, there is `δ₀ > 0` and a `C²` function `rδ` on
`(-δ₀, δ₀)` with `rδ 0 = r₀`, `rδ δ > 0`, `rδ δ = Ψ_δ(2K rδ δ)`, `rδ' 0 = 0`, and
`|rδ δ - r₀| ≤ C δ²`. -/
theorem exists_branch_C2 (P : Params) (hK : 1 < P.K) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ = Ψ (2 * P.K * r₀) ∧ ∃ δ₀ > 0, ∃ rδ : ℝ → ℝ, rδ 0 = r₀ ∧
      ContDiffOn ℝ 2 rδ (Ioo (-δ₀) δ₀) ∧
      (∀ δ ∈ Ioo (-δ₀) δ₀, 0 < rδ δ ∧ rδ δ = Ψδ P δ (2 * P.K * rδ δ)) ∧
      HasDerivAt rδ 0 0 ∧ ∃ C : ℝ, ∀ δ ∈ Ioo (-δ₀) δ₀, |rδ δ - r₀| ≤ C * δ ^ 2 := by
  have hK0 : 0 < P.K := by linarith
  obtain ⟨r₀, ⟨hr0, hfix⟩, -⟩ := existsUnique_fixed_point hK
  refine ⟨r₀, hr0, hfix, ?_⟩
  obtain ⟨F, hFdef⟩ : ∃ F, F = Fbranch P := ⟨_, rfl⟩
  have hF : ContDiff ℝ 2 F := by
    have := contDiff_Fbranch P 2
    rw [← hFdef] at this
    exact_mod_cast this
  have hFu : F (0, r₀) = 0 := by simp [hFdef, Fbranch, Ψδ_zero, ← hfix]
  have hFa : ContDiffAt ℝ 2 F (0, r₀) := hF.contDiffAt
  have hFd : HasFDerivAt F (fderiv ℝ F (0, r₀)) (0, r₀) :=
    (hF.differentiable (by norm_num)).differentiableAt.hasFDerivAt
  -- partial derivative in `r`
  have hx : 2 * P.K * r₀ ≠ 0 := by positivity
  have hΨ : HasDerivAt Ψ (deriv Ψ (2 * P.K * r₀)) (2 * P.K * r₀) :=
    ((hasDerivAt_Ψ hx).differentiableAt).hasDerivAt
  have hlin : HasDerivAt (fun s : ℝ => 2 * P.K * s) (2 * P.K) r₀ := by
    simpa using (hasDerivAt_id r₀).const_mul (2 * P.K)
  have hpr : HasDerivAt (fun s => F (0, s)) (1 - deriv Ψ (2 * P.K * r₀) * (2 * P.K)) r₀ := by
    have : (fun s => F (0, s)) = fun s => s - Ψ (2 * P.K * s) := by
      funext s; simp [hFdef, Fbranch, Ψδ_zero]
    rw [this]
    exact (hasDerivAt_id r₀).sub (hΨ.comp r₀ hlin)
  have hc : 1 - deriv Ψ (2 * P.K * r₀) * (2 * P.K) ≠ 0 := by
    have := two_mul_deriv_Ψ_lt_one hK0 hr0 hfix
    nlinarith
  have hinr : (fderiv ℝ F (0, r₀)).comp (ContinuousLinearMap.inr ℝ ℝ ℝ) =
      (1 - deriv Ψ (2 * P.K * r₀) * (2 * P.K)) • ContinuousLinearMap.id ℝ ℝ := by
    have h := (hFd.comp r₀ (hasFDerivAt_prodMk_right (0 : ℝ) r₀)).hasDerivAt
    have h2 := h.unique hpr
    ext
    simp at h2 ⊢
    linarith
  have hinv : ((fderiv ℝ F (0, r₀)).comp (ContinuousLinearMap.inr ℝ ℝ ℝ)).IsInvertible := by
    rw [hinr]
    exact ⟨ContinuousLinearEquiv.smulLeft (Units.mk0 _ hc), by ext; simp⟩
  -- partial derivative in `δ` vanishes
  have hinl : (fderiv ℝ F (0, r₀)).comp (ContinuousLinearMap.inl ℝ ℝ ℝ) = 0 := by
    have h := (hFd.comp (0 : ℝ) (hasFDerivAt_prodMk_left (0 : ℝ) r₀)).hasDerivAt
    simp only [Function.comp_def] at h
    have h' : HasDerivAt (fun δ : ℝ => F (δ, r₀))
        ((fderiv ℝ F (0, r₀)).comp (ContinuousLinearMap.inl ℝ ℝ ℝ) 1) (-0) := by simpa using h
    have h2 := (HasDerivAt.comp (0 : ℝ) h' (hasDerivAt_neg (0 : ℝ)))
    have heven : (fun δ : ℝ => F (δ, r₀)) ∘ (fun δ => -δ) = fun δ => F (δ, r₀) := by
      funext δ; simp [hFdef, Fbranch_neg]
    rw [heven] at h2
    have h3 := h.unique h2
    ext
    simp at h3 ⊢
    linarith
  have h2ne : (2 : ℕ∞ω) ≠ 0 := by norm_num
  set ψ := hFa.implicitFunction h2ne hinv with hψdef
  have hψ0 : ψ 0 = r₀ := hFa.implicitFunction_apply_self h2ne hinv
  have hev : ∀ᶠ x in 𝓝 (0 : ℝ), F (x, ψ x) = 0 := by
    have := hFa.eventually_apply_implicitFunction h2ne hinv
    simpa [hFu] using this
  have hcd : ContDiffAt ℝ 2 ψ 0 := hFa.contDiffAt_implicitFunction h2ne hinv
  have hevcd : ∀ᶠ x in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 ψ x := hcd.eventually (by norm_num)
  have hder : HasDerivAt ψ 0 0 := by
    have h := (hFa.hasStrictFDerivAt_implicitFunction h2ne hinv).hasFDerivAt.hasDerivAt
    simpa [hinl] using h
  have hpos : ∀ᶠ x in 𝓝 (0 : ℝ), 0 < ψ x :=
    hcd.continuousAt.eventually (lt_mem_nhds (by rw [hψ0]; exact hr0))
  -- Lipschitz bound on `ψ'`
  obtain ⟨ε₁, hε₁, hball₁⟩ := Metric.eventually_nhds_iff_ball.1 hevcd
  have hopen : IsOpen (Metric.ball (0 : ℝ) ε₁) := Metric.isOpen_ball
  have hC2 : ContDiffOn ℝ 2 ψ (Metric.ball 0 ε₁) := fun x hx =>
    (hball₁ x hx).contDiffWithinAt
  have hC1 : ContDiffOn ℝ 1 (deriv ψ) (Metric.ball 0 ε₁) :=
    hC2.deriv_of_isOpen hopen (by norm_num)
  have hC1a : ContDiffAt ℝ 1 (deriv ψ) 0 :=
    hC1.contDiffAt (Metric.ball_mem_nhds _ hε₁)
  obtain ⟨L, t, ht, hLip⟩ := hC1a.contDiffWithinAt.exists_lipschitzOnWith (s := univ) convex_univ
  rw [nhdsWithin_univ] at ht
  have hall : ∀ᶠ x in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 ψ x ∧ 0 < ψ x ∧ F (x, ψ x) = 0 ∧ x ∈ t :=
    hevcd.and (hpos.and (hev.and ht))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hall
  have hd0 : deriv ψ 0 = 0 := hder.deriv
  refine ⟨ε, hε, ψ, hψ0, fun x hx => (hball x (by simpa [Real.ball_eq_Ioo] using hx)).1.contDiffWithinAt, ?_, hder, L, ?_⟩
  · intro δ hδ
    obtain ⟨_, hp, hz, _⟩ := hball δ (by simpa [Real.ball_eq_Ioo] using hδ)
    refine ⟨hp, ?_⟩
    have : F (δ, ψ δ) = 0 := hz
    simp only [hFdef, Fbranch] at this
    linarith
  · intro δ hδ
    have hδb : δ ∈ Metric.ball (0 : ℝ) ε := by simpa [Real.ball_eq_Ioo] using hδ
    have hsub : ∀ x ∈ uIcc 0 δ, |x| ≤ |δ| := by
      intro x hx
      rcases le_total 0 δ with h | h
      · rw [uIcc_of_le h] at hx
        rw [abs_of_nonneg hx.1, abs_of_nonneg h]; exact hx.2
      · rw [uIcc_of_ge h] at hx
        rw [abs_of_nonpos hx.2, abs_of_nonpos h]; linarith [hx.1]
    have hmem : ∀ x ∈ uIcc 0 δ, x ∈ Metric.ball (0 : ℝ) ε := by
      intro x hx
      have := hsub x hx
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
      have h2 : |δ| < ε := by simpa [Metric.mem_ball] using hδb
      linarith
    have hdiff : ∀ x ∈ uIcc 0 δ, DifferentiableAt ℝ ψ x := fun x hx =>
      ((hball x (hmem x hx)).1).differentiableAt (by norm_num)
    have hbound : ∀ x ∈ uIcc 0 δ, ‖deriv ψ x‖ ≤ L * |δ| := by
      intro x hx
      have h1 := hLip.dist_le_mul x (hball x (hmem x hx)).2.2.2 0 (mem_of_mem_nhds ht)
      rw [dist_eq_norm, dist_eq_norm, hd0, sub_zero, sub_zero, Real.norm_eq_abs] at h1
      calc ‖deriv ψ x‖ ≤ L * |x| := h1
        _ ≤ L * |δ| := mul_le_mul_of_nonneg_left (hsub x hx) L.2
    have := (convex_uIcc 0 δ).norm_image_sub_le_of_norm_deriv_le hdiff hbound
      (left_mem_uIcc) (right_mem_uIcc)
    rw [hψ0, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero] at this
    calc |ψ δ - r₀| ≤ L * |δ| * |δ| := this
      _ = L * δ ^ 2 := by rw [mul_assoc, ← sq, sq_abs]

/-- **Smooth branch** [LP, Lemma D.1]: for `K > 1` and `r₀` the (unique) positive fixed point of
`r = Ψ(2Kr)`, there is a `C¹` branch `rδ` of positive solutions of `r = Ψ_δ(2Kr)` near `δ = 0`
with `rδ 0 = r₀` and `rδ' 0 = 0`. -/
theorem exists_branch (P : Params) (hK : 1 < P.K) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hfix : r₀ = Ψ (2 * P.K * r₀)) :
    ∃ δ₀ > 0, ∃ rδ : ℝ → ℝ, rδ 0 = r₀ ∧ ContDiffOn ℝ 1 rδ (Ioo (-δ₀) δ₀) ∧
      (∀ δ ∈ Ioo (-δ₀) δ₀, 0 < rδ δ ∧ rδ δ = Ψδ P δ (2 * P.K * rδ δ)) ∧ HasDerivAt rδ 0 0 := by
  obtain ⟨r₁, hr₁, hfix₁, δ₀, hδ₀, rδ, h0, hC, hr, hd, -⟩ := exists_branch_C2 P hK
  obtain ⟨r, -, huniq⟩ := existsUnique_fixed_point hK
  have : r₀ = r₁ := (huniq r₀ ⟨hr₀, hfix⟩).trans (huniq r₁ ⟨hr₁, hfix₁⟩).symm
  subst this
  exact ⟨δ₀, hδ₀, rδ, h0, hC.of_le (by norm_num), hr, hd⟩

/-- **Quadratic approximation** of the branch: `|rδ δ - r₀| ≤ C δ²`. -/
theorem exists_branch_quadratic (P : Params) (hK : 1 < P.K) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hfix : r₀ = Ψ (2 * P.K * r₀)) :
    ∃ δ₀ > 0, ∃ rδ : ℝ → ℝ, rδ 0 = r₀ ∧ ContDiffOn ℝ 2 rδ (Ioo (-δ₀) δ₀) ∧
      (∀ δ ∈ Ioo (-δ₀) δ₀, 0 < rδ δ ∧ rδ δ = Ψδ P δ (2 * P.K * rδ δ)) ∧ HasDerivAt rδ 0 0 ∧
      ∃ C : ℝ, ∀ δ ∈ Ioo (-δ₀) δ₀, |rδ δ - r₀| ≤ C * δ ^ 2 := by
  obtain ⟨r₁, hr₁, hfix₁, δ₀, hδ₀, rδ, h0, hC, hr, hd, hb⟩ := exists_branch_C2 P hK
  obtain ⟨r, -, huniq⟩ := existsUnique_fixed_point hK
  have : r₀ = r₁ := (huniq r₀ ⟨hr₀, hfix⟩).trans (huniq r₁ ⟨hr₁, hfix₁⟩).symm
  subst this
  exact ⟨δ₀, hδ₀, rδ, h0, hC, hr, hd, hb⟩

/-! ### Profile vector -/

/-- The profile vector `θ ↦ q δ ω^k (2Kr) θ`, one density per frequency class. -/
noncomputable def qProf (P : Params) (δ r : ℝ) : Idx P.d → ℝ → ℝ :=
  fun k θ => q δ (P.ω k) (2 * P.K * r) θ

/-- `Ψ_δ(x) = ∑ₖ λᵏ ∫₀^{2π} cos θ q(ω^k)(θ) dθ`. -/
theorem sum_lam_integral_cos_q (P : Params) (δ x : ℝ) :
    ∑ k, P.lam k * ∫ θ in (0 : ℝ)..(2 * π), cos θ * q δ (P.ω k) x θ = Ψδ P δ x := by
  unfold Ψδ
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold q
  simp_rw [mul_div_assoc']
  rw [intervalIntegral.integral_div, mul_div_assoc]

/-- **Self-consistency** (cosine moment): if `r = Ψ_δ(2Kr)` then `∑ₖ λᵏ ∫ cos θ qProf = r`. -/
theorem qProf_cos_selfconsistent (P : Params) (δ r : ℝ) (h : r = Ψδ P δ (2 * P.K * r)) :
    ∑ k, P.lam k * ∫ θ in (0 : ℝ)..(2 * π), cos θ * qProf P δ r k θ = r := by
  unfold qProf
  rw [sum_lam_integral_cos_q]
  exact h.symm

/-- **Self-consistency** (sine moment): `∑ₖ λᵏ ∫ sin θ qProf = 0`, for every `r`. -/
theorem qProf_sin_zero (P : Params) (δ r : ℝ) :
    ∑ k, P.lam k * ∫ θ in (0 : ℝ)..(2 * π), sin θ * qProf P δ r k θ = 0 :=
  sum_lam_integral_sin_q P δ _

/-- Each `qProf` component is a probability density: `∫₀^{2π} = 1`. -/
theorem qProf_integral (P : Params) (δ r : ℝ) (k : Idx P.d) :
    ∫ θ in (0 : ℝ)..(2 * π), qProf P δ r k θ = 1 :=
  q_integral δ _ _

end Kuramoto
