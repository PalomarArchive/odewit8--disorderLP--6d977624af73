module

public import KuramotoLean.StationaryBranch
public import KuramotoLean.StationaryExpansion

/-!
# Lemma 7.1 of Luçon–Poquet

Luçon–Poquet, arXiv:1505.00497, Lemma 7.1 (`lem:exp q`): for `K > 1`, with `r_δ` the branch of
`exists_branch_C2`,
`q^i_δ(θ) = q₀(θ) + δ ω^i κ(θ) q₀(θ) + O(δ²)` uniformly in `θ ∈ [0, 2π]` and in the class `i`.

We define the paper's `κ` and `q₀`, identify `κ = 2 ·` (the `kappa` of `StationaryExpansion`), and
combine `q_expansion` (in `a = 2δω` at the fixed `x₀ = 2K r₀`), `q_lipschitz` in `x` and
`|r_δ - r₀| ≤ C δ²`.
-/

@[expose] public section

open Real MeasureTheory intervalIntegral Set

namespace Kuramoto

/-- The normalisation `Z₀(x) = ∫₀^{2π} e^{x cos u} du = 2π I₀(x)`. -/
noncomputable def Zvm (x : ℝ) : ℝ := ∫ u in (0 : ℝ)..(2 * π), exp (x * cos u)

/-- `Z₀(x) = 2π I₀(x)`. -/
theorem Zvm_eq_two_pi_I0 (x : ℝ) : Zvm x = 2 * π * I0 x := by
  unfold Zvm I0
  have : (2 * π) ≠ 0 := by positivity
  field_simp

/-- `Z₀(x) > 0`. -/
theorem Zvm_pos (x : ℝ) : 0 < Zvm x := by
  rw [Zvm_eq_two_pi_I0]
  exact mul_pos (by positivity) (I0_pos x)

/-- [LP, `eq:q_0_no_des`]: `q₀(θ) = e^{2Kr₀ cos θ} / Z₀(2Kr₀)`. -/
noncomputable def q0LP (K r₀ θ : ℝ) : ℝ := exp (2 * K * r₀ * cos θ) / Zvm (2 * K * r₀)

/-- The function `κ` of [LP, Lemma 7.1], with `Z₀ = Z₀(2Kr₀)`. -/
noncomputable def kappaLP (K r₀ θ : ℝ) : ℝ :=
  2 * θ + 4 * π * (∫ u in θ..(2 * π), exp (-(2 * K * r₀) * cos u)) / Zvm (2 * K * r₀)
    - 2 * (∫ u in (0 : ℝ)..(2 * π), exp (2 * K * r₀ * cos u) * u) / Zvm (2 * K * r₀)
    - 4 * π * (∫ u in (0 : ℝ)..(2 * π), exp (2 * K * r₀ * cos u) *
        ∫ v in u..(2 * π), exp (-(2 * K * r₀) * cos v)) / Zvm (2 * K * r₀) ^ 2

/-- `qa 0 x θ = e^{x cos θ} / Z₀(x)`. -/
lemma qa_zero_eq (x θ : ℝ) : qa 0 x θ = exp (x * cos θ) / Zvm x := by
  have := q_eq_qa 0 0 x θ
  rw [q_zero] at this
  simpa [Zvm] using this.symm

/-- `κ_LP = 2 κ` at every `x`. -/
lemma kappaLP_aux (x θ : ℝ) :
    2 * θ + 4 * π * (∫ u in θ..(2 * π), exp (-x * cos u)) / Zvm x
    - 2 * (∫ u in (0 : ℝ)..(2 * π), exp (x * cos u) * u) / Zvm x
    - 4 * π * (∫ u in (0 : ℝ)..(2 * π), exp (x * cos u) *
        ∫ v in u..(2 * π), exp (-x * cos v)) / Zvm x ^ 2 = 2 * kappa x θ := by
  have hZ := (Zvm_pos x).ne'
  have hWZ : Wk x = Zvm x := integral_exp_neg_cos x
  have cE : Continuous fun u : ℝ => exp (x * cos u) := by fun_prop
  have cG : Continuous fun u : ℝ => exp (-x * cos u) := by fun_prop
  have cF : Continuous (F0 x) := F0_continuous x
  have tail : ∀ t : ℝ, ∫ v in t..(2 * π), exp (-x * cos v) = Wk x - F0 x t := by
    intro t
    have := intervalIntegral.integral_interval_sub_left (a := 0) (b := 2 * π) (c := t)
      (μ := volume) (f := fun v => exp (-x * cos v)) (cG.intervalIntegrable _ _) (cG.intervalIntegrable _ _)
    unfold Wk F0
    linarith
  have h2 : (∫ u in (0 : ℝ)..(2 * π), exp (x * cos u) * ∫ v in u..(2 * π), exp (-x * cos v))
      = Wk x * Zvm x - ∫ u in (0 : ℝ)..(2 * π), exp (x * cos u) * F0 x u := by
    simp_rw [tail, mul_sub]
    have i1 : IntervalIntegrable (fun u => exp (x * cos u) * Wk x) volume 0 (2 * π) :=
      (cE.mul continuous_const).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun u => exp (x * cos u) * F0 x u) volume 0 (2 * π) :=
      (cE.mul cF).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_mul_const]
    unfold Zvm; ring
  have hkb : kbar x = (∫ u in (0 : ℝ)..(2 * π), exp (x * cos u) * u) / Zvm x
      - 2 * π / (Zvm x * Wk x) * ∫ u in (0 : ℝ)..(2 * π), exp (x * cos u) * F0 x u := by
    unfold kbar
    have hW : Wk x ≠ 0 := (Wk_pos x).ne'
    have hp : ∀ u : ℝ, qa 0 x u * kfun x u = exp (x * cos u) * u / Zvm x
        - 2 * π / (Zvm x * Wk x) * (exp (x * cos u) * F0 x u) := by
      intro u
      rw [qa_zero_eq]; unfold kfun; field_simp
    simp_rw [hp]
    have i1 : IntervalIntegrable (fun u => exp (x * cos u) * u / Zvm x) volume 0 (2 * π) :=
      ((cE.mul continuous_id).div_const _).intervalIntegrable _ _
    have i2 : IntervalIntegrable
        (fun u => 2 * π / (Zvm x * Wk x) * (exp (x * cos u) * F0 x u)) volume 0 (2 * π) :=
      ((cE.mul cF).const_mul _).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_div,
      intervalIntegral.integral_const_mul]
  rw [tail, h2]
  unfold kappa
  rw [hkb]
  unfold kfun
  rw [hWZ]
  have hW : Wk x ≠ 0 := (Wk_pos x).ne'
  rw [hWZ] at hW
  field_simp
  ring

/-- **`κ_LP = 2 κ`** with `x = 2Kr₀`: hence `dq = q₀ κ_LP / 2`. -/
theorem kappaLP_eq (K r₀ θ : ℝ) : kappaLP K r₀ θ = 2 * kappa (2 * K * r₀) θ := by
  unfold kappaLP
  have := kappaLP_aux (2 * K * r₀) θ
  simpa using this

/-- `q₀ = qa 0 (2Kr₀)`. -/
theorem q0LP_eq (K r₀ θ : ℝ) : q0LP K r₀ θ = qa 0 (2 * K * r₀) θ := by
  rw [qa_zero_eq]; rfl

/-- `dq x₀ θ = q₀ θ · κ_LP θ / 2`. -/
theorem dq_eq_LP (K r₀ θ : ℝ) :
    dq (2 * K * r₀) θ = q0LP K r₀ θ * kappaLP K r₀ θ / 2 := by
  rw [dq_eq, q0LP_eq, kappaLP_eq]; ring

/-- `q 0 ω x₀ = q₀`. -/
theorem q_zero_eq_q0LP (K r₀ ω θ : ℝ) : q 0 ω (2 * K * r₀) θ = q0LP K r₀ θ := by
  rw [q_zero]; rfl

/-- **[LP, Lemma 7.1]**, for a given branch `r_δ` with `|r_δ - r₀| ≤ C₀ δ²` on `(-δ₀, δ₀)`:
uniformly in the class `i`, `|q δ (ω i) (2K r_δ) θ - q₀ θ - δ ω^i κ θ q₀ θ| ≤ C δ²`. -/
theorem lemma71_of_bound (P : Params) {r₀ δ₀ C₀ : ℝ} (hδ₀ : 0 < δ₀) (rδ : ℝ → ℝ)
    (hbound : ∀ δ ∈ Ioo (-δ₀) δ₀, |rδ δ - r₀| ≤ C₀ * δ ^ 2) :
    ∃ δ₁ > 0, ∃ C : ℝ, ∀ δ : ℝ, |δ| < δ₁ → ∀ i : Idx P.d, ∀ θ : ℝ, 0 ≤ θ → θ ≤ 2 * π →
      |q δ (P.ω i) (2 * P.K * rδ δ) θ - q0LP P.K r₀ θ
        - δ * P.ω i * kappaLP P.K r₀ θ * q0LP P.K r₀ θ| ≤ C * δ ^ 2 := by
  set M : ℝ := ∑ k, |P.ω k| with hM
  have hMω : ∀ i, |P.ω i| ≤ M := fun i =>
    Finset.single_le_sum (f := fun k => |P.ω k|) (fun k _ => abs_nonneg _) (Finset.mem_univ i)
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun k _ => abs_nonneg _
  set X : ℝ := 2 * |P.K| * (|r₀| + |C₀| * δ₀ ^ 2) with hX
  obtain ⟨C1, hC1⟩ := q_expansion X
  obtain ⟨C2, hC2⟩ := q_lipschitz X
  refine ⟨min δ₀ (1 / (2 * M + 2)), lt_min hδ₀ (by positivity),
    |C2| * (2 * |P.K| * |C₀|) + |C1| * M ^ 2, fun δ hδ i θ h0 h1 => ?_⟩
  have hδ' : |δ| < δ₀ := lt_of_lt_of_le hδ (min_le_left _ _)
  have hδ'' : |δ| < 1 / (2 * M + 2) := lt_of_lt_of_le hδ (min_le_right _ _)
  have hmem : δ ∈ Ioo (-δ₀) δ₀ := abs_lt.mp hδ'
  have hb := hbound δ hmem
  have hsq : δ ^ 2 ≤ δ₀ ^ 2 := by
    rw [← sq_abs δ]; exact pow_le_pow_left₀ (abs_nonneg _) hδ'.le 2
  have hrd : |rδ δ - r₀| ≤ |C₀| * δ ^ 2 :=
    hb.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _))
  have ha : |2 * δ * P.ω i| ≤ 1 := by
    have h2 : |2 * δ * P.ω i| ≤ 2 * |δ| * M := by
      rw [abs_mul, abs_mul, abs_two]
      exact mul_le_mul_of_nonneg_left (hMω i) (by positivity)
    have h3 : |δ| * (2 * M + 2) < 1 := by
      rwa [lt_div_iff₀ (by positivity)] at hδ''
    nlinarith [abs_nonneg δ]
  have hx0 : |2 * P.K * r₀| ≤ X := by
    rw [hX, abs_mul, abs_mul, abs_two]
    have : 0 ≤ |C₀| * δ₀ ^ 2 := by positivity
    nlinarith [abs_nonneg P.K, abs_nonneg r₀]
  have hxδ : |2 * P.K * rδ δ| ≤ X := by
    rw [hX, abs_mul, abs_mul, abs_two]
    have h1 : |rδ δ| ≤ |r₀| + |C₀| * δ₀ ^ 2 := by
      calc |rδ δ| = |(rδ δ - r₀) + r₀| := by ring_nf
        _ ≤ |rδ δ - r₀| + |r₀| := abs_add_le _ _
        _ ≤ |C₀| * δ ^ 2 + |r₀| := by linarith
        _ ≤ _ := by nlinarith [abs_nonneg C₀]
    nlinarith [abs_nonneg P.K]
  have hl := hC2 δ (P.ω i) (2 * P.K * rδ δ) (2 * P.K * r₀) θ ha hxδ hx0 h0 h1
  have he := hC1 δ (P.ω i) (2 * P.K * r₀) θ ha hx0 h0 h1
  rw [q_zero_eq_q0LP] at he
  have hdq : 2 * δ * P.ω i * dq (2 * P.K * r₀) θ =
      δ * P.ω i * kappaLP P.K r₀ θ * q0LP P.K r₀ θ := by
    rw [dq_eq_LP]; ring
  rw [hdq] at he
  have hdiff : |2 * P.K * rδ δ - 2 * P.K * r₀| ≤ 2 * |P.K| * |C₀| * δ ^ 2 := by
    rw [← mul_sub, abs_mul, abs_mul, abs_two]
    calc 2 * |P.K| * |rδ δ - r₀| ≤ 2 * |P.K| * (|C₀| * δ ^ 2) :=
          mul_le_mul_of_nonneg_left hrd (by positivity)
      _ = _ := by ring
  have hl2 : |q δ (P.ω i) (2 * P.K * rδ δ) θ - q δ (P.ω i) (2 * P.K * r₀) θ|
      ≤ |C2| * (2 * |P.K| * |C₀|) * δ ^ 2 := by
    refine hl.trans ?_
    calc C2 * |2 * P.K * rδ δ - 2 * P.K * r₀| ≤ |C2| * |2 * P.K * rδ δ - 2 * P.K * r₀| :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _)
      _ ≤ |C2| * (2 * |P.K| * |C₀| * δ ^ 2) := mul_le_mul_of_nonneg_left hdiff (abs_nonneg _)
      _ = _ := by ring
  have he2 : |q δ (P.ω i) (2 * P.K * r₀) θ - q0LP P.K r₀ θ
      - δ * P.ω i * kappaLP P.K r₀ θ * q0LP P.K r₀ θ| ≤ |C1| * M ^ 2 * δ ^ 2 := by
    refine he.trans ?_
    have : (δ * P.ω i) ^ 2 ≤ M ^ 2 * δ ^ 2 := by
      have h := pow_le_pow_left₀ (abs_nonneg _) (hMω i) 2
      rw [sq_abs] at h
      nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg δ)]
    calc C1 * (δ * P.ω i) ^ 2 ≤ |C1| * (δ * P.ω i) ^ 2 :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
      _ ≤ |C1| * (M ^ 2 * δ ^ 2) := mul_le_mul_of_nonneg_left this (abs_nonneg _)
      _ = _ := by ring
  calc _ = |(q δ (P.ω i) (2 * P.K * rδ δ) θ - q δ (P.ω i) (2 * P.K * r₀) θ) +
        (q δ (P.ω i) (2 * P.K * r₀) θ - q0LP P.K r₀ θ
          - δ * P.ω i * kappaLP P.K r₀ θ * q0LP P.K r₀ θ)| := by ring_nf
    _ ≤ _ := abs_add_le _ _
    _ ≤ _ := by linarith

/-- **Vector form** of [LP, Lemma 7.1]: the sup-norm over the finitely many classes of the error
is at most `C δ²`. -/
theorem lemma71_of_bound_vec (P : Params) {r₀ δ₀ C₀ : ℝ} (hδ₀ : 0 < δ₀) (rδ : ℝ → ℝ)
    (hbound : ∀ δ ∈ Ioo (-δ₀) δ₀, |rδ δ - r₀| ≤ C₀ * δ ^ 2) :
    ∃ δ₁ > 0, ∃ C : ℝ, ∀ δ : ℝ, |δ| < δ₁ → ∀ θ : ℝ, 0 ≤ θ → θ ≤ 2 * π →
      ‖fun i : Idx P.d => q δ (P.ω i) (2 * P.K * rδ δ) θ - q0LP P.K r₀ θ
        - δ * P.ω i * kappaLP P.K r₀ θ * q0LP P.K r₀ θ‖ ≤ C * δ ^ 2 := by
  obtain ⟨δ₁, hδ₁, C, hC⟩ := lemma71_of_bound P hδ₀ rδ hbound
  refine ⟨δ₁, hδ₁, |C|, fun δ hδ θ h0 h1 => ?_⟩
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  rw [Real.norm_eq_abs]
  exact (hC δ hδ i θ h0 h1).trans
    (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _))

/-- **[LP, Lemma 7.1]** with the branch of `exists_branch_C2`. -/
theorem lemma71 (P : Params) (hK : 1 < P.K) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ = Ψ (2 * P.K * r₀) ∧ ∃ δ₀ > 0, ∃ rδ : ℝ → ℝ, rδ 0 = r₀ ∧
      (∀ δ ∈ Ioo (-δ₀) δ₀, 0 < rδ δ ∧ rδ δ = Ψδ P δ (2 * P.K * rδ δ)) ∧
      ∃ δ₁ > 0, ∃ C : ℝ, ∀ δ : ℝ, |δ| < δ₁ → ∀ i : Idx P.d, ∀ θ : ℝ, 0 ≤ θ → θ ≤ 2 * π →
        |q δ (P.ω i) (2 * P.K * rδ δ) θ - q0LP P.K r₀ θ
          - δ * P.ω i * kappaLP P.K r₀ θ * q0LP P.K r₀ θ| ≤ C * δ ^ 2 := by
  obtain ⟨r₀, hr₀, hfix, δ₀, hδ₀, rδ, h0, -, hr, -, C₀, hC₀⟩ := exists_branch_C2 P hK
  obtain ⟨δ₁, hδ₁, C, hC⟩ := lemma71_of_bound P hδ₀ rδ hC₀
  exact ⟨r₀, hr₀, hfix, δ₀, hδ₀, rδ, h0, hr, δ₁, hδ₁, C, hC⟩

/-- **[LP, Lemma 7.1]**, vector form, with the branch of `exists_branch_C2`. -/
theorem lemma71_vec (P : Params) (hK : 1 < P.K) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ = Ψ (2 * P.K * r₀) ∧ ∃ δ₀ > 0, ∃ rδ : ℝ → ℝ, rδ 0 = r₀ ∧
      (∀ δ ∈ Ioo (-δ₀) δ₀, 0 < rδ δ ∧ rδ δ = Ψδ P δ (2 * P.K * rδ δ)) ∧
      ∃ δ₁ > 0, ∃ C : ℝ, ∀ δ : ℝ, |δ| < δ₁ → ∀ θ : ℝ, 0 ≤ θ → θ ≤ 2 * π →
        ‖fun i : Idx P.d => q δ (P.ω i) (2 * P.K * rδ δ) θ - q0LP P.K r₀ θ
          - δ * P.ω i * kappaLP P.K r₀ θ * q0LP P.K r₀ θ‖ ≤ C * δ ^ 2 := by
  obtain ⟨r₀, hr₀, hfix, δ₀, hδ₀, rδ, h0, -, hr, -, C₀, hC₀⟩ := exists_branch_C2 P hK
  obtain ⟨δ₁, hδ₁, C, hC⟩ := lemma71_of_bound_vec P hδ₀ rδ hC₀
  exact ⟨r₀, hr₀, hfix, δ₀, hδ₀, rδ, h0, hr, δ₁, hδ₁, C, hC⟩

end Kuramoto
