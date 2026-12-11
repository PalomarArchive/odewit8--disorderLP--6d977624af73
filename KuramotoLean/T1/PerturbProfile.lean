module

public import KuramotoLean.T1.SpectrumEnergyOrbit
public import KuramotoLean.T1.SpectrumLeftMode

/-! # T1-6: variation of the stationary profile along the synchronized branch -/

@[expose] public section

noncomputable section

open Real Set MeasureTheory intervalIntegral AddCircle

namespace Kuramoto.T1

/-- The order-one change in the stationary density is uniform over all disorder classes. -/
theorem qvec_perturbation_stBranch (P : Params) (hK : 1 < P.K) :
    let B := stBranch P hK
    ∃ η > (0 : ℝ), ∃ C > (0 : ℝ), ∀ δ : ℝ, |δ| < η → ∀ k θ,
      θ ∈ Icc (0 : ℝ) (2 * π) →
      |qvec P δ (2 * P.K * B.rδ δ) k θ - qvec P 0 (2 * P.K * B.r₀) k θ| ≤ C * |δ| := by
  let B := stBranch P hK
  obtain ⟨hb, _, _, _, _, hbd⟩ := stBranch_spec P hK
  obtain ⟨η, hη, E, herr⟩ := lemma71_of_bound P hb B.rδ hbd
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π)).exists_bound_of_continuousOn
    ((continuous_kappaLP P.K B.r₀).mul (continuous_q0LP P.K B.r₀)).continuousOn
  let A := ∑ k, |P.ω k|
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨min η 1, lt_min hη one_pos, 1 + |E| + A * |M|, by positivity, ?_⟩
  intro δ hδ k θ hθ
  have he := herr δ (lt_of_lt_of_le hδ (min_le_left _ _)) k θ hθ.1 hθ.2
  have hδ1 : |δ| ≤ 1 := hδ.le.trans (min_le_right _ _)
  have he' : E * δ ^ 2 ≤ |E| * |δ| := by
    calc E * δ ^ 2 ≤ |E| * δ ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
      _ ≤ |E| * |δ| := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        nlinarith [sq_abs δ, mul_le_mul_of_nonneg_left hδ1 (abs_nonneg δ)]
  have hw : |P.ω k| ≤ A := Finset.single_le_sum (f := fun i => |P.ω i|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ k)
  have hprod : |kappaLP P.K B.r₀ θ * q0LP P.K B.r₀ θ| ≤ |M| :=
    (hM θ hθ).trans (le_abs_self _)
  have hlin : |δ * P.ω k * kappaLP P.K B.r₀ θ * q0LP P.K B.r₀ θ| ≤ |δ| * (A * |M|) := by
    rw [show δ * P.ω k * kappaLP P.K B.r₀ θ * q0LP P.K B.r₀ θ =
      δ * (P.ω k * (kappaLP P.K B.r₀ θ * q0LP P.K B.r₀ θ)) by ring, abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hw hprod (abs_nonneg _) hA) (abs_nonneg _)
  change |q δ (P.ω k) (2 * P.K * B.rδ δ) θ - q 0 (P.ω k) (2 * P.K * B.r₀) θ| ≤ _
  rw [q_zero_eq_q0LP]
  have htri := abs_sub_le (q δ (P.ω k) (2 * P.K * B.rδ δ) θ - q0LP P.K B.r₀ θ)
    (δ * P.ω k * kappaLP P.K B.r₀ θ * q0LP P.K B.r₀ θ) 0
  simp only [sub_zero] at htri
  nlinarith only [htri, he.trans he', hlin, abs_nonneg δ]

/-- The synchronized tangent changes by order `|δ|` in the level-minus-one norm. -/
theorem dqfun_perturbation_stBranch (P : Params) (hK : 1 < P.K) :
    let B := stBranch P hK
    ∃ η > (0 : ℝ), ∃ C > (0 : ℝ), ∀ δ : ℝ, |δ| < η →
      ‖funH P (-1) (dqfun P δ (B.rδ δ)) (smoothPer_dqvec δ _) -
        funH P (-1) (dqfun P 0 B.r₀) (smoothPer_dqvec 0 _)‖ ≤ C * |δ| := by
  let B := stBranch P hK
  obtain ⟨η, hη, C, hC, h⟩ := qvec_perturbation_stBranch P hK
  refine ⟨η, hη, C, hC, fun δ hδ => ?_⟩
  let hd := smoothPer_qvec (P := P) δ (2 * P.K * B.rδ δ)
  let hz := smoothPer_qvec (P := P) 0 (2 * P.K * B.r₀)
  have he (d r : ℝ) :
      funH P (-1) (dqfun P d r) (smoothPer_dqvec d _) =
        mapH P Kuramoto.deriv (funH P 0 _ (smoothPer_qvec d (2 * P.K * r))) :=
    by
      rw [← show (0 : ℝ) - 1 = -1 by norm_num]
      exact funH_deriv (smoothPer_qvec (P := P) d (2 * P.K * r)) 0
  rw [he, he, ← map_sub, ← funH_sub hd hz]
  apply (Nonlin.norm_mapH_le P _ 1 zero_le_one (fun x => by rw [norm_deriv, one_mul]) _).trans
  rw [one_mul]
  exact norm_funH_zero_le P _ (h δ hδ)

/-- The perturbed tangent continues to pair nontrivially with the base left eigenvector. -/
theorem dqfun_base_pair_near (P : Params) (hK : 1 < P.K) :
    let B := stBranch P hK
    let D := (SpecEnergy.v0Data_zero P hK).prof
    ∃ η > (0 : ℝ), ∀ δ : ℝ, |δ| < η →
      1 / 2 ≤ D.pCLM (-1) 0 (funH P (-1) (dqfun P δ (B.rδ δ)) (smoothPer_dqvec δ _)) := by
  let B := stBranch P hK
  let D := (SpecEnergy.v0Data_zero P hK).prof
  let p := D.pCLM (-1) 0
  obtain ⟨η, hη, C, hC, h⟩ := dqfun_perturbation_stBranch P hK
  have hn := norm_nonneg p
  refine ⟨min η (1 / (2 * (‖p‖ * C + 1))), lt_min hη (by positivity), fun δ hδ => ?_⟩
  let d := funH P (-1) (dqfun P δ (B.rδ δ)) (smoothPer_dqvec δ _)
  have he : p (D.dq (-1)) = 1 := by
    have := D.pCLM_dq (s := -1) le_rfl 0
    simpa only [rotH_zero, ContinuousLinearMap.id_apply] using this
  have hh : ‖p (d - D.dq (-1))‖ ≤ ‖p‖ * (C * |δ|) :=
    (p.le_opNorm _).trans (mul_le_mul_of_nonneg_left (h δ (lt_of_lt_of_le hδ (min_le_left _ _))) hn)
  have hd : |δ| * (2 * (‖p‖ * C + 1)) < 1 :=
    (lt_div_iff₀ (by positivity)).mp (lt_of_lt_of_le hδ (min_le_right _ _))
  rw [map_sub, he, Real.norm_eq_abs] at hh
  change 1 / 2 ≤ p d
  nlinarith only [neg_le_abs (p d - 1), hh, hd, abs_nonneg δ]

/-- Parseval for an arbitrary translated half-line of modes, with a nonpositive Sobolev weight. -/
private lemma vecS_sub_le {P : Params} {u v : Idx P.d → ℝ → ℝ}
    (hu : SmoothPer P u) (hv : SmoothPer P v) (k : Idx P.d) {M : ℝ}
    (hb : ∀ θ ∈ Icc (0 : ℝ) (2 * π), |u k θ - v k θ| ≤ M)
    {τ : ℝ} (hτ : τ ≤ 0) (j : ℤ) :
    ‖(Prof.ofSmooth hu).vecS τ j k - (Prof.ofSmooth hv).vecS τ j k‖ ≤ M := by
  let f := fun θ => u k θ - v k θ
  have hf : SPer f := (hu k).sub (hv k)
  let a := (Prof.ofSmooth hu).vecS τ j k - (Prof.ofSmooth hv).vecS τ j k
  let ι := fun n : ℕ => (n : ℤ) + 1 + j
  have hι : Function.Injective ι := by
    intro m n h
    dsimp [ι] at h
    omega
  have hM : 0 ≤ M := (abs_nonneg _).trans (hb 0 ⟨le_rfl, by positivity⟩)
  have hpt (n : ℕ) : ‖a n‖ ^ 2 ≤ ‖fc f (ι n)‖ ^ 2 := by
    apply pow_le_pow_left₀ (norm_nonneg _)
    change ‖((freq n ^ τ : ℝ) : ℂ) * fc (u k) (ι n) -
      ((freq n ^ τ : ℝ) : ℂ) * fc (v k) (ι n)‖ ≤ _
    rw [← mul_sub, ← fc_sub (hu k).cont (hv k).cont, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (freq_pos n).le _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.rpow_le_one_of_one_le_of_nonpos (one_le_freq n) hτ)
  have : Fact (0 < 2 * π) := ⟨by positivity⟩
  let g := ContinuousMap.toLp (E := ℂ) 2 (haarAddCircle (T := 2 * π)) ℂ (circC hf)
  have hs := hasSum_sq_fourierCoeff (T := 2 * π) g
  have hc (i : ℤ) : fourierCoeff g i = fc f i := by
    rw [show g = _ from rfl, fourierCoeff_toLp, fourierCoeff_circC]
  simp_rw [hc] at hs
  have hsum := hs.summable
  apply (sq_le_sq₀ (norm_nonneg _) hM).mp
  change ‖a‖ ^ 2 ≤ _
  rw [norm_sq_eq_tsum]
  calc
    _ ≤ ∑' i : ℤ, ‖fc f i‖ ^ 2 :=
      (summable_norm_sq a).tsum_le_tsum_of_inj ι hι (fun _ _ => by positivity) hpt hsum
    _ = _ := hs.tsum_eq
    _ ≤ M ^ 2 := by
      have hae := ContinuousMap.coeFn_toLp (E := ℂ) (p := 2)
        (μ := haarAddCircle (T := 2 * π)) (𝕜 := ℂ) (circC hf)
      have hbound : ∀ᵐ t ∂(haarAddCircle (T := 2 * π)), ‖g t‖ ^ 2 ≤ M ^ 2 := by
        filter_upwards [hae] with t ht
        rw [show g t = circC hf t from ht]
        obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective t
        obtain ⟨x, hx, hxy⟩ := hf.per.exists_mem_Ico₀ (by positivity) y
        apply pow_le_pow_left₀ (norm_nonneg _)
        simp only [circC, ContinuousMap.coe_mk, circFun_coe, Complex.norm_real, Real.norm_eq_abs]
        rw [hxy]
        exact hb x ⟨hx.1, hx.2.le⟩
      have h := norm_integral_le_of_norm_le_const (μ := haarAddCircle (T := 2 * π))
        (C := M ^ 2) (f := fun t => ‖g t‖ ^ 2)
        (by filter_upwards [hbound] with t ht; rwa [Real.norm_eq_abs, abs_of_nonneg (by positivity)])
      exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using h)

/-- The coefficient and shifted-vector estimates required by the two linearized operators. -/
theorem profile_perturbation_stBranch (P : Params) (hK : 1 < P.K) :
    let B := stBranch P hK
    ∃ η > (0 : ℝ), ∃ C > (0 : ℝ), ∀ δ : ℝ, |δ| < η →
      let Q := profRot (P := P) δ (B.rδ δ) 0
      let Q₀ := profRot (P := P) 0 B.r₀ 0
      (∀ k m, ‖Q.qc k m - Q₀.qc k m‖ ≤ C * |δ|) ∧
        (∀ τ : ℝ, τ ≤ 0 → ∀ (j : ℤ) (k : Idx P.d),
          ‖Q.vecS τ j k - Q₀.vecS τ j k‖ ≤ C * |δ|) := by
  let B := stBranch P hK
  obtain ⟨η, hη, C, hC, h⟩ := qvec_perturbation_stBranch P hK
  refine ⟨η, hη, C, hC, fun δ hδ => ?_⟩
  let Q := profRot (P := P) δ (B.rδ δ) 0
  let Q₀ := profRot (P := P) 0 B.r₀ 0
  have hvec (τ : ℝ) (hτ : τ ≤ 0) (j : ℤ) (k : Idx P.d) :
      ‖Q.vecS τ j k - Q₀.vecS τ j k‖ ≤ C * |δ| := by
    dsimp only [Q, Q₀]
    rw [profRot_zero_phase, profRot_zero_phase]
    exact vecS_sub_le _ _ k (h δ hδ k) hτ j
  refine ⟨fun k m => ?_, hvec⟩
  let a := Q.vecS 0 (m - 1) k - Q₀.vecS 0 (m - 1) k
  have hn := (lp.norm_apply_le_norm (by norm_num) a 0).trans (hvec 0 le_rfl _ k)
  simpa [a, Prof.vecS_apply, lp.coeFn_sub, Pi.sub_apply] using hn

end Kuramoto.T1
