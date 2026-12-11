module

public import KuramotoLean.T1.PerturbProfile

/-! # T1-6: perturbation of the Fourier generators along the stationary branch -/

@[expose] public section

noncomputable section

open Real
open scoped ComplexConjugate

namespace Kuramoto.T1

variable {P : Params}

private def driftBand (P : Params) : Hd P →L[ℂ] Hd P :=
  mapHk fun k => (P.ω k : ℂ) • ContinuousLinearMap.id ℂ L2

private def upBand (P : Params) (τ : ℝ) : Hd P →L[ℂ] Hd P :=
  mapHk fun _ => (mult (fun n => (wUp τ n : ℂ)) _ (norm_wUp_le τ)).comp shiftUp

private def downBand (P : Params) (τ : ℝ) : Hd P →L[ℂ] Hd P :=
  mapHk fun _ => (mult (fun n => (wDown τ n : ℂ)) _ (norm_wDown_le τ)).comp shiftDown

private abbrev bandPart (Q : Prof P) (δ : ℝ) (ε : ℂ) (hε : ‖ε‖ = 1) (τ : ℝ) :=
  mapHk fun k => Q.bandG δ ε hε τ k

private lemma bandPart_eq (Q : Prof P) (δ : ℝ) (ε : ℂ) (hε : ‖ε‖ = 1) (τ : ℝ) :
    bandPart Q δ ε hε τ = (ε * (δ : ℂ)) • driftBand P +
      (ε * Q.g1) • upBand P τ + (ε * Q.gm1) • downBand P τ := by
  ext u k n
  change Q.bandG δ ε hε τ k (u k) n = _
  rw [Prof.bandG_apply]
  simp only [add_apply, smul_apply, hd_add_apply,
    hd_smulC_apply, driftBand, upBand, downBand, mapHk_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mult_apply,
    shiftUp_apply, shiftDown_apply, Complex.ofReal_mul]
  by_cases hn : n = 0 <;> simp [hn] <;> ring

private lemma norm_Mq_sub_le (Q R : Prof P) {M : ℝ}
    (hq : ∀ k m, ‖Q.qc k m - R.qc k m‖ ≤ M) : ‖Q.Mq - R.Mq‖ ≤ M := by
  simp only [Prof.Mq, ← Finset.sum_sub_distrib, ← mul_sub]
  calc
    _ ≤ _ := norm_sum_le _ _
    _ ≤ ∑ k, P.lam k * M := Finset.sum_le_sum fun k _ => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (P.lam_pos k)]
      exact mul_le_mul_of_nonneg_left (hq k 1) (P.lam_pos k).le
    _ = _ := by rw [← Finset.sum_mul, P.sum_lam, one_mul]

private lemma norm_bandPart_sub (Q R : Prof P) (δ : ℝ) (ε : ℂ) (hε : ‖ε‖ = 1) (τ C : ℝ)
    (hq : ∀ k m, ‖Q.qc k m - R.qc k m‖ ≤ C * |δ|) :
    ‖bandPart Q δ ε hε τ - bandPart R 0 ε hε τ‖ ≤
      (‖driftBand P‖ + |Prof.κ P| * C * (‖upBand P τ‖ + ‖downBand P τ‖)) * |δ| := by
  have hm := norm_Mq_sub_le Q R hq
  have hp : ‖ε * Q.g1 - ε * R.g1‖ ≤ |Prof.κ P| * (C * |δ|) := by
    simp only [Prof.g1, ← mul_sub, norm_mul, hε, Complex.norm_I, Complex.norm_real,
      Real.norm_eq_abs, one_mul]
    exact mul_le_mul_of_nonneg_left hm (abs_nonneg _)
  have hn : ‖ε * Q.gm1 - ε * R.gm1‖ ≤ |Prof.κ P| * (C * |δ|) := by
    simp only [Prof.gm1, ← mul_sub, ← map_sub, norm_mul, hε, norm_neg, Complex.norm_I,
      Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs, one_mul]
    exact mul_le_mul_of_nonneg_left hm (abs_nonneg _)
  have hzero : (0 : ℂ) • driftBand P = 0 := by ext x : 1; simp
  rw [bandPart_eq, bandPart_eq, Complex.ofReal_zero, mul_zero, hzero, zero_add]
  have he {A B D E F : Hd P →L[ℂ] Hd P} : A + B + D - (E + F) = A + (B-E) + (D-F) := by abel
  have hsub (x y : ℂ) (A : Hd P →L[ℂ] Hd P) : x • A - y • A = (x-y) • A := by
    ext u : 1; simp [sub_smul]
  rw [he, hsub, hsub]
  calc
    _ ≤ ‖(ε * (δ : ℂ)) • driftBand P‖ + ‖(ε * Q.g1 - ε * R.g1) • upBand P τ‖ +
      ‖(ε * Q.gm1 - ε * R.gm1) • downBand P τ‖ := (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ |δ| * ‖driftBand P‖ + (|Prof.κ P| * (C * |δ|)) * ‖upBand P τ‖ +
       (|Prof.κ P| * (C * |δ|)) * ‖downBand P τ‖ := by
      simp only [norm_smul, norm_mul ε (δ : ℂ), hε, one_mul, Complex.norm_real, Real.norm_eq_abs]
      gcongr
    _ = _ := by ring

/-- The two shifted coefficient vectors enter each finite-rank term with a fixed
classwise multiplier. The bound is uniform over both signs. -/
private lemma norm_class_sub_le {x y : Hd P} (d : Idx P.d → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ k, ‖x k - y k‖ ≤ d k * M) :
    ‖x-y‖ ≤ sqrt (∑ k, d k ^ 2) * M := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Finset.sum_mul]
  exact Finset.sum_le_sum fun k _ => (pow_le_pow_left₀ (norm_nonneg _) (h k) 2).trans_eq (mul_pow _ _ _)

private lemma norm_weighted_pair_add {a b c d : L2} (z : ℂ) {M : ℝ}
    (hac : ‖a-c‖ ≤ M) (hbd : ‖b-d‖ ≤ M) :
    ‖z • (a+b) - z • (c+d)‖ ≤ (2 * ‖z‖) * M := by
  rw [← smul_sub, show a+b-(c+d) = (a-c)+(b-d) by abel, norm_smul]
  have h := (norm_add_le (a-c) (b-d)).trans (add_le_add hac hbd)
  exact (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans_eq (by ring)

private lemma norm_weighted_pair_sub {a b c d : L2} (z : ℂ) {M : ℝ}
    (hac : ‖a-c‖ ≤ M) (hbd : ‖b-d‖ ≤ M) :
    ‖z • (a-b) - z • (c-d)‖ ≤ (2 * ‖z‖) * M := by
  rw [← smul_sub, show a-b-(c-d) = (a-c)-(b-d) by abel, norm_smul]
  exact (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add hac hbd))
    (norm_nonneg _)).trans_eq (by ring)

private lemma rank_right_sub (f : Hd P →L[ℝ] ℝ) (x y : Hd P) :
    ‖f.smulRight x - f.smulRight y‖ = ‖f‖ * ‖x - y‖ := by
  have he : f.smulRight x - f.smulRight y = f.smulRight (x - y) := by
    ext z : 1
    simp [smul_sub]
  rw [he, ContinuousLinearMap.norm_smulRight_apply]

private lemma rank_left_sub (x y z : Hd P) :
    ‖(innerSL ℝ x).smulRight z - (innerSL ℝ y).smulRight z‖ = ‖x - y‖ * ‖z‖ := by
  have he : (innerSL ℝ x).smulRight z - (innerSL ℝ y).smulRight z =
      (innerSL ℝ (x - y)).smulRight z := by
    ext v : 1
    simp [sub_smul]
  rw [he, ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm]

private lemma norm_three_sub {E : Type*} [SeminormedAddCommGroup E] (a b c d e f : E) :
    ‖a + b + c - (d + e + f)‖ ≤ ‖a-d‖ + ‖b-e‖ + ‖c-f‖ := by
  rw [show a+b+c-(d+e+f) = (a-d)+(b-e)+(c-f) by abel]
  exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)

private lemma norm_bandPart_sub_real (Q R : Prof P) (δ : ℝ) (ε : ℂ) (hε : ‖ε‖ = 1) (τ C : ℝ)
    (hq : ∀ k m, ‖Q.qc k m - R.qc k m‖ ≤ C * |δ|) :
    ‖(bandPart Q δ ε hε τ).restrictScalars ℝ - (bandPart R 0 ε hε τ).restrictScalars ℝ‖ ≤
      (‖driftBand P‖ + |Prof.κ P| * C * (‖upBand P τ‖ + ‖downBand P τ‖)) * |δ| := by
  change ‖(bandPart Q δ ε hε τ - bandPart R 0 ε hε τ).restrictScalars ℝ‖ ≤ _
  rw [ContinuousLinearMap.norm_restrictScalars]
  exact norm_bandPart_sub Q R δ ε hε τ C hq

private def bandBound (P : Params) (τ C : ℝ) :=
  ‖driftBand P‖ + |Prof.κ P| * C * (‖upBand P τ‖ + ‖downBand P τ‖)

private def weightBound (a : Idx P.d → ℂ) :=
  sqrt (∑ k, (2 * ‖a k‖) ^ 2)

/-- Lipschitz bound in operator norm for the forward perturbation on each
nonpositive Sobolev level, uniformly for disorder in a fixed branch interval. -/
theorem Bop_perturbation_stBranch (P : Params) (hK : 1 < P.K) :
    let B := stBranch P hK
    ∃ η > (0 : ℝ), ∀ s : ℝ, s ≤ 0 → ∃ A > (0 : ℝ), ∀ δ : ℝ, |δ| < η →
      ‖(profRot (P := P) δ (B.rδ δ) 0).Bop δ s - (profRot (P := P) 0 B.r₀ 0).Bop 0 s‖ ≤
        A * |δ| := by
  let B := stBranch P hK
  obtain ⟨η, hη, C, hC, hprof⟩ := profile_perturbation_stBranch P hK
  refine ⟨η, hη, fun s hs => ?_⟩
  let a (k : Idx P.d) : ℂ := ((Prof.κ P * sqrt (P.lam k) : ℝ) : ℂ)
  let b (k : Idx P.d) : ℂ := a k * Complex.I
  let E := innerSL ℝ (evec P)
  let F := innerSL ℝ (Complex.I • evec P)
  let A := bandBound P s C + (‖E‖ * weightBound a + ‖F‖ * weightBound b) * C
  refine ⟨|A| + 1, by positivity, fun δ hδ => ?_⟩
  let Q := profRot (P := P) δ (B.rδ δ) 0
  let R := profRot (P := P) 0 B.r₀ 0
  obtain ⟨hq, hv⟩ := hprof δ hδ
  have hM : 0 ≤ C * |δ| := by positivity
  have hRe : ‖Q.wRe s - R.wRe s‖ ≤ weightBound a * (C * |δ|) :=
    norm_class_sub_le (fun k => 2 * ‖a k‖) hM (fun k =>
      norm_weighted_pair_sub (a k) (hv s hs (-1) k) (hv s hs 1 k))
  have hIm : ‖Q.wIm s - R.wIm s‖ ≤ weightBound b * (C * |δ|) :=
    norm_class_sub_le (fun k => 2 * ‖b k‖) hM (fun k =>
      norm_weighted_pair_add (b k) (hv s hs (-1) k) (hv s hs 1 k))
  change ‖Q.Bop δ s - R.Bop 0 s‖ ≤ _
  refine (norm_three_sub _ _ _ _ _ _).trans ?_
  rw [rank_right_sub, rank_right_sub]
  calc
    _ ≤ bandBound P s C * |δ| + ‖E‖ * (weightBound a * (C * |δ|)) +
        ‖F‖ * (weightBound b * (C * |δ|)) :=
      add_le_add (add_le_add (norm_bandPart_sub_real Q R δ (-Complex.I) (by simp) s C hq)
        (mul_le_mul_of_nonneg_left hRe (norm_nonneg _))) (mul_le_mul_of_nonneg_left hIm (norm_nonneg _))
    _ = A * |δ| := by dsimp [A]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [le_abs_self A]) (abs_nonneg _)

/-- Lipschitz bound in operator norm for the adjoint perturbation on each
Sobolev level at least one, in particular from H¹ to L². -/
theorem Badj_perturbation_stBranch (P : Params) (hK : 1 < P.K) :
    let B := stBranch P hK
    ∃ η > (0 : ℝ), ∀ s : ℝ, 1 ≤ s → ∃ A > (0 : ℝ), ∀ δ : ℝ, |δ| < η →
      ‖(profRot (P := P) δ (B.rδ δ) 0).Badj δ s - (profRot (P := P) 0 B.r₀ 0).Badj 0 s‖ ≤
        A * |δ| := by
  let B := stBranch P hK
  obtain ⟨η, hη, C, hC, hprof⟩ := profile_perturbation_stBranch P hK
  refine ⟨η, hη, fun s hs => ?_⟩
  let a (k : Idx P.d) : ℂ := (sqrt (P.lam k) : ℂ) * (-Complex.I / 2)
  let b (k : Idx P.d) : ℂ := ((-(sqrt (P.lam k)) / 2 : ℝ) : ℂ)
  let E := (((-2 * Prof.κ P : ℝ) : ℂ)) • (Complex.I • evec P)
  let F := (((-2 * Prof.κ P : ℝ) : ℂ)) • evec P
  let A := bandBound P (s-1) C + (weightBound a * ‖E‖ + weightBound b * ‖F‖) * C
  refine ⟨|A| + 1, by positivity, fun δ hδ => ?_⟩
  let Q := profRot (P := P) δ (B.rδ δ) 0
  let R := profRot (P := P) 0 B.r₀ 0
  obtain ⟨hq, hv⟩ := hprof δ hδ
  have hM : 0 ≤ C * |δ| := by positivity
  have hs' : 1 - s ≤ 0 := by linarith
  have hc : ‖Q.Yc s - R.Yc s‖ ≤ weightBound a * (C * |δ|) :=
    norm_class_sub_le (fun k => 2 * ‖a k‖) hM (fun k =>
      norm_weighted_pair_add (a k) (hv _ hs' (-1) k) (hv _ hs' 1 k))
  have hd : ‖Q.Ys s - R.Ys s‖ ≤ weightBound b * (C * |δ|) :=
    norm_class_sub_le (fun k => 2 * ‖b k‖) hM (fun k =>
      norm_weighted_pair_sub (b k) (hv _ hs' (-1) k) (hv _ hs' 1 k))
  change ‖Q.Badj δ s - R.Badj 0 s‖ ≤ _
  refine (norm_three_sub _ _ _ _ _ _).trans ?_
  rw [rank_left_sub, rank_left_sub]
  calc
    _ ≤ bandBound P (s-1) C * |δ| + (weightBound a * (C * |δ|)) * ‖E‖ +
        (weightBound b * (C * |δ|)) * ‖F‖ :=
      add_le_add (add_le_add (norm_bandPart_sub_real Q R δ Complex.I (by simp) (s-1) C hq)
        (mul_le_mul_of_nonneg_right hc (norm_nonneg _))) (mul_le_mul_of_nonneg_right hd (norm_nonneg _))
    _ = A * |δ| := by dsimp [A]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [le_abs_self A]) (abs_nonneg _)

end Kuramoto.T1
