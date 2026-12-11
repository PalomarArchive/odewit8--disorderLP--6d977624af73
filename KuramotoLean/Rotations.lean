module

public import KuramotoLean.NonlinearTerms
public import KuramotoLean.WeakForm

/-!
# Rotation covariance of `D_N`, `R_N` and the weak form at a general phase (blocks A4, D3)

Luçon–Poquet, arXiv:1505.00497, §2.2 (`eq:D`, `eq:R`) and §5: all the estimates are proved at
phase `ψ = 0` and transported to `ψ` by the rotation `R_ψ` (`rotH`).

* `DN_rot`: `D_{N,ψ,δ} = R_ψ D_{N,0,δ}`.
* `RN_rot`: `R_{N,ψ,δ}(R_ψ ν) = R_ψ R_{N,0,δ}(ν)`.
* `stationary_rotv`, `weak_form_rotv`: the weak formulation (`eq:using_qi_stat` and the
  martingale decomposition behind `eq:mild_nu_n`) for the rotated profile `q_ψ = q(· - ψ)`.
-/

@[expose] public section

noncomputable section

open Real MeasureTheory intervalIntegral
open scoped ComplexConjugate NNReal

namespace Kuramoto

namespace Nonlin

variable (P : Params)

lemma rotv_zero (v : Idx P.d → ℝ → ℝ) : rotv P 0 v = v := by
  funext k t; simp [rotv]

/-! ## Rotation of the mode-one moments -/

lemma rotH_mode_zero (ψ : ℝ) (u : Hd P) (k : Idx P.d) :
    (WithLp.ofLp (rotH P ψ u) k) 0 = Complex.exp (((-ψ : ℝ) : ℂ) * Complex.I) *
      (WithLp.ofLp u k) 0 := by
  simp [rotH, mapH_apply, rot_apply, freq]

lemma re_rot_mode (ψ : ℝ) (z : ℂ) :
    (Complex.exp (((-ψ : ℝ) : ℂ) * Complex.I) * z).re = cos ψ * z.re + sin ψ * z.im := by
  rw [Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  simp

lemma im_rot_mode (ψ : ℝ) (z : ℂ) :
    (Complex.exp (((-ψ : ℝ) : ℂ) * Complex.I) * z).im = cos ψ * z.im - sin ψ * z.re := by
  rw [Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  simp; ring

/-- Rotation of the cosine moment: `C(R_ψ u) = cos ψ C(u) - sin ψ S(u)`. -/
lemma momCH_rotH (w : Idx P.d → ℝ) (ψ : ℝ) (u : Hd P) :
    momCH P w (rotH P ψ u) = cos ψ * momCH P w u - sin ψ * momSH P w u := by
  unfold momCH momSH
  simp only [rotH_mode_zero, re_rot_mode]
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h1 : ∀ k : Idx P.d, w k / Real.sqrt (P.lam k) * (cos ψ * ((WithLp.ofLp u k) 0).re) =
      cos ψ * (w k / Real.sqrt (P.lam k) * ((WithLp.ofLp u k) 0).re) := fun k => by ring
  have h2 : ∀ k : Idx P.d, w k / Real.sqrt (P.lam k) * (sin ψ * ((WithLp.ofLp u k) 0).im) =
      sin ψ * (w k / Real.sqrt (P.lam k) * ((WithLp.ofLp u k) 0).im) := fun k => by ring
  simp only [h1, h2, ← Finset.mul_sum]
  ring

/-- Rotation of the sine moment: `S(R_ψ u) = cos ψ S(u) + sin ψ C(u)`. -/
lemma momSH_rotH (w : Idx P.d → ℝ) (ψ : ℝ) (u : Hd P) :
    momSH P w (rotH P ψ u) = cos ψ * momSH P w u + sin ψ * momCH P w u := by
  unfold momCH momSH
  simp only [rotH_mode_zero, im_rot_mode]
  simp only [mul_sub, Finset.sum_sub_distrib]
  have h1 : ∀ k : Idx P.d, w k / Real.sqrt (P.lam k) * (cos ψ * ((WithLp.ofLp u k) 0).im) =
      cos ψ * (w k / Real.sqrt (P.lam k) * ((WithLp.ofLp u k) 0).im) := fun k => by ring
  have h2 : ∀ k : Idx P.d, w k / Real.sqrt (P.lam k) * (sin ψ * ((WithLp.ofLp u k) 0).re) =
      sin ψ * (w k / Real.sqrt (P.lam k) * ((WithLp.ofLp u k) 0).re) := fun k => by ring
  simp only [h1, h2, ← Finset.mul_sum]
  ring

lemma JA_rotH (w : Idx P.d → ℝ) (ψ : ℝ) (u : Hd P) :
    JA P w (rotH P ψ u) = JA P w u * cos ψ - JB P w u * sin ψ := by
  unfold JA JB; rw [momSH_rotH]; ring

lemma JB_rotH (w : Idx P.d → ℝ) (ψ : ℝ) (u : Hd P) :
    JB P w (rotH P ψ u) = JB P w u * cos ψ + JA P w u * sin ψ := by
  unfold JA JB; rw [momCH_rotH]; ring

/-! ## Rotation of the product by a trigonometric polynomial -/

lemma cTrig_rot (a b ψ : ℝ) :
    cTrig (a * cos ψ - b * sin ψ) (b * cos ψ + a * sin ψ) =
      Complex.exp (((-ψ : ℝ) : ℂ) * Complex.I) * cTrig a b := by
  have hr : (Complex.exp (((-ψ : ℝ) : ℂ) * Complex.I)).re = cos ψ := by
    rw [Complex.exp_ofReal_mul_I_re]; simp
  have hi : (Complex.exp (((-ψ : ℝ) : ℂ) * Complex.I)).im = -sin ψ := by
    rw [Complex.exp_ofReal_mul_I_im]; simp
  apply Complex.ext
  · rw [Complex.mul_re, hr, hi]; simp [cTrig]; ring
  · rw [Complex.mul_im, hr, hi]; simp [cTrig]; ring

lemma exp_neg_succ (ψ : ℝ) (m : ℕ) :
    Complex.exp (((-(freq (m + 1) * ψ) : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((-ψ : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((-(freq m * ψ) : ℝ) : ℂ) * Complex.I) := by
  rw [← Complex.exp_add]; congr 1; simp [freq]; ring

lemma mulTrig_rot (s : ℝ) (c : ℂ) (ψ : ℝ) (a : L2) :
    mulTrig s (Complex.exp (((-ψ : ℝ) : ℂ) * Complex.I) * c) (rot ψ a) =
      rot ψ (mulTrig s c a) := by
  ext n
  simp only [mulTrig_apply, rot_apply]
  have hc : conj (Complex.exp (((-ψ : ℝ) : ℂ) * Complex.I) * c) =
      Complex.exp (((ψ : ℝ) : ℂ) * Complex.I) * conj c := by
    rw [map_mul, ← Complex.exp_conj]; congr 2; simp
  rw [hc]
  have key : Complex.exp (((ψ : ℝ) : ℂ) * Complex.I) *
      Complex.exp (((-(freq (n + 1) * ψ) : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((-(freq n * ψ) : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; simp [freq]; ring
  rcases n with _ | m
  · simp only [if_true, mul_zero, zero_add]
    rw [← key]; ring
  · simp only [Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel]
    have h1 := exp_neg_succ ψ m
    linear_combination (-(c * ((wB s (m + 1) : ℝ) : ℂ) * a m)) * h1 +
      (conj c * ((wF s (m + 1) : ℝ) : ℂ) * a (m + 1 + 1)) * key

lemma mulTrigH_rotH (s a b ψ : ℝ) (ν : Hd P) :
    mulTrigH P s (a * cos ψ - b * sin ψ) (b * cos ψ + a * sin ψ) (rotH P ψ ν) =
      rotH P ψ (mulTrigH P s a b ν) := by
  ext k : 1
  simp only [mulTrigH, rotH, mapH_apply]
  rw [cTrig_rot, mulTrig_rot]

lemma qprod_rotH {qv : Idx P.d → ℝ → ℝ} (hq : SmoothPer P qv) (s ψ a b : ℝ) :
    qprod P s (rotv P ψ qv) (hq.rot_vec ψ) (a * cos ψ - b * sin ψ) (b * cos ψ + a * sin ψ) =
      rotH P ψ (qprod P s qv hq a b) := by
  rw [qprod_rot P hq]
  congr 1
  have := sin_sq_add_cos_sq ψ
  congr 1
  · linear_combination a * this
  · linear_combination b * this

lemma mapH_deriv_rotH (ψ : ℝ) (X : Hd P) :
    mapH P Kuramoto.deriv (rotH P ψ X) = rotH P ψ (mapH P Kuramoto.deriv X) := by
  ext k : 1
  simp [rotH, mapH_apply, Kuramoto.deriv]

/-! ## `D_N` and `R_N` -/

lemma DNof_congr {qv qv' : Idx P.d → ℝ → ℝ} (h : qv = qv') (hq : SmoothPer P qv)
    (hq' : SmoothPer P qv') (ε : Idx P.d → ℝ) : DNof P qv hq ε = DNof P qv' hq' ε := by
  subst h; rfl

lemma RNof_congr {qv qv' : Idx P.d → ℝ → ℝ} (h : qv = qv') (hq : SmoothPer P qv)
    (hq' : SmoothPer P qv') (ε μw : Idx P.d → ℝ) (ν : Hd P) :
    RNof P qv hq ε μw ν = RNof P qv' hq' ε μw ν := by
  subst h; rfl

/-- **Rotation covariance of `D_N`** [LP, `eq:D`]. -/
theorem DNof_rotv {qv : Idx P.d → ℝ → ℝ} (hq : SmoothPer P qv) (ε : Idx P.d → ℝ) (ψ : ℝ) :
    DNof P (rotv P ψ qv) (hq.rot_vec ψ) ε = rotH P ψ (DNof P qv hq ε) := by
  unfold DNof
  rw [funH_rot hq, JA_rotH, JB_rotH, qprod_rotH P hq, mapH_deriv_rotH, map_neg]

/-- **Rotation covariance of `D_N`**: `D_{N,ψ,δ} = R_ψ D_{N,0,δ}` [LP, `eq:D`]. -/
theorem DN_rot (w : ℕ → Idx P.d) (N : ℕ) (δ x ψ : ℝ) :
    DN P w N δ x ψ = rotH P ψ (DN P w N δ x 0) := by
  unfold DN
  rw [DNof_rotv P (smoothPer_qvec δ x)]
  exact congrArg _ (DNof_congr P (rotv_zero P (qvec P δ x)) _ _ _).symm

/-- **Rotation covariance of `R_N`** [LP, `eq:R`]. -/
theorem RNof_rotv {qv : Idx P.d → ℝ → ℝ} (hq : SmoothPer P qv) (ε μw : Idx P.d → ℝ) (ψ : ℝ)
    (ν : Hd P) :
    RNof P (rotv P ψ qv) (hq.rot_vec ψ) ε μw (rotH P ψ ν) = rotH P ψ (RNof P qv hq ε μw ν) := by
  unfold RNof
  rw [funH_rot hq, JA_rotH, JB_rotH, JA_rotH, JB_rotH, JA_rotH, JB_rotH,
    mulTrigH_rotH, qprod_rotH P hq, mulTrigH_rotH, map_add, map_add]

/-- **Rotation covariance of `R_N`**: `R_{N,ψ,δ}(R_ψ ν) = R_ψ R_{N,0,δ}(ν)` [LP, `eq:R`]. -/
theorem RN_rot (w : ℕ → Idx P.d) (N : ℕ) (δ x ψ : ℝ) (ν : Hd P) :
    RN P w N δ x ψ (rotH P ψ ν) = rotH P ψ (RN P w N δ x 0 ν) := by
  unfold RN
  rw [RNof_rotv P (smoothPer_qvec δ x)]
  exact congrArg _ (RNof_congr P (rotv_zero P (qvec P δ x)) _ _ _ _ _).symm

end Nonlin

namespace Weak

variable {P : Params} {δ : ℝ}

/-- The rotated profile `q(· - ψ)` is stationary if `q` is (the constant `c` is unchanged). -/
theorem stationary_rotv (ψ : ℝ) {qv : Idx P.d → ℝ → ℝ} (hper : ∀ k, Per (qv k))
    (hst : Stationary δ qv) : Stationary δ (rotv P ψ qv) := by
  intro k
  obtain ⟨c, hc⟩ := hst k
  refine ⟨c, fun θ => ?_⟩
  have hd : _root_.deriv (rotv P ψ qv k) θ = _root_.deriv (qv k) (θ - ψ) :=
    deriv_comp_sub_const (f := qv k) (a := ψ) (x := θ)
  rw [hd, Jstar_rot P ψ hper θ]
  simpa [rotv] using hc (θ - ψ)

theorem smooth2_rotv (ψ : ℝ) {qv : Idx P.d → ℝ → ℝ} (hq : ∀ k, Smooth2 (qv k)) (k : Idx P.d) :
    Smooth2 (rotv P ψ qv k) :=
  ⟨(hq k).cd.comp (contDiff_id.sub contDiff_const), fun x => by
    have := (hq k).per (x - ψ)
    simp only [rotv]
    rw [show x + 2 * π - ψ = (x - ψ) + 2 * π by ring]; exact this⟩

/-- Rotation preserves the mass of a profile. -/
theorem integral_rotv (ψ : ℝ) {qv : Idx P.d → ℝ → ℝ} (hper : ∀ k, Per (qv k))
    (hmass : ∀ k, ∫ θ in (0 : ℝ)..(2 * π), qv k θ = 1) (k : Idx P.d) :
    ∫ θ in (0 : ℝ)..(2 * π), rotv P ψ qv k θ = 1 := by
  simp only [rotv]
  rw [intervalIntegral.integral_comp_sub_right (qv k) ψ]
  have := (hper k).intervalIntegral_add_eq (-ψ) 0
  rw [show -ψ + 2 * π = 2 * π - ψ by ring, zero_add] at this
  rw [zero_sub, this, hmass k]

/-- **The weak formulation at a general phase** (`weak_form` for the rotated profile
`q_ψ = q(· - ψ)`, [LP, §2.6.1, proof of Prop. 5.1]). -/
theorem weak_form_rotv (ψ : ℝ) {w : ℕ → Idx P.d} {N : ℕ}
    (hpos : ∀ k, 0 < classCount P w N k) {qv : Idx P.d → ℝ → ℝ}
    (hq : ∀ k, Smooth2 (qv k)) (hst : Stationary δ qv)
    {x : ℝ≥0 → Fin N → ℝ} (hx : Continuous x) {F : ℝ → Idx P.d → ℝ → ℝ}
    (hF : Ito.IsTestVec F) (t : ℝ≥0) :
    Ito.martPath P δ w N F x t =
      nuPair P w N (x t) (rotv P ψ qv) (F t) - nuPair P w N (x 0) (rotv P ψ qv) (F 0)
      - ∫ s in (0 : ℝ)..(t : ℝ),
        (nuPair P w N (x s.toNNReal) (rotv P ψ qv)
            (fun k θ => Ito.dt (fun s θ => F s k θ) s θ + Ladj P δ (rotv P ψ qv) (F s) k θ)
          + Dpair P w N (rotv P ψ qv) (F s) + Rpair P w N (x s.toNNReal) (rotv P ψ qv) (F s)) :=
  weak_form hpos (smooth2_rotv ψ hq) (stationary_rotv ψ (fun k => (hq k).per) hst) hx hF t

/-- The same for the corollary `weak_form_of_eigen`, with mass one for the rotated profile. -/
theorem weak_form_of_eigen_rotv (ψ : ℝ) {w : ℕ → Idx P.d} {N : ℕ}
    (hpos : ∀ k, 0 < classCount P w N k) {qv : Idx P.d → ℝ → ℝ}
    (hq : ∀ k, Smooth2 (qv k)) (hst : Stationary δ qv)
    (hmass : ∀ k, ∫ θ in (0 : ℝ)..(2 * π), qv k θ = 1)
    {x : ℝ≥0 → Fin N → ℝ} (hx : Continuous x) {F : ℝ → Idx P.d → ℝ → ℝ}
    (hF : Ito.IsTestVec F) (c : ℝ → Idx P.d → ℝ)
    (hc : ∀ s k θ, Ito.dt (fun s θ => F s k θ) s θ + Ladj P δ (rotv P ψ qv) (F s) k θ = c s k)
    (t : ℝ≥0) :
    Ito.martPath P δ w N F x t =
      nuPair P w N (x t) (rotv P ψ qv) (F t) - nuPair P w N (x 0) (rotv P ψ qv) (F 0)
      - ∫ s in (0 : ℝ)..(t : ℝ),
        (Dpair P w N (rotv P ψ qv) (F s) + Rpair P w N (x s.toNNReal) (rotv P ψ qv) (F s)) :=
  weak_form_of_eigen hpos (smooth2_rotv ψ hq) (stationary_rotv ψ (fun k => (hq k).per) hst)
    (integral_rotv ψ (fun k => (hq k).per) hmass) hx hF c hc t

end Weak
end Kuramoto
