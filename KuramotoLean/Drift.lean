module

public import KuramotoLean.LinearLink
public import KuramotoLean.Lemma71
public import KuramotoLean.NonlinearTerms
public import KuramotoLean.Rotations
public import KuramotoLean.LinearInputs
public import Mathlib.Analysis.Fourier.AddCircle

/-!
# The drift `b(ξ)` (blocks F1, C7, F3)

Luçon–Poquet, arXiv:1505.00497, §7 and App. E.
-/

@[expose] public section

noncomputable section

open Real MeasureTheory intervalIntegral Set AddCircle

namespace Kuramoto

lemma sum_sq_fc_le {f : ℝ → ℝ} (hf : SPer f) {M : ℝ}
    (hM : ∀ θ ∈ Icc (0 : ℝ) (2 * π), |f θ| ≤ M) :
    ∑' n : ℕ, ‖fc f ((n : ℤ) + 1)‖ ^ 2 ≤ M ^ 2 := by
  have : Fact (0 < 2 * π) := ⟨by positivity⟩
  set g := ContinuousMap.toLp (E := ℂ) 2 (haarAddCircle (T := 2 * π)) ℂ (circC hf) with hg
  have hpars := hasSum_sq_fourierCoeff (T := 2 * π) g
  have hco : ∀ i : ℤ, fourierCoeff g i = fc f i := fun i => by
    rw [hg, fourierCoeff_toLp, fourierCoeff_circC]
  simp_rw [hco] at hpars
  have hs : Summable fun i : ℤ => ‖fc f i‖ ^ 2 := hpars.summable
  have h1 : ∑' n : ℕ, ‖fc f ((n : ℤ) + 1)‖ ^ 2 ≤ ∑' i : ℤ, ‖fc f i‖ ^ 2 := by
    have hinj : Function.Injective fun n : ℕ => ((n : ℤ) + 1) := fun a b h => by
      simpa using h
    exact (hs.comp_injective hinj).tsum_le_tsum_of_inj (fun n : ℕ => ((n : ℤ) + 1)) hinj (fun _ _ => by positivity) (fun _ => le_rfl) hs
  rw [hpars.tsum_eq] at h1
  refine h1.trans ?_
  have hb : ∀ᵐ t ∂(haarAddCircle (T := 2 * π)), ‖g t‖ ^ 2 ≤ M ^ 2 := by
    have hae := ContinuousMap.coeFn_toLp (E := ℂ) (p := 2) (μ := haarAddCircle (T := 2 * π)) (𝕜 := ℂ) (circC hf)
    filter_upwards [hae] with t ht
    rw [ht]
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective t
    obtain ⟨x, hx, hxy⟩ := hf.per.exists_mem_Ico₀ (by positivity) y
    have : ‖(circC hf) (y : Circ)‖ ≤ M := by
      simp only [circC, ContinuousMap.coe_mk, circFun_coe, Complex.norm_real, Real.norm_eq_abs]
      rw [hxy]; exact hM x ⟨hx.1, hx.2.le⟩
    exact pow_le_pow_left₀ (norm_nonneg _) this 2
  have := norm_integral_le_of_norm_le_const (μ := haarAddCircle (T := 2 * π)) (C := M ^ 2) (f := fun t => ‖g t‖ ^ 2)
    (by filter_upwards [hb] with t ht; rwa [Real.norm_eq_abs, abs_of_nonneg (by positivity)])
  simpa using (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using this)


/-- **Sup bound for the level-0 embedding** (Parseval): if `|uᵏ| ≤ M` on `[0, 2π]` for every class
then `‖funH 0 u‖ ≤ M` (the class weights sum to one). -/
lemma norm_funH_zero_le (P : Params) {u : Idx P.d → ℝ → ℝ} (hu : SmoothPer P u) {M : ℝ}
    (hM : ∀ k, ∀ θ ∈ Icc (0 : ℝ) (2 * π), |u k θ| ≤ M) : ‖funH P 0 u hu‖ ≤ M := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM ⟨0, by simp⟩ 0 ⟨le_rfl, by positivity⟩)
  refine (sq_le_sq₀ (norm_nonneg _) hM0).1 ?_
  rw [PiLp.norm_sq_eq_of_L2]
  have hk : ∀ k, ‖WithLp.ofLp (funH P 0 u hu) k‖ ^ 2 ≤ P.lam k * M ^ 2 := fun k => by
    rw [norm_sq_eq_tsum]
    have : ∀ n : ℕ, ‖WithLp.ofLp (funH P 0 u hu) k n‖ ^ 2 = P.lam k * ‖fc (u k) ((n : ℤ) + 1)‖ ^ 2 :=
      fun n => by
        rw [funH_apply hu, norm_mul, norm_mul, mul_pow, mul_pow, Complex.norm_real,
          Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (P.lam_pos k).le]
        simp
    simp_rw [this]
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (sum_sq_fc_le (hu k) (hM k)) (P.lam_pos k).le
  calc _ ≤ ∑ k, P.lam k * M ^ 2 := Finset.sum_le_sum fun k _ => hk k
    _ = M ^ 2 := by rw [← Finset.sum_mul, P.sum_lam, one_mul]

namespace Nonlin

variable (P : Params)

/-! ## F1: `b(ξ)` depends only on `ξ` -/

lemma momSH_smul (c : ℝ) (w : Idx P.d → ℝ) (u : Hd P) :
    momSH P (fun k => c * w k) u = c * momSH P w u := by
  unfold momSH
  have : ∑ k, c * w k / Real.sqrt (P.lam k) * ((WithLp.ofLp u k) 0).im =
      c * ∑ k, w k / Real.sqrt (P.lam k) * ((WithLp.ofLp u k) 0).im := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
  rw [this]; ring

lemma momCH_smul (c : ℝ) (w : Idx P.d → ℝ) (u : Hd P) :
    momCH P (fun k => c * w k) u = c * momCH P w u := by
  unfold momCH
  have : ∑ k, c * w k / Real.sqrt (P.lam k) * ((WithLp.ofLp u k) 0).re =
      c * ∑ k, w k / Real.sqrt (P.lam k) * ((WithLp.ofLp u k) 0).re := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
  rw [this]; ring

lemma momSH_add (w w' : Idx P.d → ℝ) (u : Hd P) :
    momSH P (fun k => w k + w' k) u = momSH P w u + momSH P w' u := by
  unfold momSH
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

lemma momCH_add (w w' : Idx P.d → ℝ) (u : Hd P) :
    momCH P (fun k => w k + w' k) u = momCH P w u + momCH P w' u := by
  unfold momCH
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

lemma DNof_smul {qv : Idx P.d → ℝ → ℝ} (hq : SmoothPer P qv) (c : ℝ) (ε : Idx P.d → ℝ) :
    DNof P qv hq (fun k => c * ε k) = (c : ℂ) • DNof P qv hq ε := by
  unfold DNof JA JB
  rw [momSH_smul, momCH_smul, qprod_eq P hq, qprod_eq P hq]
  simp only [map_add, map_smul, smul_neg, smul_add, smul_smul]
  congr 3 <;> push_cast <;> ring_nf

lemma DNof_add {qv : Idx P.d → ℝ → ℝ} (hq : SmoothPer P qv) (ε ε' : Idx P.d → ℝ) :
    DNof P qv hq (fun k => ε k + ε' k) = DNof P qv hq ε + DNof P qv hq ε' := by
  unfold DNof JA JB
  rw [momSH_add, momCH_add, qprod_eq P hq, qprod_eq P hq, qprod_eq P hq]
  simp only [map_add, map_smul, mul_add, add_smul, Complex.ofReal_add, neg_add]
  abel

variable {P}

/-- The drift functional `b(ξ) = p_0(D_δ(ξ))` [LP, `eq:drift_b`]: `p_0` is read at level `-1`,
`D_δ(ξ) = -∂_θ(q ∑ₖ ξᵏ J∗qᵏ)` is `DNof` with weights `ξ`, for the profile `qv` at phase `0`. -/
def driftB {δ : ℝ} {D : ProfileData P} (I : LinearInputs P δ D) (qv : Idx P.d → ℝ → ℝ) (hq : SmoothPer P qv)
    (ξ : Idx P.d → ℝ) : ℝ :=
  -(I.prof.pCLM (-1) 0 (DNof P qv hq ξ))

/-- `b` is additive in `ξ`. -/
theorem driftB_add {δ : ℝ} {D : ProfileData P} (I : LinearInputs P δ D) {qv : Idx P.d → ℝ → ℝ} (hq : SmoothPer P qv)
    (ξ ξ' : Idx P.d → ℝ) :
    driftB I qv hq (fun k => ξ k + ξ' k) = driftB I qv hq ξ + driftB I qv hq ξ' := by
  unfold driftB; rw [DNof_add P hq, map_add]; ring

/-- `b` is homogeneous in `ξ`. -/
theorem driftB_smul {δ : ℝ} {D : ProfileData P} (I : LinearInputs P δ D) {qv : Idx P.d → ℝ → ℝ} (hq : SmoothPer P qv)
    (c : ℝ) (ξ : Idx P.d → ℝ) : driftB I qv hq (fun k => c * ξ k) = c * driftB I qv hq ξ := by
  unfold driftB; rw [DNof_smul P hq, Complex.coe_smul, map_smul, smul_eq_mul]; ring

/-- `p_ψ ∘ R_ψ = p_0` (rotation invariance of the pairing). -/
theorem pCLM_rotH (D : ProfileData P) (s ψ : ℝ) (X : Hd P) :
    D.pCLM s ψ (rotH P ψ X) = D.pCLM s 0 X := by
  rw [ProfileData.pCLM_apply, ProfileData.pCLM_apply, inner_rotH, rotH_zero]; rfl

lemma epsW_eq (w : ℕ → Idx P.d) {N : ℕ} (hN : 0 < N) :
    epsW P w N = fun k => (Real.sqrt N)⁻¹ * xi P w N k := by
  have : Real.sqrt N ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast hN)).ne'
  funext k
  unfold epsW xi
  field_simp

/-- **F1.** For every phase `ψ` and `N ≥ 1`,
`√N · p_ψ(D_{N,ψ,δ}) = b(ξ_N)`, with `ξ_N = √N (λ_N - λ)`; here `b = driftB I (qvec P δ x)` is
linear in `ξ` (`driftB_add`, `driftB_smul`), independent of `ψ` and of `N`, `w` other than through
`ξ_N`. In the form of `hβ` of `phase_expansion_of_inputs`: `p_ψ(D) = B / √N`, `B = b(ξ_N)`. -/
theorem p_DN_eq_driftB {δ : ℝ} {D : ProfileData P} (I : LinearInputs P δ D) (w : ℕ → Idx P.d) {N : ℕ} (hN : 0 < N)
    (x ψ : ℝ) :
    -(I.prof.pCLM (-1) ψ (DN P w N δ x ψ)) =
      driftB I (qvec P δ x) (smoothPer_qvec δ x) (xi P w N) / Real.sqrt N := by
  have hs : Real.sqrt N ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast hN)).ne'
  rw [DN_rot, pCLM_rotH]
  have : DN P w N δ x 0 = (((Real.sqrt N)⁻¹ : ℝ) : ℂ) •
        DNof P (qvec P δ x) (smoothPer_qvec δ x) (xi P w N) := by
    unfold DN
    rw [DNof_congr P (rotv_zero P (qvec P δ x)) _ (smoothPer_qvec δ x), epsW_eq w hN,
      DNof_smul P (smoothPer_qvec δ x)]
  rw [this, Complex.coe_smul, map_smul, smul_eq_mul]
  unfold driftB
  field_simp

end Nonlin

/-! ## The Bessel integrals of [LP, Prop. 7.3] -/

section Calc

lemma cii {f : ℝ → ℝ} (h : Continuous f) (a b : ℝ) : IntervalIntegrable f volume a b :=
  h.intervalIntegrable a b

lemma hasDerivAt_tail (x θ : ℝ) :
    HasDerivAt (fun t => ∫ u in t..(2 * π), exp (-x * cos u)) (-exp (-x * cos θ)) θ := by
  have hc : Continuous fun u : ℝ => exp (-x * cos u) := by fun_prop
  exact intervalIntegral.integral_hasDerivAt_left (hc.intervalIntegrable θ (2 * π))
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

lemma continuous_tail (x : ℝ) : Continuous fun t => ∫ u in t..(2 * π), exp (-x * cos u) :=
  continuous_iff_continuousAt.2 fun θ => (hasDerivAt_tail x θ).continuousAt

/-- `∫₀^{2π} sin θ e^{x cos θ} = 0`. -/
lemma integral_sin_exp (x : ℝ) (hx : x ≠ 0) :
    ∫ θ in (0 : ℝ)..(2 * π), sin θ * exp (x * cos θ) = 0 := by
  have hd : ∀ θ ∈ uIcc (0 : ℝ) (2 * π), HasDerivAt (fun t => exp (x * cos t))
      (-x * (sin θ * exp (x * cos θ))) θ := fun θ _ => by
    have := ((hasDerivAt_cos θ).const_mul x).exp
    convert this using 1; ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (cii (by fun_prop) _ _)
  rw [intervalIntegral.integral_const_mul] at h
  simp only [cos_zero, cos_two_pi, sub_self] at h
  rcases mul_eq_zero.1 h with h | h
  · exact absurd (neg_eq_zero.1 h) hx
  · exact h

/-- `∫₀^{2π} θ sin θ e^{x cos θ} = (Z₀(x) - 2π e^x) / x`. -/
lemma integral_theta_sin_exp (x : ℝ) (hx : x ≠ 0) :
    ∫ θ in (0 : ℝ)..(2 * π), θ * (sin θ * exp (x * cos θ)) = (Zvm x - 2 * π * exp x) / x := by
  have hd : ∀ θ ∈ uIcc (0 : ℝ) (2 * π), HasDerivAt (fun t => t * exp (x * cos t))
      (exp (x * cos θ) - x * (θ * (sin θ * exp (x * cos θ)))) θ := fun θ _ => by
    have := (hasDerivAt_id' θ).mul (((hasDerivAt_cos θ).const_mul x).exp)
    convert this using 1; ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (cii (by fun_prop) _ _)
  rw [intervalIntegral.integral_sub (cii (by fun_prop) _ _) (cii (by fun_prop) _ _),
    intervalIntegral.integral_const_mul] at h
  simp only [cos_zero, cos_two_pi, zero_mul, mul_one] at h
  rw [eq_div_iff hx]
  have hZ : ∫ θ in (0 : ℝ)..(2 * π), exp (x * cos θ) = Zvm x := rfl
  rw [hZ] at h
  linarith

/-- `∫₀^{2π} sin θ e^{x cos θ} ∫_θ^{2π} e^{-x cos u} du dθ = (e^x Z₀(x) - 2π) / x`. -/
lemma integral_sin_exp_tail (x : ℝ) (hx : x ≠ 0) :
    ∫ θ in (0 : ℝ)..(2 * π), sin θ * exp (x * cos θ) * ∫ u in θ..(2 * π), exp (-x * cos u) =
      (exp x * Zvm x - 2 * π) / x := by
  set G : ℝ → ℝ := fun t => ∫ u in t..(2 * π), exp (-x * cos u) with hG
  have hGc : Continuous G := continuous_tail x
  have hd : ∀ θ ∈ uIcc (0 : ℝ) (2 * π), HasDerivAt (fun t => exp (x * cos t) * G t)
      (-x * (sin θ * exp (x * cos θ) * G θ) - 1) θ := fun θ _ => by
    have := (((hasDerivAt_cos θ).const_mul x).exp).mul (hasDerivAt_tail x θ)
    convert this using 1
    have : exp (x * cos θ) * exp (-x * cos θ) = 1 := by
      rw [← exp_add]; simp
    simp only [G]
    linear_combination this
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (cii (by fun_prop) _ _)
  rw [intervalIntegral.integral_sub (cii (by fun_prop) _ _) (cii (by fun_prop) _ _),
    intervalIntegral.integral_const_mul] at h
  have e1 : G (2 * π) = 0 := by simp [hG]
  have e0 : G 0 = Zvm x := by
    exact integral_exp_neg_cos x
  simp only [cos_zero, cos_two_pi, e1, e0, mul_zero, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one] at h
  rw [eq_div_iff hx]
  linarith


/-- `Z₀(x) > 2π` for `x ≠ 0` (`I₀(x) > 1`). -/
lemma Zvm_gt (x : ℝ) (hx : x ≠ 0) : 2 * π < Zvm x := by
  have h1 : ∫ u in (0 : ℝ)..(2 * π), (1 + x * cos u) = 2 * π := by
    rw [intervalIntegral.integral_add (cii (by fun_prop) _ _) (cii (by fun_prop) _ _),
      intervalIntegral.integral_const_mul]
    simp
  have h2 : ∫ u in (0 : ℝ)..(2 * π), (1 + x * cos u) < ∫ u in (0 : ℝ)..(2 * π), exp (x * cos u) := by
    refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt (by positivity)
      (by fun_prop) (by fun_prop) (fun u _ => ?_) ⟨0, ⟨le_rfl, by positivity⟩, ?_⟩
    · have := Real.add_one_le_exp (x * cos u); linarith
    · simp only [cos_zero, mul_one]
      have := Real.add_one_lt_exp hx; linarith
  rw [h1] at h2; exact h2

/-- `s₁ = ∫₀^{2π} sin θ κ(θ) q₀(θ) dθ = (1/(K r₀)) (1 - 4π²/Z₀²)` [LP, proof of Prop. 7.3]. -/
theorem integral_sin_kappa_q0 (K r : ℝ) (hKr : K * r ≠ 0) :
    ∫ θ in (0 : ℝ)..(2 * π), sin θ * (q0LP K r θ * kappaLP K r θ) =
      (1 / (K * r)) * (1 - 4 * π ^ 2 / Zvm (2 * K * r) ^ 2) := by
  have hx : 2 * K * r ≠ 0 := by rw [mul_assoc]; exact mul_ne_zero two_ne_zero hKr
  have hZ : Zvm (2 * K * r) ≠ 0 := (Zvm_pos _).ne'
  set x := 2 * K * r with hxdef
  set Z := Zvm x with hZdef
  set G : ℝ → ℝ := fun t => ∫ u in t..(2 * π), exp (-x * cos u) with hG
  set A := ∫ u in (0 : ℝ)..(2 * π), exp (x * cos u) * u with hA
  set B := ∫ u in (0 : ℝ)..(2 * π), exp (x * cos u) * ∫ v in u..(2 * π), exp (-x * cos v) with hB
  have key : ∀ θ : ℝ, sin θ * (q0LP K r θ * kappaLP K r θ) =
      (2 / Z) * (θ * (sin θ * exp (x * cos θ))) +
        (4 * π / Z ^ 2) * (sin θ * exp (x * cos θ) * G θ) -
        ((2 * A / Z + 4 * π * B / Z ^ 2) / Z) * (sin θ * exp (x * cos θ)) := by
    intro θ
    simp only [q0LP, kappaLP, hG, ← hxdef, ← hZdef, ← hA, ← hB]
    field_simp
    ring
  have hGc : Continuous G := continuous_tail x
  simp_rw [key]
  rw [intervalIntegral.integral_sub
      (((cii (by fun_prop) _ _).const_mul _).add ((cii (by have := hGc; fun_prop) _ _).const_mul _))
      ((cii (by fun_prop) _ _).const_mul _),
    intervalIntegral.integral_add ((cii (by fun_prop) _ _).const_mul _)
      ((cii (by have := hGc; fun_prop) _ _).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_theta_sin_exp x hx, integral_sin_exp x hx]
  have h3 : ∫ θ in (0 : ℝ)..(2 * π), sin θ * exp (x * cos θ) * G θ =
      (exp x * Z - 2 * π) / x := integral_sin_exp_tail x hx
  rw [h3]
  have hKr' : K * r ≠ 0 := hKr
  simp only [hxdef]
  field_simp
  ring

/-- **`c_b = 1`**: `Z₀²/(Z₀² - 4π²) · K r₀ · s₁ = 1`. -/
theorem cb_eq_one (K r : ℝ) (hKr : K * r ≠ 0) :
    Zvm (2 * K * r) ^ 2 / (Zvm (2 * K * r) ^ 2 - 4 * π ^ 2) * (K * r) *
      ∫ θ in (0 : ℝ)..(2 * π), sin θ * (q0LP K r θ * kappaLP K r θ) = 1 := by
  have hx : 2 * K * r ≠ 0 := by rw [mul_assoc]; exact mul_ne_zero two_ne_zero hKr
  have hg := Zvm_gt _ hx
  have hZ := Zvm_pos (2 * K * r)
  have h4 : Zvm (2 * K * r) ^ 2 - 4 * π ^ 2 ≠ 0 := by nlinarith [pi_pos]
  rw [integral_sin_kappa_q0 K r hKr]
  field_simp
  exact div_self hKr

end Calc

/-! ## Moments of smooth vectors, continuity of `q₀`, `κ`, and the expansion lemma -/

section Moments

variable {P : Params}

/-- The sine moment of `funH s v` is the function-level one: `∑ₖ wₖ ∫ sin θ vᵏ`. -/
lemma Nonlin.momSH_funH (w : Idx P.d → ℝ) {v : Idx P.d → ℝ → ℝ} (hv : SmoothPer P v) (s : ℝ) :
    Nonlin.momSH P w (funH P s v hv) = ∑ k, w k * ∫ t in (0 : ℝ)..(2 * π), sin t * v k t := by
  have hl : ∀ k, Real.sqrt (P.lam k) ≠ 0 := fun k => (Real.sqrt_pos.mpr (P.lam_pos k)).ne'
  unfold Nonlin.momSH
  have him : ∀ k, w k / Real.sqrt (P.lam k) * ((WithLp.ofLp (funH P s v hv) k) 0).im =
      -(w k * ((2 * π)⁻¹ * ∫ t in (0 : ℝ)..(2 * π), sin t * v k t)) := fun k => by
    rw [Nonlin.mode_zero_funH P hv, Complex.im_ofReal_mul, Nonlin.fc_one_im (hv k).cont]
    field_simp [hl k]
  simp_rw [him]
  rw [Finset.sum_neg_distrib, mul_neg, neg_mul, neg_neg, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have : (2 * π) ≠ 0 := by positivity
  field_simp

/-- The cosine moment of `funH s v`. -/
lemma Nonlin.momCH_funH (w : Idx P.d → ℝ) {v : Idx P.d → ℝ → ℝ} (hv : SmoothPer P v) (s : ℝ) :
    Nonlin.momCH P w (funH P s v hv) = ∑ k, w k * ∫ t in (0 : ℝ)..(2 * π), cos t * v k t := by
  have hl : ∀ k, Real.sqrt (P.lam k) ≠ 0 := fun k => (Real.sqrt_pos.mpr (P.lam_pos k)).ne'
  unfold Nonlin.momCH
  have hre : ∀ k, w k / Real.sqrt (P.lam k) * ((WithLp.ofLp (funH P s v hv) k) 0).re =
      w k * ((2 * π)⁻¹ * ∫ t in (0 : ℝ)..(2 * π), cos t * v k t) := fun k => by
    rw [Nonlin.mode_zero_funH P hv, Complex.re_ofReal_mul, Nonlin.fc_one_re (hv k).cont]
    field_simp [hl k]
  simp_rw [hre]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have : (2 * π) ≠ 0 := by positivity
  field_simp

end Moments

section Expand

lemma continuous_q0LP (K r : ℝ) : Continuous (q0LP K r) := by
  unfold q0LP; fun_prop

lemma continuous_kappaLP (K r : ℝ) : Continuous (kappaLP K r) := by
  have : kappaLP K r = fun θ => 2 * kappa (2 * K * r) θ := funext (kappaLP_eq K r)
  rw [this]
  have h : Continuous (kfun (2 * K * r)) := kfun_continuous _
  unfold kappa
  fun_prop

/-- Integral version of an `O(E)` expansion: if `v = a + c b + O(E)` on `[0, 2π]`, then
`∫ g v = ∫ g a + c ∫ g b + O(2π E)` for a weight `|g| ≤ 1`. -/
lemma int_expand {g v a b : ℝ → ℝ} {c E : ℝ} (hg : Continuous g) (hg1 : ∀ θ, |g θ| ≤ 1)
    (hv : Continuous v) (ha : Continuous a) (hb : Continuous b)
    (h : ∀ θ ∈ Icc (0 : ℝ) (2 * π), |v θ - a θ - c * b θ| ≤ E) :
    |(∫ θ in (0 : ℝ)..(2 * π), g θ * v θ) - (∫ θ in (0 : ℝ)..(2 * π), g θ * a θ)
      - c * ∫ θ in (0 : ℝ)..(2 * π), g θ * b θ| ≤ 2 * π * E := by
  have e : (∫ θ in (0 : ℝ)..(2 * π), g θ * v θ) - (∫ θ in (0 : ℝ)..(2 * π), g θ * a θ)
      - c * ∫ θ in (0 : ℝ)..(2 * π), g θ * b θ =
      ∫ θ in (0 : ℝ)..(2 * π), g θ * (v θ - a θ - c * b θ) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub (cii (by fun_prop) _ _)
      (cii (by fun_prop) _ _), ← intervalIntegral.integral_sub (cii (by fun_prop) _ _)
      (cii (by fun_prop) _ _)]
    congr 1; funext θ; ring
  rw [e]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2 * π) (C := E)
    (f := fun θ => g θ * (v θ - a θ - c * b θ)) (fun θ hθ => by
      rw [Set.uIoc_of_le (by positivity)] at hθ
      rw [Real.norm_eq_abs, abs_mul]
      have h1 := h θ ⟨hθ.1.le, hθ.2⟩
      have h2 := hg1 θ
      have : 0 ≤ E := (abs_nonneg _).trans h1
      nlinarith [abs_nonneg (v θ - a θ - c * b θ), abs_nonneg (g θ)])
  simp only [Real.norm_eq_abs, sub_zero, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at this
  linarith

end Expand

/-! ## C7: the projection `p_δ` as `p_0 + O(δ)` -/

section C7

variable {P : Params}

/-- `p_ψ - p_ψ'` for two linear-theory inputs is controlled by the distance of the vectors `v_0`
(read at level `1`, which is where `p` at level `-1` pairs): `|p_ψ^δ(u) - p_ψ^{δ'}(u)| ≤
‖v_0^δ - v_0^{δ'}‖ ‖u‖`. -/
theorem norm_pCLM_sub_pCLM_le {δ δ' : ℝ} {D : ProfileData P} (I : LinearInputs P δ D) {D' : ProfileData P} (I' : LinearInputs P δ' D')
    (ψ : ℝ) (u : Hd P) :
    ‖I.prof.pCLM (-1) ψ u - I'.prof.pCLM (-1) ψ u‖ ≤ ‖I.prof.v0 1 - I'.prof.v0 1‖ * ‖u‖ := by
  rw [ProfileData.pCLM_apply, ProfileData.pCLM_apply, ← Complex.sub_re, ← inner_sub_left, neg_neg,
    Real.norm_eq_abs]
  refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  rw [← map_sub, norm_rotH]

/-- **C7, abstract form (Lemma 7.2)**: if the vectors `v_0(δ)` (at level `1`) satisfy
`‖v_0(δ) - v_0(0)‖ ≤ C |δ|` (a consequence of the linear theory, taken as a hypothesis, field of the
C2–C4 kind), then `|p_δ(u) - p_0(u)| ≤ C |δ| ‖u‖`, at every phase. -/
theorem p_delta_sub_p_zero {δ C : ℝ} {D : ProfileData P} (I : LinearInputs P δ D) {D0 : ProfileData P} (I0 : LinearInputs P 0 D0)
    (hv : ‖I.prof.v0 1 - I0.prof.v0 1‖ ≤ C * |δ|) (ψ : ℝ) (u : Hd P) :
    |(I.prof.pCLM (-1) ψ u) - (I0.prof.pCLM (-1) ψ u)| ≤ C * |δ| * ‖u‖ := by
  have h := norm_pCLM_sub_pCLM_le I I0 ψ u
  rw [Real.norm_eq_abs] at h
  refine h.trans ?_
  exact mul_le_mul_of_nonneg_right hv (norm_nonneg _)

/-- The explicit `p_0` of [LP, `eq:expand_p_delta`] on a vector of primitives `U`:
`Z₀²/(Z₀² - 4π²) ∑ₖ λᵏ ∫ (1 - 2π/(Z₀² q₀)) Uᵏ`, with `Z₀ = Z₀(2Kr₀)`, `q₀ = q0LP K r₀`. -/
def p0formula (P : Params) (r₀ : ℝ) (U : Idx P.d → ℝ → ℝ) : ℝ :=
  Zvm (2 * P.K * r₀) ^ 2 / (Zvm (2 * P.K * r₀) ^ 2 - 4 * π ^ 2) *
    ∑ k, P.lam k * ∫ θ in (0 : ℝ)..(2 * π),
      (1 - 2 * π / (Zvm (2 * P.K * r₀) ^ 2 * q0LP P.K r₀ θ)) * U k θ

/-- **The identification of `p_0`** [LP, App. E, proof of Lemma `lem:exp proj p`]:
`p_0(∂_θ U) = p0formula U` for smooth `U`. In the paper this comes from the self-adjointness of
`L_0 = A` in `H^{-1}_{1/q_0}` (Prop. `A_self_adjoint`) and the one-dimensionality of its kernel;
neither is available here, so it is a hypothesis on `I0` (block C3). -/
def P0Explicit {D0 : ProfileData P} (I0 : LinearInputs P 0 D0) (r₀ : ℝ) : Prop :=
  ∀ U : Idx P.d → ℝ → ℝ, ∀ hU : SmoothPer P U,
    I0.prof.pCLM (-1) 0 (funH P (-1) (fun k => _root_.deriv (U k)) (fun k => (hU k).deriv)) =
      p0formula P r₀ U

/-- **C7 with the explicit `p_0`** (Lemma 7.2): for smooth `U`,
`|Re p_δ(∂U) - p0formula U| ≤ C |δ| ‖∂U‖_{-1}`. -/
theorem p_delta_expansion {δ C r₀ : ℝ} {D : ProfileData P} (I : LinearInputs P δ D) {D0 : ProfileData P} (I0 : LinearInputs P 0 D0)
    (hv : ‖I.prof.v0 1 - I0.prof.v0 1‖ ≤ C * |δ|) (h0 : P0Explicit I0 r₀) {U : Idx P.d → ℝ → ℝ}
    (hU : SmoothPer P U) :
    |(I.prof.pCLM (-1) 0 (funH P (-1) (fun k => _root_.deriv (U k)) (fun k => (hU k).deriv))) -
        p0formula P r₀ U| ≤
      C * |δ| * ‖funH P (-1) (fun k => _root_.deriv (U k)) (fun k => (hU k).deriv)‖ := by
  have h := p_delta_sub_p_zero I I0 hv 0
    (funH P (-1) (fun k => _root_.deriv (U k)) (fun k => (hU k).deriv))
  rw [h0 U hU] at h
  exact h

end C7

section P0Eval

lemma integral_sin_q0 (K r : ℝ) (hx : 2 * K * r ≠ 0) :
    ∫ θ in (0 : ℝ)..(2 * π), sin θ * q0LP K r θ = 0 := by
  have : ∀ θ : ℝ, sin θ * q0LP K r θ = (Zvm (2 * K * r))⁻¹ * (sin θ * exp (2 * K * r * cos θ)) := by
    intro θ; unfold q0LP; ring
  simp_rw [this]
  rw [intervalIntegral.integral_const_mul, integral_sin_exp _ hx, mul_zero]

lemma integral_cos_q0 (K r : ℝ) (hfix : r = Ψ (2 * K * r)) :
    ∫ θ in (0 : ℝ)..(2 * π), cos θ * q0LP K r θ = r := by
  have hZ := (Zvm_pos (2 * K * r)).ne'
  have : ∀ θ : ℝ, cos θ * q0LP K r θ = (Zvm (2 * K * r))⁻¹ * (cos θ * exp (2 * K * r * cos θ)) := by
    intro θ; unfold q0LP; ring
  simp_rw [this]
  rw [intervalIntegral.integral_const_mul]
  conv_rhs => rw [hfix]
  have hπ : (2 * π) ≠ 0 := by positivity
  unfold Ψ I1 I0
  have : Zvm (2 * K * r) = ∫ θ in (0 : ℝ)..(2 * π), exp (2 * K * r * cos θ) := rfl
  rw [← this] at *
  have hI0 : (2 * π)⁻¹ * Zvm (2 * K * r) ≠ 0 := by positivity
  field_simp

lemma q0LP_pos (K r θ : ℝ) : 0 < q0LP K r θ := div_pos (exp_pos _) (Zvm_pos _)

/-- `p0formula` on the class-independent vector `U = -q₀ (a cos θ + b sin θ)`:
`-(Z₀²/(Z₀² - 4π²)) a r₀`. -/
theorem p0formula_trig (P : Params) {r₀ : ℝ} (hx : 2 * P.K * r₀ ≠ 0)
    (hfix : r₀ = Ψ (2 * P.K * r₀)) (a b : ℝ) :
    p0formula P r₀ (fun _ θ => -(q0LP P.K r₀ θ * (a * cos θ + b * sin θ))) =
      -(Zvm (2 * P.K * r₀) ^ 2 / (Zvm (2 * P.K * r₀) ^ 2 - 4 * π ^ 2) * a * r₀) := by
  unfold p0formula
  set Z := Zvm (2 * P.K * r₀) with hZ
  have hZ0 : Z ≠ 0 := (Zvm_pos _).ne'
  have hint : ∫ θ in (0 : ℝ)..(2 * π), (1 - 2 * π / (Z ^ 2 * q0LP P.K r₀ θ)) *
      (-(q0LP P.K r₀ θ * (a * cos θ + b * sin θ))) = -(a * r₀) := by
    have hpt : ∀ θ : ℝ, (1 - 2 * π / (Z ^ 2 * q0LP P.K r₀ θ)) *
        (-(q0LP P.K r₀ θ * (a * cos θ + b * sin θ))) =
        -a * (cos θ * q0LP P.K r₀ θ) - b * (sin θ * q0LP P.K r₀ θ) +
          (2 * π / Z ^ 2) * a * cos θ + (2 * π / Z ^ 2) * b * sin θ := by
      intro θ
      have := (q0LP_pos P.K r₀ θ).ne'
      field_simp
      ring
    simp_rw [hpt]
    have c1 : Continuous fun θ : ℝ => cos θ * q0LP P.K r₀ θ := (continuous_cos).mul (continuous_q0LP _ _)
    have c2 : Continuous fun θ : ℝ => sin θ * q0LP P.K r₀ θ := (continuous_sin).mul (continuous_q0LP _ _)
    rw [intervalIntegral.integral_add (((cii c1 _ _).const_mul _).sub ((cii c2 _ _).const_mul _)
        |>.add ((cii (by fun_prop) _ _))) (cii (by fun_prop) _ _),
      intervalIntegral.integral_add (((cii c1 _ _).const_mul _).sub ((cii c2 _ _).const_mul _))
        (cii (by fun_prop) _ _),
      intervalIntegral.integral_sub ((cii c1 _ _).const_mul _) ((cii c2 _ _).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      show (fun θ : ℝ => 2 * π / Z ^ 2 * a * cos θ) = fun θ => (2 * π / Z ^ 2 * a) * cos θ from rfl,
      show (fun θ : ℝ => 2 * π / Z ^ 2 * b * sin θ) = fun θ => (2 * π / Z ^ 2 * b) * sin θ from rfl,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_cos_q0 _ _ hfix, integral_sin_q0 _ _ hx]
    simp
  simp_rw [hint]
  rw [← Finset.sum_mul, P.sum_lam, one_mul]
  ring

end P0Eval

section DExp

variable {P : Params}

lemma sper_q0LP (K r : ℝ) : SPer (q0LP K r) := by
  have h : q0LP K r = q 0 0 (2 * K * r) := (funext (q_zero_eq_q0LP K r 0)).symm
  rw [h]; exact ⟨fun n => q_contDiff _ _ _ n, q_periodic _ _ _⟩

/-- The output of Lemma 7.1 (`lemma71`) for the branch `x_δ = xs δ`, as a hypothesis-shaped
proposition: `|q^i_δ - q₀ - δ ω^i κ q₀| ≤ C δ²` on `[0, 2π]`, for `|δ| < δ₁`. -/
def H71 (P : Params) (r₀ : ℝ) (xs : ℝ → ℝ) (δ₁ C : ℝ) : Prop :=
  ∀ δ : ℝ, |δ| < δ₁ → ∀ i : Idx P.d, ∀ θ : ℝ, 0 ≤ θ → θ ≤ 2 * π →
    |q δ (P.ω i) (xs δ) θ - q0LP P.K r₀ θ - δ * P.ω i * kappaLP P.K r₀ θ * q0LP P.K r₀ θ| ≤
      C * δ ^ 2

/-- `∑ₖ ξᵏ ω^k`. -/
def omSum (P : Params) (ξ : Idx P.d → ℝ) : ℝ := ∑ k, ξ k * P.ω k

/-- `∑ₖ |ξᵏ|`. -/
def l1 (P : Params) (ξ : Idx P.d → ℝ) : ℝ := ∑ k, |ξ k|

/-- `s₁ = ∫ sin θ κ q₀`. -/
def sK (K r : ℝ) : ℝ := ∫ θ in (0 : ℝ)..(2 * π), sin θ * (q0LP K r θ * kappaLP K r θ)

/-- `c₁ = ∫ cos θ κ q₀`. -/
def cK (K r : ℝ) : ℝ := ∫ θ in (0 : ℝ)..(2 * π), cos θ * (q0LP K r θ * kappaLP K r θ)

lemma mom_expand {g : ℝ → ℝ} (hg : Continuous g) (hg1 : ∀ θ, |g θ| ≤ 1) {r₀ : ℝ} {xs : ℝ → ℝ}
    {δ₁ C : ℝ} (h : H71 P r₀ xs δ₁ C) {δ : ℝ} (hδ : |δ| < δ₁) (ξ : Idx P.d → ℝ) :
    |∑ k, ξ k * (∫ θ in (0 : ℝ)..(2 * π), g θ * q δ (P.ω k) (xs δ) θ)
        - (∑ k, ξ k) * (∫ θ in (0 : ℝ)..(2 * π), g θ * q0LP P.K r₀ θ)
        - δ * omSum P ξ * ∫ θ in (0 : ℝ)..(2 * π), g θ * (q0LP P.K r₀ θ * kappaLP P.K r₀ θ)| ≤
      2 * π * (C * δ ^ 2) * l1 P ξ := by
  set G0 := ∫ θ in (0 : ℝ)..(2 * π), g θ * q0LP P.K r₀ θ
  set J := ∫ θ in (0 : ℝ)..(2 * π), g θ * (q0LP P.K r₀ θ * kappaLP P.K r₀ θ)
  have hk : ∀ k, |(∫ θ in (0 : ℝ)..(2 * π), g θ * q δ (P.ω k) (xs δ) θ) - G0 - (δ * P.ω k) * J| ≤
      2 * π * (C * δ ^ 2) := fun k =>
    int_expand hg hg1 (q_contDiff _ _ _ 0).continuous (continuous_q0LP _ _)
      ((continuous_q0LP _ _).mul (continuous_kappaLP _ _)) (fun θ hθ => by
        have := h δ hδ k θ hθ.1 hθ.2
        have e : q δ (P.ω k) (xs δ) θ - q0LP P.K r₀ θ - (δ * P.ω k) *
            (q0LP P.K r₀ θ * kappaLP P.K r₀ θ) =
            q δ (P.ω k) (xs δ) θ - q0LP P.K r₀ θ - δ * P.ω k * kappaLP P.K r₀ θ * q0LP P.K r₀ θ := by
          ring
        rw [e]; exact this)
  have e : ∑ k, ξ k * (∫ θ in (0 : ℝ)..(2 * π), g θ * q δ (P.ω k) (xs δ) θ)
        - (∑ k, ξ k) * G0 - δ * omSum P ξ * J =
      ∑ k, ξ k * ((∫ θ in (0 : ℝ)..(2 * π), g θ * q δ (P.ω k) (xs δ) θ) - G0 - (δ * P.ω k) * J) := by
    unfold omSum
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
    rw [show ∑ i, δ * (ξ i * P.ω i) * J = ∑ x, ξ x * (δ * P.ω x * J) from
      Finset.sum_congr rfl fun k _ => by ring]
  rw [e]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  unfold l1
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [abs_mul]
  nlinarith [hk k, abs_nonneg (ξ k)]

end DExp

section DExp2

open Nonlin

variable {P : Params}

/-- The first-order term of `a`: `a* = K δ (∑ ξω) s₁`. -/
def aStar (P : Params) (r₀ δ : ℝ) (ξ : Idx P.d → ℝ) : ℝ := P.K * (δ * omSum P ξ * sK P.K r₀)

/-- The first-order term of `b`: `b* = -K δ (∑ ξω) c₁`. -/
def bStar (P : Params) (r₀ δ : ℝ) (ξ : Idx P.d → ℝ) : ℝ := -P.K * (δ * omSum P ξ * cK P.K r₀)

/-- The first-order term of `D_δ(ξ)`: `-∂_θ (q₀ (a* cos θ + b* sin θ))`, the same in all classes
(`= δ (∑ ξω) · (-∂_θ (q₀ J∗(κ q₀)))` since `J∗(κq₀) = a* cos + b* sin` up to the factor). -/
def Dstar (P : Params) (r₀ δ : ℝ) (ξ : Idx P.d → ℝ) : Hd P :=
  -(mapH P Kuramoto.deriv (qprod P 0 (fun _ => q0LP P.K r₀) (fun _ => sper_q0LP _ _)
    (aStar P r₀ δ ξ) (bStar P r₀ δ ξ)))

lemma JA_expand {r₀ : ℝ} {xs : ℝ → ℝ} {δ₁ C : ℝ} (h : H71 P r₀ xs δ₁ C)
    {δ : ℝ} (hδ : |δ| < δ₁) {ξ : Idx P.d → ℝ} (hξ : ∑ k, ξ k = 0) :
    |JA P ξ (funH P (-1) (qvec P δ (xs δ)) (smoothPer_qvec δ (xs δ))) - aStar P r₀ δ ξ| ≤
      |P.K| * (2 * π * (C * δ ^ 2) * l1 P ξ) := by
  have := mom_expand (P := P) continuous_sin (fun θ => abs_sin_le_one θ) h hδ ξ
  rw [hξ, zero_mul, sub_zero] at this
  have e : JA P ξ (funH P (-1) (qvec P δ (xs δ)) (smoothPer_qvec δ (xs δ))) - aStar P r₀ δ ξ =
      P.K * ((∑ k, ξ k * ∫ θ in (0 : ℝ)..(2 * π), sin θ * q δ (P.ω k) (xs δ) θ) -
        δ * omSum P ξ * sK P.K r₀) := by
    unfold JA aStar sK
    rw [momSH_funH ξ (smoothPer_qvec δ (xs δ)) (-1)]
    simp only [qvec]
    ring
  rw [e, abs_mul]
  exact mul_le_mul_of_nonneg_left this (abs_nonneg _)

lemma JB_expand {r₀ : ℝ} {xs : ℝ → ℝ} {δ₁ C : ℝ} (h : H71 P r₀ xs δ₁ C)
    {δ : ℝ} (hδ : |δ| < δ₁) {ξ : Idx P.d → ℝ} (hξ : ∑ k, ξ k = 0) :
    |JB P ξ (funH P (-1) (qvec P δ (xs δ)) (smoothPer_qvec δ (xs δ))) - bStar P r₀ δ ξ| ≤
      |P.K| * (2 * π * (C * δ ^ 2) * l1 P ξ) := by
  have := mom_expand (P := P) continuous_cos (fun θ => abs_cos_le_one θ) h hδ ξ
  rw [hξ, zero_mul, sub_zero] at this
  have e : JB P ξ (funH P (-1) (qvec P δ (xs δ)) (smoothPer_qvec δ (xs δ))) - bStar P r₀ δ ξ =
      -P.K * ((∑ k, ξ k * ∫ θ in (0 : ℝ)..(2 * π), cos θ * q δ (P.ω k) (xs δ) θ) -
        δ * omSum P ξ * cK P.K r₀) := by
    unfold JB bStar cK
    rw [momCH_funH ξ (smoothPer_qvec δ (xs δ)) (-1)]
    simp only [qvec]
    ring
  rw [e, abs_mul, abs_neg]
  exact mul_le_mul_of_nonneg_left this (abs_nonneg _)

end DExp2

section DExp3

open Nonlin

variable {P : Params}

lemma trig_diff_bound {q q0 a b a' b' c s ε M0 : ℝ} (hc : |c| ≤ 1) (hs : |s| ≤ 1)
    (hq : |q - q0| ≤ ε) (hM : |q0| ≤ M0) :
    |q * (a * c + b * s) - q0 * (a' * c + b' * s)| ≤
      ε * (|a| + |b|) + M0 * (|a - a'| + |b - b'|) := by
  have e : q * (a * c + b * s) - q0 * (a' * c + b' * s) =
      (q - q0) * (a * c + b * s) + q0 * ((a - a') * c + (b - b') * s) := by ring
  rw [e]
  have h1 : |a * c + b * s| ≤ |a| + |b| := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    nlinarith [abs_nonneg a, abs_nonneg b]
  have h2 : |(a - a') * c + (b - b') * s| ≤ |a - a'| + |b - b'| := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    nlinarith [abs_nonneg (a - a'), abs_nonneg (b - b')]
  have hε : 0 ≤ ε := (abs_nonneg _).trans hq
  have hM0 : 0 ≤ M0 := (abs_nonneg _).trans hM
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have := abs_nonneg (a * c + b * s)
  have := abs_nonneg ((a - a') * c + (b - b') * s)
  have := abs_nonneg (q - q0)
  have := abs_nonneg q0
  gcongr

lemma abs_omSum_le (ξ : Idx P.d → ℝ) : |omSum P ξ| ≤ (∑ k, |P.ω k|) * l1 P ξ := by
  unfold omSum l1
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [abs_mul]
  have : |P.ω k| ≤ ∑ k, |P.ω k| :=
    Finset.single_le_sum (f := fun k => |P.ω k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ k)
  nlinarith [abs_nonneg (ξ k), abs_nonneg (P.ω k)]

/-- **Expansion of `D_δ(ξ)`** (from Lemma 7.1): for `∑ ξ = 0` and `|δ| ≤ 1`,
`‖D_δ(ξ) - D*_δ(ξ)‖_{-1} ≤ C δ² ∑|ξ|` and `‖D*_δ(ξ)‖_{-1} ≤ C |δ| ∑|ξ|`. -/
theorem D_expansion {r₀ : ℝ} {xs : ℝ → ℝ} {δ₁ C : ℝ} (h : H71 P r₀ xs δ₁ C) (hC : 0 ≤ C) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ δ : ℝ, |δ| < δ₁ → |δ| ≤ 1 → ∀ ξ : Idx P.d → ℝ, ∑ k, ξ k = 0 →
      ‖DNof P (qvec P δ (xs δ)) (smoothPer_qvec δ (xs δ)) ξ - Dstar P r₀ δ ξ‖ ≤ C' * δ ^ 2 * l1 P ξ ∧
        ‖Dstar P r₀ δ ξ‖ ≤ C' * |δ| * l1 P ξ := by
  obtain ⟨M0, hM0⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π)).exists_bound_of_continuousOn
    (continuous_q0LP P.K r₀).continuousOn
  obtain ⟨M1, hM1⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π)).exists_bound_of_continuousOn
    ((continuous_q0LP P.K r₀).mul (continuous_kappaLP P.K r₀)).continuousOn
  have hM00 : 0 ≤ M0 := (norm_nonneg _).trans (hM0 0 ⟨le_rfl, by positivity⟩)
  have hM10 : 0 ≤ M1 := (norm_nonneg _).trans (hM1 0 ⟨le_rfl, by positivity⟩)
  set Ω := ∑ k, |P.ω k| with hΩ
  have hΩ0 : 0 ≤ Ω := Finset.sum_nonneg fun k _ => abs_nonneg _
  set A := |P.K| * Ω * (|sK P.K r₀| + |cK P.K r₀|) with hA
  set E := |P.K| * (2 * π) * C with hE
  have hA0 : 0 ≤ A := by positivity
  have hE0 : 0 ≤ E := by positivity
  have hq0 : SmoothPer P (fun _ => q0LP P.K r₀) := fun _ => sper_q0LP _ _
  set CQ0 := CQ P 0 (fun _ => q0LP P.K r₀) hq0 with hCQ
  have hCQ0 : 0 ≤ CQ0 := by rw [hCQ]; unfold Nonlin.CQ; positivity
  refine ⟨((Ω * M1 + C) * (A + 2 * E) + 2 * M0 * E) + A * CQ0, by positivity, ?_⟩
  intro δ hδ hδ1 ξ hξ
  have hl1 : 0 ≤ l1 P ξ := Finset.sum_nonneg fun k _ => abs_nonneg _
  have hδ0 := abs_nonneg δ
  have hδ2 : δ ^ 2 = |δ| * |δ| := by rw [← sq_abs, sq]
  have hδ2' : δ ^ 2 ≤ |δ| := by rw [hδ2]; nlinarith
  have hAx := JA_expand h hδ hξ
  have hBx := JB_expand h hδ hξ
  set a := JA P ξ (funH P (-1) (qvec P δ (xs δ)) (smoothPer_qvec δ (xs δ)))
  set b := JB P ξ (funH P (-1) (qvec P δ (xs δ)) (smoothPer_qvec δ (xs δ)))
  have hσ := abs_omSum_le (P := P) ξ
  have ha1 : |aStar P r₀ δ ξ| ≤ |P.K| * (|δ| * (Ω * l1 P ξ)) * |sK P.K r₀| := by
    unfold aStar
    rw [abs_mul, abs_mul, abs_mul]
    have : |δ| * |omSum P ξ| ≤ |δ| * (Ω * l1 P ξ) := mul_le_mul_of_nonneg_left hσ hδ0
    have h3 := abs_nonneg (sK P.K r₀)
    calc |P.K| * (|δ| * |omSum P ξ| * |sK P.K r₀|) ≤ |P.K| * (|δ| * (Ω * l1 P ξ) * |sK P.K r₀|) := by
          gcongr
      _ = _ := by ring
  have hb1 : |bStar P r₀ δ ξ| ≤ |P.K| * (|δ| * (Ω * l1 P ξ)) * |cK P.K r₀| := by
    unfold bStar
    rw [abs_mul, abs_mul, abs_mul, abs_neg]
    have : |δ| * |omSum P ξ| ≤ |δ| * (Ω * l1 P ξ) := mul_le_mul_of_nonneg_left hσ hδ0
    have h3 := abs_nonneg (cK P.K r₀)
    calc |P.K| * (|δ| * |omSum P ξ| * |cK P.K r₀|) ≤ |P.K| * (|δ| * (Ω * l1 P ξ) * |cK P.K r₀|) := by
          gcongr
      _ = _ := by ring
  have hstar : |aStar P r₀ δ ξ| + |bStar P r₀ δ ξ| ≤ A * |δ| * l1 P ξ := by
    calc _ ≤ |P.K| * (|δ| * (Ω * l1 P ξ)) * (|sK P.K r₀| + |cK P.K r₀|) := by linarith
      _ = _ := by rw [hA]; ring
  have hdiff : |a - aStar P r₀ δ ξ| + |b - bStar P r₀ δ ξ| ≤ 2 * (E * δ ^ 2 * l1 P ξ) := by
    have : |P.K| * (2 * π * (C * δ ^ 2) * l1 P ξ) = E * δ ^ 2 * l1 P ξ := by rw [hE]; ring
    linarith
  have hab : |a| + |b| ≤ (A + 2 * E) * |δ| * l1 P ξ := by
    have h1 : |a| ≤ |aStar P r₀ δ ξ| + |a - aStar P r₀ δ ξ| := by
      have := abs_add_le (aStar P r₀ δ ξ) (a - aStar P r₀ δ ξ); simpa using this
    have h2 : |b| ≤ |bStar P r₀ δ ξ| + |b - bStar P r₀ δ ξ| := by
      have := abs_add_le (bStar P r₀ δ ξ) (b - bStar P r₀ δ ξ); simpa using this
    have h3 : E * δ ^ 2 * l1 P ξ ≤ E * |δ| * l1 P ξ := by gcongr
    nlinarith
  -- the bound on the profile difference
  have hqj : ∀ j : Idx P.d, ∀ θ ∈ Icc (0 : ℝ) (2 * π),
      |q δ (P.ω j) (xs δ) θ - q0LP P.K r₀ θ| ≤ (Ω * M1 + C) * |δ| := by
    intro j θ hθ
    have h1 := h δ hδ j θ hθ.1 hθ.2
    have h2 : |δ * P.ω j * kappaLP P.K r₀ θ * q0LP P.K r₀ θ| ≤ |δ| * Ω * M1 := by
      have e : δ * P.ω j * kappaLP P.K r₀ θ * q0LP P.K r₀ θ =
          δ * P.ω j * (q0LP P.K r₀ θ * kappaLP P.K r₀ θ) := by ring
      rw [e, abs_mul, abs_mul]
      have hω : |P.ω j| ≤ Ω :=
        Finset.single_le_sum (f := fun k => |P.ω k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
      have hm : |q0LP P.K r₀ θ * kappaLP P.K r₀ θ| ≤ M1 := by
        simpa [Real.norm_eq_abs] using hM1 θ hθ
      have := abs_nonneg (q0LP P.K r₀ θ * kappaLP P.K r₀ θ)
      have := abs_nonneg (P.ω j)
      have hmul : |δ| * |P.ω j| * |q0LP P.K r₀ θ * kappaLP P.K r₀ θ| ≤ |δ| * Ω * M1 := by gcongr
      exact hmul
    have h3 := abs_sub_abs_le_abs_sub (q δ (P.ω j) (xs δ) θ - q0LP P.K r₀ θ)
      (δ * P.ω j * kappaLP P.K r₀ θ * q0LP P.K r₀ θ)
    have h4 := abs_nonneg (δ * P.ω j * kappaLP P.K r₀ θ * q0LP P.K r₀ θ)
    nlinarith [hδ2']
  -- sup bound of the difference of the two products
  have hsup : ∀ j : Idx P.d, ∀ θ ∈ Icc (0 : ℝ) (2 * π),
      |q δ (P.ω j) (xs δ) θ * (a * cos θ + b * sin θ) -
        q0LP P.K r₀ θ * (aStar P r₀ δ ξ * cos θ + bStar P r₀ δ ξ * sin θ)| ≤
      ((Ω * M1 + C) * (A + 2 * E) + 2 * M0 * E) * δ ^ 2 * l1 P ξ := by
    intro j θ hθ
    have := trig_diff_bound (a := a) (b := b) (a' := aStar P r₀ δ ξ) (b' := bStar P r₀ δ ξ)
      (abs_cos_le_one θ) (abs_sin_le_one θ) (hqj j θ hθ)
      (by simpa [Real.norm_eq_abs] using hM0 θ hθ)
    refine this.trans ?_
    have hε : 0 ≤ (Ω * M1 + C) * |δ| := by positivity
    have e1 : (Ω * M1 + C) * |δ| * ((A + 2 * E) * |δ| * l1 P ξ) =
        (Ω * M1 + C) * (A + 2 * E) * δ ^ 2 * l1 P ξ := by rw [hδ2]; ring
    have e2 : (Ω * M1 + C) * |δ| * (|a| + |b|) ≤ (Ω * M1 + C) * |δ| * ((A + 2 * E) * |δ| * l1 P ξ) :=
      mul_le_mul_of_nonneg_left hab hε
    have e3 : M0 * (|a - aStar P r₀ δ ξ| + |b - bStar P r₀ δ ξ|) ≤ M0 * (2 * (E * δ ^ 2 * l1 P ξ)) :=
      mul_le_mul_of_nonneg_left hdiff hM00
    nlinarith
  constructor
  · -- `D - D*`
    have s1 : SmoothPer P (fun j θ => qvec P δ (xs δ) j θ * (a * cos θ + b * sin θ)) :=
      fun j => sper_mul_trig (smoothPer_qvec δ (xs δ) j) _ _
    have s2 : SmoothPer P (fun j θ => q0LP P.K r₀ θ *
        (aStar P r₀ δ ξ * cos θ + bStar P r₀ δ ξ * sin θ)) :=
      fun j => sper_mul_trig (sper_q0LP _ _) _ _
    have s3 : SmoothPer P (fun j θ => qvec P δ (xs δ) j θ * (a * cos θ + b * sin θ) -
        q0LP P.K r₀ θ * (aStar P r₀ δ ξ * cos θ + bStar P r₀ δ ξ * sin θ)) := fun j => by
      have := (s1 j).add ((s2 j).const_mul (-1))
      have e : (fun θ => qvec P δ (xs δ) j θ * (a * cos θ + b * sin θ) -
          q0LP P.K r₀ θ * (aStar P r₀ δ ξ * cos θ + bStar P r₀ δ ξ * sin θ)) =
          fun θ => qvec P δ (xs δ) j θ * (a * cos θ + b * sin θ) +
            (-1) * (q0LP P.K r₀ θ * (aStar P r₀ δ ξ * cos θ + bStar P r₀ δ ξ * sin θ)) := by
        funext θ; ring
      show SPer (fun θ => qvec P δ (xs δ) j θ * (a * cos θ + b * sin θ) -
          q0LP P.K r₀ θ * (aStar P r₀ δ ξ * cos θ + bStar P r₀ δ ξ * sin θ))
      rw [e]; exact this
    have hDeq : DNof P (qvec P δ (xs δ)) (smoothPer_qvec δ (xs δ)) ξ - Dstar P r₀ δ ξ =
        -(mapH P Kuramoto.deriv (funH P 0 (fun j θ =>
          qvec P δ (xs δ) j θ * (a * cos θ + b * sin θ) -
            q0LP P.K r₀ θ * (aStar P r₀ δ ξ * cos θ + bStar P r₀ δ ξ * sin θ)) s3)) := by
      rw [funH_sub s1 s2]
      unfold DNof Dstar qprod
      simp only [map_sub]
      abel
    rw [hDeq, norm_neg]
    refine (norm_mapH_le P _ 1 zero_le_one (fun x => by rw [Kuramoto.norm_deriv, one_mul]) _).trans ?_
    rw [one_mul]
    refine norm_funH_zero_le P s3 (fun j θ hθ => ?_)
    have h5 := hsup j θ hθ
    simp only [qvec]
    refine h5.trans ?_
    have := mul_nonneg (mul_nonneg (mul_nonneg hA0 hCQ0) (sq_nonneg δ)) hl1
    nlinarith
  · -- `D*`
    unfold Dstar
    rw [norm_neg]
    refine (norm_mapH_le P _ 1 zero_le_one (fun x => by rw [Kuramoto.norm_deriv, one_mul]) _).trans ?_
    rw [one_mul]
    refine (norm_qprod_le P hq0 0 _ _).trans ?_
    calc _ ≤ A * |δ| * l1 P ξ * CQ0 := mul_le_mul_of_nonneg_right hstar hCQ0
      _ ≤ _ := by
        have hC1 : 0 ≤ (Ω * M1 + C) * (A + 2 * E) + 2 * M0 * E := by positivity
        nlinarith [mul_nonneg (mul_nonneg hC1 hδ0) hl1]

end DExp3

section F3

open Nonlin

variable {P : Params}

lemma norm_pCLM_le' {δ : ℝ} {D : ProfileData P} (I : LinearInputs P δ D) (ψ : ℝ) (u : Hd P) :
    ‖I.prof.pCLM (-1) ψ u‖ ≤ ‖I.prof.v0 1‖ * ‖u‖ := by
  rw [ProfileData.pCLM_apply, Real.norm_eq_abs]
  refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  rw [neg_neg, norm_rotH]

/-- `D*_δ(ξ) = ∂_θ U` for the class-independent primitive `U = -q₀ (a* cos + b* sin)`. -/
lemma Dstar_eq_funH (P : Params) (r₀ δ : ℝ) (ξ : Idx P.d → ℝ)
    (hd : SmoothPer P (fun k => _root_.deriv ((fun (_ : Idx P.d) θ =>
      -(q0LP P.K r₀ θ * (aStar P r₀ δ ξ * cos θ + bStar P r₀ δ ξ * sin θ))) k))) :
    funH P (-1) (fun k => _root_.deriv ((fun (_ : Idx P.d) θ =>
      -(q0LP P.K r₀ θ * (aStar P r₀ δ ξ * cos θ + bStar P r₀ δ ξ * sin θ))) k)) hd =
    Dstar P r₀ δ ξ := by
  set W : Idx P.d → ℝ → ℝ := fun _ θ => q0LP P.K r₀ θ * (aStar P r₀ δ ξ * cos θ + bStar P r₀ δ ξ * sin θ)
    with hW
  have hWs : SmoothPer P W := fun _ => sper_mul_trig (sper_q0LP _ _) _ _
  have hU : SmoothPer P (fun k θ => (-1 : ℝ) * W k θ) := fun k => (hWs k).const_mul (-1)
  have e : (fun (_ : Idx P.d) θ => -(q0LP P.K r₀ θ * (aStar P r₀ δ ξ * cos θ +
      bStar P r₀ δ ξ * sin θ))) = fun k θ => (-1 : ℝ) * W k θ := by
    funext k θ; simp [hW]
  rw [funH_congr (P := P) (-1) (by rw [e]) hd (fun k => (hU k).deriv)]
  have h1 := funH_deriv hU 0
  rw [zero_sub] at h1
  rw [h1, funH_smul hWs (-1) 0]
  unfold Dstar qprod
  simp [hW]

/-- **Proposition 7.3** (F3). Under the hypotheses below, for `|δ| < δ₁`, `|δ| ≤ 1` and every `ξ`
with `∑ ξᵏ = 0`:
`|b_δ(ξ) - δ ∑ₖ ξᵏ ω^k| ≤ C δ² ∑ₖ |ξᵏ|`, where `b_δ(ξ) = -Re p_δ(D_δ(ξ))` is `driftB`, i.e. `b = δ ∑ ξᵏ ω^k + O(δ²)`, `c_b = 1`.

Sign convention: `p_ψ` is normalised against the tangent `∂_ψ q_ψ = R_ψ b_0`, `b_0 = -∂_θ q_0`,
so the scheme's functional is `-Re pCLM(-1)` (the raw `pCLM` is normalised against `+∂_θ q`) and
`driftB` carries the minus sign; then `c_b = +1` as in [LP, Prop. 7.3]. (An earlier remark about a
sign slip in [LP] was wrong: the discrepancy was our convention.)

Hypotheses: `H71` is the output of Lemma 7.1 (`lemma71`), `hv` is the C7 closeness of `v_0(δ)` and
`v_0(0)` (level `1`), `h0` the identification of `p_0` (`P0Explicit`), `hfix : r₀ = Ψ(2Kr₀)`. -/
theorem prop_exp_b {r₀ : ℝ} {xs : ℝ → ℝ} {δ₁ C Cv : ℝ} (hx : 2 * P.K * r₀ ≠ 0)
    (hfix : r₀ = Ψ (2 * P.K * r₀)) (h : H71 P r₀ xs δ₁ C) (hC : 0 ≤ C)
    (hδ₁ : 0 < δ₁) {D : ∀ δ, |δ| < δ₁ → ProfileData P}
    (I : ∀ δ (h : |δ| < δ₁), LinearInputs P δ (D δ h)) (hCv : 0 ≤ Cv)
    (hv : ∀ δ (h : |δ| < δ₁), ‖(I δ h).prof.v0 1 - (I 0 (by simpa using hδ₁)).prof.v0 1‖ ≤ Cv * |δ|)
    (h0 : P0Explicit (I 0 (by simpa using hδ₁)) r₀) :
    ∃ C'' : ℝ, 0 ≤ C'' ∧ ∀ δ : ℝ, ∀ hδ : |δ| < δ₁, |δ| ≤ 1 → ∀ ξ : Idx P.d → ℝ, ∑ k, ξ k = 0 →
      |driftB (I δ hδ) (qvec P δ (xs δ)) (smoothPer_qvec δ (xs δ)) ξ - δ * omSum P ξ| ≤ C'' * δ ^ 2 * l1 P ξ := by
  obtain ⟨C', hC', hD⟩ := D_expansion h hC
  have hKr : P.K * r₀ ≠ 0 := by
    intro h'; apply hx; rw [mul_assoc, h', mul_zero]
  refine ⟨(‖(I 0 (by simpa using hδ₁)).prof.v0 1‖ + Cv) * C' + Cv * C', by positivity, ?_⟩
  intro δ hδ hδ1 ξ hξ
  obtain ⟨hD1, hD2⟩ := hD δ hδ hδ1 ξ hξ
  have hl1 : 0 ≤ l1 P ξ := Finset.sum_nonneg fun k _ => abs_nonneg _
  have hδ0 := abs_nonneg δ
  have hδ2 : δ ^ 2 = |δ| * |δ| := by rw [← sq_abs, sq]
  set U : Idx P.d → ℝ → ℝ := fun _ θ => -(q0LP P.K r₀ θ *
    (aStar P r₀ δ ξ * cos θ + bStar P r₀ δ ξ * sin θ)) with hU
  have hUs : SmoothPer P U := fun _ => by
    have := (sper_mul_trig (sper_q0LP P.K r₀) (aStar P r₀ δ ξ) (bStar P r₀ δ ξ)).const_mul (-1)
    simpa [hU] using this
  have hDU := Dstar_eq_funH P r₀ δ ξ (fun k => (hUs k).deriv)
  -- the explicit value of `p_0(D*)`
  have hval : p0formula P r₀ U = -(δ * omSum P ξ) := by
    rw [hU, p0formula_trig P hx hfix]
    have hcb := cb_eq_one P.K r₀ hKr
    unfold aStar sK
    set Z := Zvm (2 * P.K * r₀)
    set S := ∫ θ in (0 : ℝ)..(2 * π), sin θ * (q0LP P.K r₀ θ * kappaLP P.K r₀ θ)
    linear_combination (-(δ * omSum P ξ)) * hcb
  have h3 := p_delta_expansion (I δ hδ) (I 0 (by simpa using hδ₁)) (hv δ hδ) h0 hUs
  rw [hDU, hval] at h3
  -- the difference `D - D*`
  have h2 : |(driftB (I δ hδ) (qvec P δ (xs δ)) (smoothPer_qvec δ (xs δ)) ξ) + (((I δ hδ).prof.pCLM (-1) 0 (Dstar P r₀ δ ξ)))| ≤
      ‖(I δ hδ).prof.v0 1‖ * (C' * δ ^ 2 * l1 P ξ) := by
    unfold driftB
    rw [neg_add_eq_sub, ← neg_sub, abs_neg, ← map_sub]
    refine (Real.norm_eq_abs _).symm.le.trans ((norm_pCLM_le' (I δ hδ) 0 _).trans ?_)
    exact mul_le_mul_of_nonneg_left hD1 (norm_nonneg _)
  have hv0 : ‖(I δ hδ).prof.v0 1‖ ≤ ‖(I 0 (by simpa using hδ₁)).prof.v0 1‖ + Cv := by
    have := norm_sub_norm_le ((I δ hδ).prof.v0 1) ((I 0 (by simpa using hδ₁)).prof.v0 1)
    have h5 := hv δ hδ
    nlinarith
  have h4 : |((I δ hδ).prof.pCLM (-1) 0 (Dstar P r₀ δ ξ)) + δ * omSum P ξ| ≤
      Cv * |δ| * (C' * |δ| * l1 P ξ) := by
    have h6 : |((I δ hδ).prof.pCLM (-1) 0 (Dstar P r₀ δ ξ)) + δ * omSum P ξ| ≤
        Cv * |δ| * ‖Dstar P r₀ δ ξ‖ := by
      simpa [sub_neg_eq_add] using h3
    exact h6.trans (mul_le_mul_of_nonneg_left hD2 (mul_nonneg hCv hδ0))
  set X := ((I δ hδ).prof.pCLM (-1) 0 (Dstar P r₀ δ ξ))
  have hsplit : driftB (I δ hδ) (qvec P δ (xs δ)) (smoothPer_qvec δ (xs δ)) ξ - δ * omSum P ξ =
      (driftB (I δ hδ) (qvec P δ (xs δ)) (smoothPer_qvec δ (xs δ)) ξ + X) - (X + δ * omSum P ξ) := by ring
  rw [hsplit]
  refine (abs_sub _ _).trans ?_
  have hn : 0 ≤ C' * δ ^ 2 * l1 P ξ := by positivity
  have e1 : ‖(I δ hδ).prof.v0 1‖ * (C' * δ ^ 2 * l1 P ξ) ≤
      (‖(I 0 (by simpa using hδ₁)).prof.v0 1‖ + Cv) * (C' * δ ^ 2 * l1 P ξ) := mul_le_mul_of_nonneg_right hv0 hn
  have e2 : Cv * |δ| * (C' * |δ| * l1 P ξ) = Cv * (C' * δ ^ 2 * l1 P ξ) := by rw [hδ2]; ring
  nlinarith

end F3

end Kuramoto
