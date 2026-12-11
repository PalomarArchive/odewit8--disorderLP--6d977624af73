module

public import KuramotoLean.LinearInputs
public import KuramotoLean.Measures
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Embedding smooth periodic function vectors into `Hd` (block C1/C5 glue)

Luçon–Poquet, arXiv:1505.00497, §2.3, App. B.

A vector `u = (uᵏ)ₖ` of smooth `2π`-periodic real functions defines an element `funH P s u` of
`Hd P` at every level `s`. Component `k` is `√λᵏ` times the sequence
`n ↦ (n+1)^s û^k_{n+1}`, where `û_m = (2π)⁻¹ ∫₀^{2π} u(θ) e^{-imθ} dθ` (same convention as
`measCoeff`, `Hd.coeff` and `ProbVec.toHd`).

Results, for `SmoothPer` vectors:

* decay `|û_m| ≤ C_j |m|^{-j}` for every `j` (`SPer.fc_decay`), hence `funH` makes sense at every
  level;
* linearity, compatibility with `inclH`, with `∂_θ` (`funH_deriv`) and with rotations
  (`funH_rot`, for the convention `rotv ψ v k t = v k (t - ψ)` of `Linear.lean`);
* the pairing identity `funH_pairing`: for a vector of probability measures `p` and smooth
  mean-zero `u`, `∑ₖ λᵏ ∫ uᵏ dpᵏ = 4π ⟨p.toHd (-s), funH s u⟩_ℝ` for `s > 1/2`.
  The factor `4π` is `2π` (the normalisation `(2π)⁻¹` of both coefficients, squared against the
  Parseval factor `2π`) times `2` (the modes `±m` are stored once, `û_{-m} = conj û_m`).
-/

@[expose] public section

noncomputable section

open Real MeasureTheory intervalIntegral
open scoped ComplexConjugate

namespace Kuramoto

variable (P : Params)

/-! ## Smooth periodic functions and their Fourier coefficients -/

/-- A smooth (`C^n` for all `n`) `2π`-periodic real function. -/
structure SPer (f : ℝ → ℝ) : Prop where
  /-- `f` is `C^n` for every `n`. -/
  cd : ∀ n : ℕ, ContDiff ℝ n f
  /-- `f` is `2π`-periodic. -/
  per : Per f

/-- A vector of smooth `2π`-periodic functions, one per frequency class. -/
def SmoothPer (u : Idx P.d → ℝ → ℝ) : Prop := ∀ k, SPer (u k)

lemma SPer.cont {f : ℝ → ℝ} (h : SPer f) : Continuous f := (h.cd 0).continuous

lemma SPer.deriv {f : ℝ → ℝ} (h : SPer f) : SPer (_root_.deriv f) :=
  ⟨fun n => cd_deriv (n := n) (h.cd (n + 1)), h.per.deriv⟩

lemma SPer.add {f g : ℝ → ℝ} (hf : SPer f) (hg : SPer g) : SPer (fun x => f x + g x) :=
  ⟨fun n => (hf.cd n).add (hg.cd n), fun x => by simp [hf.per x, hg.per x]⟩

lemma SPer.const_mul {f : ℝ → ℝ} (c : ℝ) (hf : SPer f) : SPer (fun x => c * f x) :=
  ⟨fun n => contDiff_const.mul (hf.cd n), fun x => by simp [hf.per x]⟩

lemma SPer.sub {f g : ℝ → ℝ} (hf : SPer f) (hg : SPer g) : SPer (fun x => f x - g x) :=
  ⟨fun n => (hf.cd n).sub (hg.cd n), fun x => by simp [hf.per x, hg.per x]⟩

lemma SPer.zero : SPer (fun _ => (0 : ℝ)) := ⟨fun _ => contDiff_const, fun _ => rfl⟩

lemma SPer.rot {f : ℝ → ℝ} (ψ : ℝ) (hf : SPer f) : SPer (fun t => f (t - ψ)) :=
  ⟨fun n => (hf.cd n).comp (contDiff_id.sub contDiff_const),
    fun x => by
      have := hf.per (x - ψ)
      simp only [← sub_add_eq_add_sub] at this ⊢
      exact this⟩

/-- The character `θ ↦ e^{-imθ}`. -/
def eN (m : ℤ) (θ : ℝ) : ℂ := Complex.exp (-(m : ℂ) * Complex.I * (θ : ℂ))

lemma eN_hasDerivAt (m : ℤ) (θ : ℝ) :
    HasDerivAt (eN m) (-(m : ℂ) * Complex.I * eN m θ) θ := by
  have h : HasDerivAt (fun z : ℂ => Complex.exp (-(m : ℂ) * Complex.I * z))
      (Complex.exp (-(m : ℂ) * Complex.I * (θ : ℂ)) * (-(m : ℂ) * Complex.I)) (θ : ℂ) :=
    ((hasDerivAt_id (θ : ℂ)).const_mul (-(m : ℂ) * Complex.I)).cexp |>.congr_deriv (by simp)
  have := h.comp_ofReal
  unfold eN
  convert this using 1
  ring

lemma eN_continuous (m : ℤ) : Continuous (eN m) := by unfold eN; fun_prop

lemma eN_periodic (m : ℤ) (θ : ℝ) : eN m (θ + 2 * π) = eN m θ := by
  unfold eN
  have : -(m : ℂ) * Complex.I * ((θ + 2 * π : ℝ) : ℂ) =
      -(m : ℂ) * Complex.I * (θ : ℂ) + (-m : ℤ) * (2 * π * Complex.I) := by
    push_cast; ring
  rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma eN_add (m : ℤ) (θ ψ : ℝ) : eN m (θ + ψ) = eN m θ * eN m ψ := by
  unfold eN
  rw [← Complex.exp_add]; congr 1; push_cast; ring

/-- The normalised Fourier coefficient `û_m = (2π)⁻¹ ∫₀^{2π} u(θ) e^{-imθ} dθ`. -/
def fc (u : ℝ → ℝ) (m : ℤ) : ℂ :=
  (((2 * π)⁻¹ : ℝ) : ℂ) * ∫ θ in (0 : ℝ)..(2 * π), (u θ : ℂ) * eN m θ

lemma norm_eN (m : ℤ) (θ : ℝ) : ‖eN m θ‖ = 1 := by
  unfold eN
  have : -(m : ℂ) * Complex.I * (θ : ℂ) = ((-(m * θ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

lemma continuous_ofReal_mul_eN {f : ℝ → ℝ} (hf : Continuous f) (m : ℤ) :
    Continuous fun θ => (f θ : ℂ) * eN m θ :=
  (Complex.continuous_ofReal.comp hf).mul (eN_continuous m)

/-- `‖û_m‖` is bounded by a bound for `|u|` on `[0, 2π]`. -/
lemma norm_fc_le {f : ℝ → ℝ} (hf : Continuous f) :
    ∃ C, 0 ≤ C ∧ ∀ m : ℤ, ‖fc f m‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π)).exists_bound_of_continuousOn
    hf.continuousOn
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨le_rfl, by positivity⟩)
  refine ⟨C, hC0, fun m => ?_⟩
  unfold fc
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2 * π) (C := C)
    (f := fun θ => (f θ : ℂ) * eN m θ) (fun θ hθ => by
      rw [Set.uIoc_of_le (by positivity)] at hθ
      rw [norm_mul, norm_eN, mul_one, Complex.norm_real]
      exact hC θ ⟨hθ.1.le, hθ.2⟩)
  rw [sub_zero, abs_of_nonneg (by positivity)] at h
  calc (2 * π)⁻¹ * ‖∫ θ in (0 : ℝ)..(2 * π), (f θ : ℂ) * eN m θ‖ ≤ (2 * π)⁻¹ * (C * (2 * π)) := by
        gcongr
    _ = C := by field_simp

/-- `û` of the derivative: `(u')^_m = i m û_m` (integration by parts over a period). -/
lemma fc_deriv {f : ℝ → ℝ} (hf : SPer f) (m : ℤ) :
    fc (_root_.deriv f) m = Complex.I * (m : ℂ) * fc f m := by
  have hd : Differentiable ℝ f := cd_diff (n := 0) (by simpa using hf.cd 1)
  have hdc : Continuous (_root_.deriv f) := hf.deriv.cont
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := 2 * π)
    (u := fun θ => (f θ : ℂ)) (v := eN m) (u' := fun θ => ((_root_.deriv f θ : ℝ) : ℂ))
    (v' := fun θ => -(m : ℂ) * Complex.I * eN m θ)
    (fun x _ => ((hd x).hasDerivAt).ofReal_comp) (fun x _ => eN_hasDerivAt m x)
    ((Complex.continuous_ofReal.comp hdc).intervalIntegrable _ _)
    (((continuous_const.mul (eN_continuous m))).intervalIntegrable _ _)
  have e : (f (2 * π) : ℂ) * eN m (2 * π) - (f 0 : ℂ) * eN m 0 = 0 := by
    have h1 := hf.per 0
    have h2 := eN_periodic m 0
    simp only [zero_add] at h1 h2
    rw [h1, h2]; ring
  rw [e, zero_sub] at h
  have h' : ∫ x in (0 : ℝ)..(2 * π), (f x : ℂ) * (-(m : ℂ) * Complex.I * eN m x) =
      (-(m : ℂ) * Complex.I) * ∫ x in (0 : ℝ)..(2 * π), (f x : ℂ) * eN m x := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ => by ring
  rw [h'] at h
  unfold fc
  have h2 : ∫ x in (0 : ℝ)..(2 * π), ((_root_.deriv f x : ℝ) : ℂ) * eN m x =
      (Complex.I * m) * ∫ x in (0 : ℝ)..(2 * π), (f x : ℂ) * eN m x := by
    linear_combination h
  rw [h2]; ring

/-- Rapid decay of the Fourier coefficients of a smooth periodic function. -/
lemma SPer.fc_decay (j : ℕ) : ∀ {f : ℝ → ℝ}, SPer f →
    ∃ C, 0 ≤ C ∧ ∀ m : ℤ, m ≠ 0 → ‖fc f m‖ ≤ C / |(m : ℝ)| ^ j := by
  induction j with
  | zero =>
    intro f hf
    obtain ⟨C, hC0, hC⟩ := norm_fc_le hf.cont
    exact ⟨C, hC0, fun m _ => by simpa using hC m⟩
  | succ j ih =>
    intro f hf
    obtain ⟨C, hC0, hC⟩ := ih hf.deriv
    refine ⟨C, hC0, fun m hm => ?_⟩
    have hm' : (0 : ℝ) < |(m : ℝ)| := by positivity
    have h1 := hC m hm
    rw [fc_deriv hf, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast] at h1
    have : ‖fc f m‖ ≤ C / |(m : ℝ)| ^ j / |(m : ℝ)| := by
      rw [le_div_iff₀ hm']
      linarith [mul_comm ‖fc f m‖ |(m : ℝ)|]
    calc ‖fc f m‖ ≤ _ := this
      _ = C / |(m : ℝ)| ^ (j + 1) := by rw [pow_succ]; field_simp

lemma cast_idx (n : ℕ) : (((n : ℤ) + 1 : ℤ) : ℝ) = freq n := by simp [freq]

lemma cast_idx_c (n : ℕ) : (((n : ℤ) + 1 : ℤ) : ℂ) = ((freq n : ℝ) : ℂ) := by
  simp [freq]

/-- The level-`s` coefficient sequence `(n+1)^s û_{n+1}` of a smooth periodic function is
square-summable, for every `s`. -/
lemma memℓp_fc {f : ℝ → ℝ} (hf : SPer f) (s : ℝ) :
    Memℓp (fun n : ℕ => ((freq n ^ s : ℝ) : ℂ) * fc f ((n : ℤ) + 1)) 2 := by
  obtain ⟨j, hj⟩ : ∃ j : ℕ, s - j < -1 / 2 :=
    ⟨⌈s + 1⌉₊, by have := Nat.le_ceil (s + 1); linarith⟩
  obtain ⟨C, hC0, hC⟩ := hf.fc_decay j
  refine memℓp_gen ?_
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    ((summable_freq_rpow hj).mul_left (C ^ 2))
  have hf0 := freq_pos n
  have hb := hC ((n : ℤ) + 1) (by omega)
  rw [cast_idx, abs_of_pos hf0] at hb
  have h1 : ‖((freq n ^ s : ℝ) : ℂ) * fc f ((n : ℤ) + 1)‖ ≤ C * freq n ^ (s - j) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc freq n ^ s * ‖fc f ((n : ℤ) + 1)‖ ≤ freq n ^ s * (C / freq n ^ j) := by gcongr
      _ = C * freq n ^ (s - j) := by rw [Real.rpow_sub hf0, Real.rpow_natCast]; ring
  calc _ ≤ (C * freq n ^ (s - j)) ^ 2 := by gcongr
    _ = C ^ 2 * freq n ^ (2 * (s - j)) := by
      rw [mul_pow, ← Real.rpow_natCast (freq n ^ (s - j)) 2, ← Real.rpow_mul hf0.le]
      push_cast; ring_nf

/-- The element of `L2` at level `s` given by a smooth periodic function. -/
def funL2 (s : ℝ) {f : ℝ → ℝ} (hf : SPer f) : L2 := ofMem _ (memℓp_fc hf s)

/-- **Embedding of smooth periodic vectors into `Hd P` at level `s`.** Component `k` is `√λᵏ`
times `n ↦ (n+1)^s û^k_{n+1}`; the smoothness proof is an argument (no fallback value). -/
def funH (s : ℝ) (u : Idx P.d → ℝ → ℝ) (hu : SmoothPer P u) : Hd P :=
  WithLp.toLp 2 fun k => ((Real.sqrt (P.lam k) : ℝ) : ℂ) • funL2 s (hu k)

variable {P}

lemma funH_apply {u : Idx P.d → ℝ → ℝ} (hu : SmoothPer P u) (s : ℝ) (k : Idx P.d) (n : ℕ) :
    WithLp.ofLp (funH P s u hu) k n =
      ((Real.sqrt (P.lam k) : ℝ) : ℂ) * (((freq n ^ s : ℝ) : ℂ) * fc (u k) ((n : ℤ) + 1)) := by
  rfl

/-- `funH` has the Fourier coefficients `û` of `u` at its own level. -/
lemma coeff_funH {u : Idx P.d → ℝ → ℝ} (hu : SmoothPer P u) (s : ℝ) (k : Idx P.d) (n : ℕ) :
    Hd.coeff P s (funH P s u hu) k n = fc (u k) ((n : ℤ) + 1) := by
  have hl : (Real.sqrt (P.lam k)) ≠ 0 := (Real.sqrt_pos.mpr (P.lam_pos k)).ne'
  have hf := freq_pos n
  have hc : (((Real.sqrt (P.lam k))⁻¹ : ℝ) : ℂ) * ((Real.sqrt (P.lam k) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ hl, Complex.ofReal_one]
  have hp : ((freq n ^ (-s) : ℝ) : ℂ) * ((freq n ^ s : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add hf]; simp
  simp only [Hd.coeff, coeff, funH_apply hu]
  linear_combination (((freq n ^ (-s) : ℝ) : ℂ) * ((freq n ^ s : ℝ) : ℂ) * fc (u k) ((n : ℤ) + 1)) * hc
    + fc (u k) ((n : ℤ) + 1) * hp

/-! ## Linearity -/

lemma fc_add {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (m : ℤ) :
    fc (fun θ => f θ + g θ) m = fc f m + fc g m := by
  unfold fc
  rw [← mul_add, ← intervalIntegral.integral_add
    ((continuous_ofReal_mul_eN hf m).intervalIntegrable _ _)
    ((continuous_ofReal_mul_eN hg m).intervalIntegrable _ _)]
  congr 1
  exact intervalIntegral.integral_congr fun θ _ => by push_cast; ring

lemma fc_sub {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (m : ℤ) :
    fc (fun θ => f θ - g θ) m = fc f m - fc g m := by
  unfold fc
  rw [← mul_sub, ← intervalIntegral.integral_sub
    ((continuous_ofReal_mul_eN hf m).intervalIntegrable _ _)
    ((continuous_ofReal_mul_eN hg m).intervalIntegrable _ _)]
  congr 1
  exact intervalIntegral.integral_congr fun θ _ => by push_cast; ring

lemma fc_const_mul (c : ℝ) (f : ℝ → ℝ) (m : ℤ) :
    fc (fun θ => c * f θ) m = (c : ℂ) * fc f m := by
  unfold fc
  have : ∫ θ in (0 : ℝ)..(2 * π), ((c * f θ : ℝ) : ℂ) * eN m θ =
      (c : ℂ) * ∫ θ in (0 : ℝ)..(2 * π), (f θ : ℂ) * eN m θ := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun θ _ => by push_cast; ring
  rw [this]; ring

lemma fc_zero (m : ℤ) : fc (fun _ => (0 : ℝ)) m = 0 := by simp [fc]

lemma funH_congr (s : ℝ) {u v : Idx P.d → ℝ → ℝ} (h : u = v) (hu : SmoothPer P u)
    (hv : SmoothPer P v) : funH P s u hu = funH P s v hv := by
  subst h; rfl

lemma funH_zero (s : ℝ) (h : SmoothPer P (fun _ _ => (0 : ℝ))) :
    funH P s (fun _ _ => (0 : ℝ)) h = 0 := by
  ext k n
  rw [funH_apply (fun _ => SPer.zero)]
  simp [fc_zero]

lemma funH_add {u v : Idx P.d → ℝ → ℝ} (hu : SmoothPer P u) (hv : SmoothPer P v) (s : ℝ) :
    funH P s (fun k θ => u k θ + v k θ) (fun k => (hu k).add (hv k)) =
      funH P s u hu + funH P s v hv := by
  have hw : SmoothPer P (fun k θ => u k θ + v k θ) := fun k => (hu k).add (hv k)
  ext k n
  rw [funH_apply hw]
  simp only [WithLp.ofLp_add, Pi.add_apply, lp.coeFn_add, funH_apply hu, funH_apply hv]
  rw [fc_add (hu k).cont (hv k).cont]
  ring

lemma funH_smul {u : Idx P.d → ℝ → ℝ} (hu : SmoothPer P u) (c s : ℝ) :
    funH P s (fun k θ => c * u k θ) (fun k => (hu k).const_mul c) = (c : ℂ) • funH P s u hu := by
  have hw : SmoothPer P (fun k θ => c * u k θ) := fun k => (hu k).const_mul c
  ext k n
  rw [funH_apply hw]
  simp only [WithLp.ofLp_smul, Pi.smul_apply, lp.coeFn_smul, funH_apply hu, smul_eq_mul]
  rw [fc_const_mul]
  ring

lemma funH_sub {u v : Idx P.d → ℝ → ℝ} (hu : SmoothPer P u) (hv : SmoothPer P v) (s : ℝ) :
    funH P s (fun k θ => u k θ - v k θ) (fun k => (hu k).sub (hv k)) =
      funH P s u hu - funH P s v hv := by
  ext k n
  rw [funH_apply (fun k => (hu k).sub (hv k))]
  simp only [WithLp.ofLp_sub, Pi.sub_apply, lp.coeFn_sub, funH_apply hu, funH_apply hv]
  rw [fc_sub (hu k).cont (hv k).cont]
  ring

/-! ## Inclusions, derivative, rotations -/

/-- **Compatibility with `inclH`:** the same function read at level `s` and `t ≤ s`. -/
lemma funH_incl {u : Idx P.d → ℝ → ℝ} (hu : SmoothPer P u) (s t : ℝ) (h : t ≤ s) :
    inclH P s t h (funH P s u hu) = funH P t u hu := by
  ext k n
  rw [funH_apply hu]
  simp only [inclH, mapH_apply, incl, mult_apply, funH_apply hu]
  have hf := freq_pos n
  have : ((freq n ^ (t - s) : ℝ) : ℂ) * ((freq n ^ s : ℝ) : ℂ) = ((freq n ^ t : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add hf]; ring_nf
  linear_combination (((Real.sqrt (P.lam k) : ℝ) : ℂ) * fc (u k) ((n : ℤ) + 1)) * this

/-- **`∂_θ` is the multiplier `i` from level `s` to level `s - 1`:**
`funH (s-1) (u') = ∂_θ (funH s u)` (the Fourier multiplier `i m`). -/
lemma funH_deriv {u : Idx P.d → ℝ → ℝ} (hu : SmoothPer P u) (s : ℝ) :
    funH P (s - 1) (fun k => _root_.deriv (u k)) (fun k => (hu k).deriv) =
      mapH P Kuramoto.deriv (funH P s u hu) := by
  have hd : SmoothPer P (fun k => _root_.deriv (u k)) := fun k => (hu k).deriv
  ext k n
  rw [funH_apply hd, mapH_apply]
  simp only [Kuramoto.deriv, funH_apply hu, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.id_apply, lp.coeFn_smul, smul_eq_mul]
  rw [fc_deriv (hu k), cast_idx_c]
  have hf := freq_pos n
  have : ((freq n ^ (s - 1) : ℝ) : ℂ) * ((freq n : ℝ) : ℂ) = ((freq n ^ s : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.rpow_sub hf, Real.rpow_one]
    congr 1; field_simp
  linear_combination (((Real.sqrt (P.lam k) : ℝ) : ℂ) * Complex.I * fc (u k) ((n : ℤ) + 1)) * this

/-- Rotation acts on `û` by `e^{-imψ}`. -/
lemma fc_rot {f : ℝ → ℝ} (hf : SPer f) (ψ : ℝ) (m : ℤ) :
    fc (fun t => f (t - ψ)) m = eN m ψ * fc f m := by
  unfold fc
  set g : ℝ → ℂ := fun t => (f t : ℂ) * eN m (t + ψ) with hg
  have e : ∀ θ, ((f (θ - ψ) : ℝ) : ℂ) * eN m θ = g (θ - ψ) := fun θ => by
    simp only [hg, sub_add_cancel]
  have pg : Function.Periodic g (2 * π) := fun t => by
    simp only [hg]
    rw [hf.per t, show t + 2 * π + ψ = (t + ψ) + 2 * π by ring, eN_periodic]
  simp_rw [e]
  rw [intervalIntegral.integral_comp_sub_right g ψ]
  have := pg.intervalIntegral_add_eq (-ψ) 0
  rw [show -ψ + 2 * π = 2 * π - ψ by ring, zero_add] at this
  rw [zero_sub, this]
  have h2 : ∀ t, g t = eN m ψ * ((f t : ℂ) * eN m t) := fun t => by
    simp only [hg, eN_add]; ring
  simp_rw [h2]
  rw [intervalIntegral.integral_const_mul]
  ring

/-- **Compatibility with rotations:** `funH (u(· - ψ)) = R_ψ (funH u)`, with the convention
`rotv ψ u k t = u k (t - ψ)` of `Linear.lean` (this matches `rotH`: the mode `m` is multiplied by
`e^{-imψ}`). -/
lemma funH_rot {u : Idx P.d → ℝ → ℝ} (hu : SmoothPer P u) (s ψ : ℝ) :
    funH P s (rotv P ψ u) (fun k => (hu k).rot ψ) = rotH P ψ (funH P s u hu) := by
  have hr : SmoothPer P (rotv P ψ u) := fun k => (hu k).rot ψ
  ext k n
  rw [funH_apply hr, rotH, mapH_apply, rot_apply, funH_apply hu]
  have : fc (rotv P ψ u k) ((n : ℤ) + 1) = Complex.exp (((-(freq n * ψ)) : ℝ) * Complex.I) *
      fc (u k) ((n : ℤ) + 1) := by
    rw [show rotv P ψ u k = fun t => u k (t - ψ) from rfl, fc_rot (hu k)]
    congr 1
    unfold eN
    rw [cast_idx_c]
    congr 1; push_cast; ring
  rw [this]; ring

/-! ## The pairing with a measure -/

section Pairing

/-- A periodic function as a function on the circle `𝕋 = ℝ/2πℤ`. -/
def circFun {f : ℝ → ℝ} (hf : SPer f) : Circ → ℝ := hf.per.lift

lemma circFun_coe {f : ℝ → ℝ} (hf : SPer f) (x : ℝ) : circFun hf (x : Circ) = f x :=
  Function.Periodic.lift_coe hf.per x

lemma continuous_circFun {f : ℝ → ℝ} (hf : SPer f) : Continuous (circFun hf) :=
  continuous_coinduced_dom.mpr hf.cont

/-- The complexification of `circFun`, as a continuous map. -/
def circC {f : ℝ → ℝ} (hf : SPer f) : C(Circ, ℂ) :=
  ⟨fun x => ((circFun hf x : ℝ) : ℂ),
    Complex.continuous_ofReal.comp (continuous_circFun hf)⟩

lemma fourier_coe_eq_eN (m : ℤ) (x : ℝ) : fourier (-m) (x : Circ) = eN m x := by
  rw [fourier_coe_apply]
  unfold eN
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
  congr 1
  push_cast
  field_simp

/-- Our `fc` is the Fourier coefficient of Mathlib on the circle. -/
lemma fourierCoeff_circC {f : ℝ → ℝ} (hf : SPer f) (m : ℤ) :
    fourierCoeff (circC hf) m = fc f m := by
  rw [fourierCoeff_eq_intervalIntegral _ m 0, zero_add]
  unfold fc
  have : ∀ x : ℝ, fourier (-m) (x : Circ) • (circC hf) (x : Circ) = (f x : ℂ) * eN m x :=
    fun x => by
      rw [fourier_coe_eq_eN, smul_eq_mul, mul_comm]
      simp [circC, circFun_coe]
  simp_rw [this]
  rw [Complex.real_smul]
  push_cast
  ring

lemma eN_neg (m : ℤ) (θ : ℝ) : eN (-m) θ = conj (eN m θ) := by
  unfold eN
  rw [← Complex.exp_conj]
  congr 1
  simp

/-- Reality: `û_{-m} = conj û_m`. -/
lemma fc_neg (f : ℝ → ℝ) (m : ℤ) : fc f (-m) = conj (fc f m) := by
  unfold fc
  rw [map_mul, Complex.conj_ofReal]
  congr 1
  rw [intervalIntegral.integral_of_le (by positivity), intervalIntegral.integral_of_le
    (by positivity), ← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun θ => ?_)
  simp [eN_neg]

/-- Mean zero kills `û_0`. -/
lemma fc_zero_mode {f : ℝ → ℝ} (h : ∫ θ in (0 : ℝ)..(2 * π), f θ = 0) : fc f 0 = 0 := by
  unfold fc
  have : ∫ θ in (0 : ℝ)..(2 * π), (f θ : ℂ) * eN 0 θ = ((∫ θ in (0 : ℝ)..(2 * π), f θ : ℝ) : ℂ) := by
    have e : (fun θ => (f θ : ℂ) * eN 0 θ) = fun θ => ((f θ : ℝ) : ℂ) := by
      funext θ; simp [eN]
    rw [e, intervalIntegral.integral_ofReal]
  rw [this, h]; simp

lemma summable_norm_fc {f : ℝ → ℝ} (hf : SPer f) : Summable fun m : ℤ => ‖fc f m‖ := by
  obtain ⟨C, hC0, hC⟩ := hf.fc_decay 2
  have hs : Summable fun m : ℤ => C * (1 / (m : ℝ) ^ 2) :=
    (Real.summable_one_div_int_pow.mpr (by norm_num)).mul_left C
  refine Summable.of_norm_bounded_eventually hs ?_
  filter_upwards [(Set.finite_singleton (0 : ℤ)).compl_mem_cofinite] with m hm
  have hm0 : m ≠ 0 := hm
  rw [norm_norm]
  have := hC m hm0
  rw [sq_abs] at this
  calc ‖fc f m‖ ≤ C / (m : ℝ) ^ 2 := this
    _ = C * (1 / (m : ℝ) ^ 2) := by ring

variable (μ : Measure Circ) [IsProbabilityMeasure μ]

lemma norm_integral_fourier_le (m : ℤ) : ‖∫ x, fourier m x ∂μ‖ ≤ 1 := by
  have := norm_integral_le_of_norm_le_const (μ := μ) (C := 1)
    (f := fun x => fourier m x) (Filter.Eventually.of_forall fun x =>
      (ContinuousMap.norm_coe_le_norm _ x).trans (fourier_norm _).le)
  simpa using this

omit [IsProbabilityMeasure μ] in
lemma integral_fourier_succ (n : ℕ) :
    ∫ x, fourier ((n : ℤ) + 1) x ∂μ = ((2 * π : ℝ) : ℂ) * conj (measCoeff μ n) := by
  have h : ∀ x : Circ, fourier ((n : ℤ) + 1) x = conj (fourier (-((n : ℤ) + 1)) x) := fun x => by
    rw [← fourier_neg, neg_neg]
  simp_rw [h]
  rw [integral_conj, measCoeff, map_mul, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul,
    mul_inv_cancel₀ (by positivity), Complex.ofReal_one, one_mul]

omit [IsProbabilityMeasure μ] in
lemma integral_fourier_neg_succ (n : ℕ) :
    ∫ x, fourier (-((n : ℤ) + 1)) x ∂μ = ((2 * π : ℝ) : ℂ) * measCoeff μ n := by
  rw [measCoeff, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (by positivity),
    Complex.ofReal_one, one_mul]

/-- **Fourier expansion of `∫ f dμ`** for a smooth mean-zero periodic `f` and a probability
measure `μ` on the circle: the modes `±m` combine into `2 Re`, each with the factor `2π`
(from `μ̂_m = (2π)⁻¹ ∫ e^{-imθ} dμ`):
`∫ f dμ = 4π Re ∑_{m ≥ 1} conj(μ̂_m) û_m`. -/
theorem integral_circFun {f : ℝ → ℝ} (hf : SPer f) (hm : ∫ θ in (0 : ℝ)..(2 * π), f θ = 0) :
    ∫ x, circFun hf x ∂μ =
      4 * π * (∑' n : ℕ, conj (measCoeff μ n) * fc f ((n : ℤ) + 1)).re := by
  have hsum : Summable (fourierCoeff (circC hf)) := by
    have : fourierCoeff (circC hf) = fun m => fc f m := funext (fourierCoeff_circC hf)
    rw [this]
    exact (summable_norm_fc hf).of_norm
  have key : ∀ x, ∑' m : ℤ, fc f m • fourier m x = circC hf x := fun x => by
    have := (has_pointwise_sum_fourier_series_of_summable hsum x).tsum_eq
    simpa [fourierCoeff_circC hf] using this
  have hint : ∀ m : ℤ, Integrable (fun x : Circ => fc f m • fourier m x) μ := fun m =>
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)
  have hnorm : Summable fun m : ℤ => ∫ x, ‖fc f m • fourier m x‖ ∂μ := by
    have : (fun m : ℤ => ∫ x, ‖fc f m • fourier m x‖ ∂μ) = fun m => ‖fc f m‖ := by
      funext m
      simp
    rw [this]; exact summable_norm_fc hf
  have h1 : ∑' m : ℤ, fc f m * ∫ x, fourier m x ∂μ = ((∫ x, circFun hf x ∂μ : ℝ) : ℂ) := by
    have := integral_tsum_of_summable_integral_norm hint hnorm
    simp_rw [key, MeasureTheory.integral_smul, smul_eq_mul] at this
    rw [this]
    exact integral_complex_ofReal (f := circFun hf)
  -- split the sum over `ℤ`
  set a : ℤ → ℂ := fun m => fc f m * ∫ x, fourier m x ∂μ with ha
  have hasum : Summable a := by
    refine Summable.of_norm_bounded (summable_norm_fc hf) fun m => ?_
    rw [ha, norm_mul]
    calc _ ≤ ‖fc f m‖ * 1 := by gcongr; exact norm_integral_fourier_le μ m
      _ = _ := mul_one _
  have hs1 : Summable fun n : ℕ => a n := hasum.comp_injective Nat.cast_injective
  have hs2 : Summable fun n : ℕ => a (-((n : ℤ) + 1)) :=
    hasum.comp_injective (i := fun n : ℕ => -((n : ℤ) + 1)) (fun x y h => by simp at h; omega)
  have hs3 : Summable fun n : ℕ => a ((n : ℤ) + 1) :=
    hasum.comp_injective (i := fun n : ℕ => (n : ℤ) + 1) (fun x y h => by simp at h; omega)
  rw [tsum_of_nat_of_neg_add_one hs1 hs2, Summable.tsum_eq_zero_add hs1] at h1
  have a0 : a ((0 : ℕ) : ℤ) = 0 := by simp [ha, fc_zero_mode hm]
  have hpos : ∀ n : ℕ, a (((n + 1 : ℕ) : ℤ)) =
      ((2 * π : ℝ) : ℂ) * (conj (measCoeff μ n) * fc f ((n : ℤ) + 1)) := fun n => by
    have := integral_fourier_succ μ n
    have e : (((n + 1 : ℕ) : ℤ)) = (n : ℤ) + 1 := by push_cast; ring
    simp only [ha]
    rw [e, this]; ring
  have hneg : ∀ n : ℕ, a (-((n : ℤ) + 1)) =
      conj (((2 * π : ℝ) : ℂ) * (conj (measCoeff μ n) * fc f ((n : ℤ) + 1))) := fun n => by
    have := integral_fourier_neg_succ μ n
    simp only [ha]
    rw [this, fc_neg]
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_conj]
    ring
  simp_rw [hpos, hneg, a0, zero_add] at h1
  rw [← Complex.conj_tsum] at h1
  simp only [tsum_mul_left] at h1
  set B := ∑' n : ℕ, conj (measCoeff μ n) * fc f ((n : ℤ) + 1) with hB
  have := congrArg Complex.re h1
  simp only [Complex.ofReal_re] at this
  rw [← this, Complex.add_re, Complex.conj_re, Complex.re_ofReal_mul]
  ring

lemma summable_measCoeff_mul_fc {f : ℝ → ℝ} (hf : SPer f) :
    Summable fun n : ℕ => conj (measCoeff μ n) * fc f ((n : ℤ) + 1) := by
  have h : Summable fun n : ℕ => ‖fc f ((n : ℤ) + 1)‖ :=
    (summable_norm_fc hf).comp_injective (i := fun n : ℕ => (n : ℤ) + 1)
      (fun x y h => by simp at h; omega)
  refine Summable.of_norm_bounded (h.mul_left (2 * π)⁻¹) fun n => ?_
  rw [norm_mul, Complex.norm_conj]
  gcongr
  exact norm_measCoeff_le μ n

end Pairing

/-- **Pairing identity.** For a vector `p` of probability measures and a smooth periodic
mean-zero `u`, at every level `s > 1/2`,
`∑ₖ λᵏ ∫ uᵏ dpᵏ = 4π ⟨p.toHd (-s), funH s u⟩_ℝ`,
where `⟨·,·⟩_ℝ` is the real inner product of `Hd P` (the real part of the complex one,
`Re ∑ conj(a) b`). The factor `4π` is `2π` from the normalisations `(2π)⁻¹` of the coefficients
of both `p` and `u` times `2` because only the positive modes are stored. -/
theorem funH_pairing (p : ProbVec P) {s : ℝ} (hs : 1 / 2 < s) {u : Idx P.d → ℝ → ℝ}
    (hu : SmoothPer P u) (hmean : ∀ k, ∫ θ in (0 : ℝ)..(2 * π), u k θ = 0) :
    ∑ k, P.lam k * ∫ x, circFun (hu k) x ∂(p.μ k) =
      4 * π * inner ℝ (p.toHd P (s := -s) (by linarith)) (funH P s u hu) := by
  rw [inner_Hd_eq_pairing P s, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_circFun (p.μ k) (hu k) (hmean k), Complex.re_tsum
    (summable_measCoeff_mul_fc (p.μ k) (hu k))]
  have : ∀ n : ℕ, (conj (Hd.coeff P (-s) (p.toHd P (s := -s) (by linarith)) k n) *
      Hd.coeff P s (funH P s u hu) k n) = conj (measCoeff (p.μ k) n) * fc (u k) ((n : ℤ) + 1) :=
    fun n => by rw [ProbVec.coeff_toHd, coeff_funH hu]
  simp_rw [this]
  ring


/-- **Parseval for two smooth periodic functions** (`a` mean zero):
`∫₀^{2π} a b = 4π Re ∑_{n} conj(â_{n+1}) b̂_{n+1}`. -/
theorem integral_mul_eq_fc {a b : ℝ → ℝ} (ha : SPer a) (hb : SPer b)
    (hm : ∫ θ in (0 : ℝ)..(2 * π), a θ = 0) :
    ∫ θ in (0 : ℝ)..(2 * π), a θ * b θ =
      4 * π * (∑' n : ℕ, conj (fc a ((n : ℤ) + 1)) * fc b ((n : ℤ) + 1)).re := by
  have hsum : Summable (fourierCoeff (circC hb)) := by
    have : fourierCoeff (circC hb) = fun m => fc b m := funext (fourierCoeff_circC hb)
    rw [this]
    exact (summable_norm_fc hb).of_norm
  have key : ∀ θ : ℝ, (b θ : ℂ) = ∑' m : ℤ, fc b m * eN (-m) θ := fun θ => by
    have := (has_pointwise_sum_fourier_series_of_summable hsum (θ : Circ)).tsum_eq
    simp_rw [fourierCoeff_circC hb] at this
    have h2 : ∀ m : ℤ, fc b m • fourier m (θ : Circ) = fc b m * eN (-m) θ := fun m => by
      rw [smul_eq_mul, ← fourier_coe_eq_eN (-m), neg_neg]
    simp_rw [h2] at this
    rw [this]; simp [circC, circFun_coe]
  have hac : Continuous a := ha.cont
  set ν : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) (2 * π)) with hν
  have hint : ∀ m : ℤ, Integrable (fun θ : ℝ => fc b m * ((a θ : ℂ) * eN (-m) θ)) ν := fun m =>
    ((continuous_const.mul (continuous_ofReal_mul_eN hac (-m))).continuousOn.integrableOn_Icc
      (a := 0) (b := 2 * π)).mono_set Set.Ioc_subset_Icc_self
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π)).exists_bound_of_continuousOn
    hac.continuousOn
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨le_rfl, by positivity⟩)
  have hnorm : Summable fun m : ℤ => ∫ θ, ‖fc b m * ((a θ : ℂ) * eN (-m) θ)‖ ∂ν := by
    refine Summable.of_nonneg_of_le (fun m => integral_nonneg fun θ => norm_nonneg _)
      (fun m => ?_) ((summable_norm_fc hb).mul_left (C * (2 * π)))
    have : ∀ θ ∈ Set.Ioc (0 : ℝ) (2 * π), ‖fc b m * ((a θ : ℂ) * eN (-m) θ)‖ ≤ ‖fc b m‖ * C := by
      intro θ hθ
      rw [norm_mul, norm_mul, norm_eN, mul_one, Complex.norm_real]
      exact mul_le_mul_of_nonneg_left (hC θ ⟨hθ.1.le, hθ.2⟩) (norm_nonneg _)
    calc ∫ θ, ‖fc b m * ((a θ : ℂ) * eN (-m) θ)‖ ∂ν ≤ ∫ θ, ‖fc b m‖ * C ∂ν := by
          refine setIntegral_mono_on (hint m).norm (integrable_const _) measurableSet_Ioc this
      _ = C * (2 * π) * ‖fc b m‖ := by
          rw [hν, setIntegral_const]
          simp only [Measure.real, Real.volume_Ioc, smul_eq_mul, sub_zero]
          rw [ENNReal.toReal_ofReal (by positivity)]
          ring
  have h1 : ∫ θ in (0 : ℝ)..(2 * π), (a θ : ℂ) * (b θ : ℂ) =
      ∑' m : ℤ, fc b m * (((2 * π : ℝ) : ℂ) * fc a (-m)) := by
    rw [intervalIntegral.integral_of_le (by positivity)]
    have e1 : ∀ θ : ℝ, (a θ : ℂ) * (b θ : ℂ) = ∑' m : ℤ, fc b m * ((a θ : ℂ) * eN (-m) θ) := fun θ => by
      rw [key θ, ← tsum_mul_left]
      exact tsum_congr fun m => by ring
    have H := integral_tsum_of_summable_integral_norm hint hnorm
    rw [hν] at H
    simp_rw [e1]
    rw [← H]
    refine tsum_congr fun m => ?_
    rw [MeasureTheory.integral_const_mul, ← intervalIntegral.integral_of_le (by positivity)]
    congr 1
    have : fc a (-m) = (((2 * π)⁻¹ : ℝ) : ℂ) * ∫ θ in (0 : ℝ)..(2 * π), (a θ : ℂ) * eN (-m) θ := rfl
    rw [this, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (by positivity)]
    simp
  obtain ⟨Ca, hCa0, hCa⟩ := norm_fc_le ha.cont
  set c : ℤ → ℂ := fun m => fc b m * (((2 * π : ℝ) : ℂ) * fc a (-m)) with hc
  have hcs : Summable c := by
    refine Summable.of_norm_bounded ((summable_norm_fc hb).mul_left (2 * π * Ca)) fun m => ?_
    rw [hc]; dsimp only
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have := hCa (-m)
    have h3 := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ ‖fc b m‖ * (2 * π))
    linarith
  have hs1 : Summable fun n : ℕ => c n := hcs.comp_injective Nat.cast_injective
  have hs2 : Summable fun n : ℕ => c (-((n : ℤ) + 1)) :=
    hcs.comp_injective (i := fun n : ℕ => -((n : ℤ) + 1)) (fun x y h => by simp at h; omega)
  have c0 : c ((0 : ℕ) : ℤ) = 0 := by simp [hc, fc_zero_mode hm]
  have hpos : ∀ n : ℕ, c (((n + 1 : ℕ) : ℤ)) =
      ((2 * π : ℝ) : ℂ) * (conj (fc a ((n : ℤ) + 1)) * fc b ((n : ℤ) + 1)) := fun n => by
    have e : (((n + 1 : ℕ) : ℤ)) = (n : ℤ) + 1 := by push_cast; ring
    simp only [hc]
    rw [e, fc_neg]; ring
  have hneg : ∀ n : ℕ, c (-((n : ℤ) + 1)) =
      conj (((2 * π : ℝ) : ℂ) * (conj (fc a ((n : ℤ) + 1)) * fc b ((n : ℤ) + 1))) := fun n => by
    simp only [hc]
    rw [fc_neg, neg_neg]
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_conj]
    ring
  have h2 := h1
  rw [tsum_of_nat_of_neg_add_one hs1 hs2, Summable.tsum_eq_zero_add hs1] at h2
  simp_rw [hpos, hneg, c0, zero_add] at h2
  rw [← Complex.conj_tsum] at h2
  simp only [tsum_mul_left] at h2
  set B := ∑' n : ℕ, conj (fc a ((n : ℤ) + 1)) * fc b ((n : ℤ) + 1) with hB
  have h3 : ((∫ θ in (0 : ℝ)..(2 * π), a θ * b θ : ℝ) : ℂ) =
      ((2 * π : ℝ) : ℂ) * B + conj (((2 * π : ℝ) : ℂ) * B) := by
    rw [← h2, ← intervalIntegral.integral_ofReal]
    simp
  have := congrArg Complex.re h3
  rw [Complex.ofReal_re] at this
  rw [this, Complex.add_re, Complex.conj_re, Complex.re_ofReal_mul]
  ring


lemma summable_conj_fc_mul_fc {a b : ℝ → ℝ} (ha : SPer a) (hb : SPer b) :
    Summable fun n : ℕ => conj (fc a ((n : ℤ) + 1)) * fc b ((n : ℤ) + 1) := by
  obtain ⟨Ca, hCa0, hCa⟩ := norm_fc_le ha.cont
  have h : Summable fun n : ℕ => ‖fc b ((n : ℤ) + 1)‖ :=
    (summable_norm_fc hb).comp_injective (i := fun n : ℕ => (n : ℤ) + 1)
      (fun x y h => by simp at h; omega)
  refine Summable.of_norm_bounded (h.mul_left Ca) fun n => ?_
  rw [norm_mul, Complex.norm_conj]
  gcongr
  exact hCa _

/-- **Parseval in `Hd`**: for smooth `a` (mean zero) and `b`,
`4π ⟨funH (-1) a, funH 1 b⟩_ℝ = ∑ₖ λᵏ ∫₀^{2π} aᵏ bᵏ`. -/
theorem inner_funH_funH {a b : Idx P.d → ℝ → ℝ} (ha : SmoothPer P a) (hb : SmoothPer P b)
    (hmean : ∀ k, ∫ θ in (0 : ℝ)..(2 * π), a k θ = 0) :
    4 * π * inner ℝ (funH P (-1) a ha) (funH P 1 b hb) =
      ∑ k, P.lam k * ∫ θ in (0 : ℝ)..(2 * π), a k θ * b k θ := by
  rw [inner_Hd_eq_pairing P 1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_mul_eq_fc (ha k) (hb k) (hmean k), Complex.re_tsum
    (summable_conj_fc_mul_fc (ha k) (hb k))]
  have : ∀ n : ℕ, (conj (Hd.coeff P (-1) (funH P (-1) a ha) k n) *
      Hd.coeff P 1 (funH P 1 b hb) k n) = conj (fc (a k) ((n : ℤ) + 1)) * fc (b k) ((n : ℤ) + 1) :=
    fun n => by rw [coeff_funH ha, coeff_funH hb]
  simp_rw [this]
  ring


lemma SPer.differentiable {f : ℝ → ℝ} (hf : SPer f) : Differentiable ℝ f :=
  (hf.cd 1).differentiable (by norm_num)

lemma SPer.hasDerivAt {f : ℝ → ℝ} (hf : SPer f) (x : ℝ) : HasDerivAt f (_root_.deriv f x) x :=
  (hf.differentiable x).hasDerivAt

/-- `∫₀^{2π} f' = 0` for a periodic `f`. -/
lemma SPer.integral_deriv {f : ℝ → ℝ} (hf : SPer f) :
    ∫ θ in (0 : ℝ)..(2 * π), _root_.deriv f θ = 0 := by
  rw [integral_deriv_eq_sub (fun x _ => hf.differentiable x)
    (hf.deriv.cont.intervalIntegrable _ _)]
  have := hf.per 0
  rw [zero_add] at this
  rw [this, sub_self]

/-- **Integration by parts over a period**: `∫ f' g = -∫ f g'`. -/
lemma SPer.integral_deriv_mul {f g : ℝ → ℝ} (hf : SPer f) (hg : SPer g) :
    ∫ θ in (0 : ℝ)..(2 * π), _root_.deriv f θ * g θ = -∫ θ in (0 : ℝ)..(2 * π), f θ * _root_.deriv g θ := by
  have := integral_mul_deriv_eq_deriv_mul (a := 0) (b := 2 * π) (u := f) (v := g)
    (u' := _root_.deriv f) (v' := _root_.deriv g) (fun x _ => hf.hasDerivAt x) (fun x _ => hg.hasDerivAt x)
    (hf.deriv.cont.intervalIntegrable _ _) (hg.deriv.cont.intervalIntegrable _ _)
  have e1 := hf.per 0
  have e2 := hg.per 0
  rw [zero_add] at e1 e2
  rw [e1, e2, sub_self] at this
  rw [zero_sub] at this
  linarith


/-- **Parseval in `Hd`, mean zero on the test side**: for smooth `a` and mean-zero smooth `b`,
`4π ⟨funH (-1) a, funH 1 b⟩_ℝ = ∑ₖ λᵏ ∫₀^{2π} aᵏ bᵏ`. -/
theorem inner_funH_funH' {a b : Idx P.d → ℝ → ℝ} (ha : SmoothPer P a) (hb : SmoothPer P b)
    (hmean : ∀ k, ∫ θ in (0 : ℝ)..(2 * π), b k θ = 0) :
    4 * π * inner ℝ (funH P (-1) a ha) (funH P 1 b hb) =
      ∑ k, P.lam k * ∫ θ in (0 : ℝ)..(2 * π), a k θ * b k θ := by
  rw [inner_Hd_eq_pairing P 1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e : ∫ θ in (0 : ℝ)..(2 * π), a k θ * b k θ = ∫ θ in (0 : ℝ)..(2 * π), b k θ * a k θ := by
    congr 1; funext θ; ring
  rw [e, integral_mul_eq_fc (hb k) (ha k) (hmean k), Complex.re_tsum
    (summable_conj_fc_mul_fc (hb k) (ha k))]
  have : ∀ n : ℕ, (conj (Hd.coeff P (-1) (funH P (-1) a ha) k n) *
      Hd.coeff P 1 (funH P 1 b hb) k n).re =
      (conj (fc (b k) ((n : ℤ) + 1)) * fc (a k) ((n : ℤ) + 1)).re :=
    fun n => by
      rw [coeff_funH ha, coeff_funH hb]
      simp [Complex.mul_re]; ring
  simp_rw [this]
  ring

/-- Level-`σ` version of `inner_funH_funH'`. -/
theorem inner_funH_funH_lvl {a b : Idx P.d → ℝ → ℝ} (σ : ℝ) (ha : SmoothPer P a) (hb : SmoothPer P b)
    (hmean : ∀ k, ∫ θ in (0 : ℝ)..(2 * π), b k θ = 0) :
    4 * π * inner ℝ (funH P (-σ) a ha) (funH P σ b hb) =
      ∑ k, P.lam k * ∫ θ in (0 : ℝ)..(2 * π), a k θ * b k θ := by
  rw [inner_Hd_eq_pairing P σ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e : ∫ θ in (0 : ℝ)..(2 * π), a k θ * b k θ = ∫ θ in (0 : ℝ)..(2 * π), b k θ * a k θ := by
    congr 1; funext θ; ring
  rw [e, integral_mul_eq_fc (hb k) (ha k) (hmean k), Complex.re_tsum
    (summable_conj_fc_mul_fc (hb k) (ha k))]
  have : ∀ n : ℕ, (conj (Hd.coeff P (-σ) (funH P (-σ) a ha) k n) *
      Hd.coeff P σ (funH P σ b hb) k n).re =
      (conj (fc (b k) ((n : ℤ) + 1)) * fc (a k) ((n : ℤ) + 1)).re :=
    fun n => by
      rw [coeff_funH ha, coeff_funH hb]
      simp [Complex.mul_re]; ring
  simp_rw [this]
  ring

end Kuramoto
