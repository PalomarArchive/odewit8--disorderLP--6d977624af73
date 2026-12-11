module

public import KuramotoLean.FunEmbed
public import KuramotoLean.Drift
public import KuramotoLean.MainTheorem

/-!
# The weighted form `⟪u,v⟫_{-1,1/q}` (T1-4, packet A)

BGP: `⟪u,v⟫_{-1,1/q} = ∫ U V / q₀` with `U' = u`, `V' = v`, `U, V` mean zero.  An element `a ∈ L2`
(level `-1`, positive modes) has primitive with Fourier coefficients `Û_m = û_m/(i m) = -i a_{m-1}`
for `m ≥ 1` and `Û_{-m} = conj Û_m` (real function).  We realise `U_a ∈ L²(𝕋)` via
`AddCircle.fourierBasis` and define `Q w a b = Re ∫ conj(U_a) w U_b` for a bounded weight `w`
(normalised Haar measure; `∫ dθ = 2π ∫ dHaar`).
-/

@[expose] public section

noncomputable section

open MeasureTheory AddCircle Complex

namespace Kuramoto
namespace SpecForm

/-- Fourier coefficients (over `ℤ`) of the primitive of the real function with positive-mode
level `-1` coefficients `a`. -/
def cseq (a : L2) : ℤ → ℂ
  | .ofNat 0 => 0
  | .ofNat (n + 1) => -Complex.I * a n
  | .negSucc n => Complex.I * (starRingEnd ℂ) (a n)

lemma cseq_zero (a : L2) : cseq a 0 = 0 := rfl

lemma cseq_pos (a : L2) (n : ℕ) : cseq a ((n : ℤ) + 1) = -Complex.I * a n := rfl

lemma cseq_neg (a : L2) (n : ℕ) :
    cseq a (-((n : ℤ) + 1)) = Complex.I * (starRingEnd ℂ) (a n) := rfl

lemma cseq_add (a b : L2) (m : ℤ) : cseq (a + b) m = cseq a m + cseq b m := by
  rcases m with (_ | n) | n <;> simp [cseq, mul_add]

lemma cseq_smul (r : ℝ) (a : L2) (m : ℤ) : cseq (r • a) m = (r : ℂ) * cseq a m := by
  rcases m with (_ | n) | n <;> simp [cseq] <;> ring

lemma memℓp_cseq (a : L2) : Memℓp (cseq a) 2 := by
  refine memℓp_gen ?_
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  have hs : Summable fun n : ℕ => ‖a n‖ ^ 2 := by
    simpa using (lp.memℓp a).summable (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
  refine Summable.of_nat_of_neg_add_one ?_ ?_
  · rw [← summable_nat_add_iff 1]
    refine hs.congr fun n => ?_
    rw [Nat.cast_succ, cseq_pos]; simp
  · refine hs.congr fun n => ?_
    rw [cseq_neg]; simp

/-- The sequence `cseq a` as an element of `ℓ²(ℤ)`. -/
def lpseq (a : L2) : lp (fun _ : ℤ => ℂ) 2 := ⟨cseq a, memℓp_cseq a⟩

lemma lpseq_apply (a : L2) (m : ℤ) : lpseq a m = cseq a m := rfl

lemma norm_lpseq_sq (a : L2) : ‖lpseq a‖ ^ 2 = 2 * ‖a‖ ^ 2 := by
  have hs : Summable fun n : ℕ => ‖a n‖ ^ 2 := by
    simpa using (lp.memℓp a).summable (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
  have h1 := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (lpseq a)
  have h2 := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) a
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h1 h2
  rw [h1, h2]
  have hf : ∀ n : ℕ, ‖lpseq a ((n : ℤ) + 1)‖ ^ 2 = ‖a n‖ ^ 2 := fun n => by
    rw [lpseq_apply, cseq_pos, norm_mul]; simp
  have hg : ∀ n : ℕ, ‖lpseq a (-((n : ℤ) + 1))‖ ^ 2 = ‖a n‖ ^ 2 := fun n => by
    rw [lpseq_apply, cseq_neg, norm_mul]; simp
  have h0 : ‖lpseq a 0‖ ^ 2 = 0 := by
    rw [lpseq_apply, cseq_zero]; simp
  have hH := hs.hasSum
  have hH2 : HasSum (fun n : ℕ => ‖lpseq a (-((n : ℤ) + 1))‖ ^ 2) (∑' n, ‖a n‖ ^ 2) := by
    convert hH using 1
    funext n; exact hg n
  have hH1' : HasSum (fun n : ℕ => ‖lpseq a ((n + 1 : ℕ) : ℤ)‖ ^ 2) (∑' n, ‖a n‖ ^ 2) := by
    convert hH using 1
    funext n; rw [Nat.cast_succ]; exact hf n
  have hH1 : HasSum (fun n : ℕ => ‖lpseq a (n : ℤ)‖ ^ 2) (∑' n, ‖a n‖ ^ 2) := by
    have := (hasSum_nat_add_iff (f := fun n : ℕ => ‖lpseq a (n : ℤ)‖ ^ 2) 1).mp hH1'
    simpa [h0] using this
  have hT := (HasSum.of_nat_of_neg_add_one (f := fun m : ℤ => ‖lpseq a m‖ ^ 2) hH1 hH2).tsum_eq
  linarith [hT]

lemma lpseq_add (a b : L2) : lpseq (a + b) = lpseq a + lpseq b := by
  ext m; simp [lpseq_apply, cseq_add]

lemma lpseq_smul (r : ℝ) (a : L2) : lpseq (r • a) = (r : ℂ) • lpseq a := by
  ext m
  rw [lpseq_apply, lp.coeFn_smul, Pi.smul_apply, lpseq_apply, cseq_smul, smul_eq_mul]

local notation "μ" => (haarAddCircle (T := 2 * Real.pi))

/-- The primitive `U_a ∈ L²(𝕋)`. -/
def U (a : L2) : Lp ℂ 2 μ := (fourierBasis (T := 2 * Real.pi)).repr.symm (lpseq a)

lemma U_add (a b : L2) : U (a + b) = U a + U b := by
  simp [U, lpseq_add]

lemma U_smul (r : ℝ) (a : L2) : U (r • a) = (r : ℂ) • U a := by
  rw [U, U, lpseq_smul, map_smul]

lemma norm_U_sq (a : L2) : ‖U a‖ ^ 2 = 2 * ‖a‖ ^ 2 := by
  rw [U, LinearIsometryEquiv.norm_map, norm_lpseq_sq]

variable {w : Circ → ℝ}

lemma integrable_form (hw : Continuous w) {C : ℝ} (hC : ∀ x, |w x| ≤ C) (f g : Lp ℂ 2 μ) :
    Integrable (fun x => (starRingEnd ℂ) (f x) * (w x : ℂ) * g x) μ := by
  have h := (MeasureTheory.L2.integrable_inner (𝕜 := ℂ) f g)
  have h2 := h.bdd_mul (c := C) (f := fun x => (w x : ℂ))
    (Complex.continuous_ofReal.comp hw).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by simpa using hC x)
  refine h2.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [RCLike.inner_apply]
  ring

/-- The weighted form `⟪a,b⟫_{-1,w} = Re ∫ conj(U_a) w U_b` (normalised Haar measure). -/
def Q (w : Circ → ℝ) (a b : L2) : ℝ :=
  (∫ x, (starRingEnd ℂ) (U a x) * (w x : ℂ) * U b x ∂μ).re

variable {C : ℝ}

lemma Q_add_right (hw : Continuous w) (hC : ∀ x, |w x| ≤ C) (a b b' : L2) :
    Q w a (b + b') = Q w a b + Q w a b' := by
  unfold Q
  rw [U_add, ← Complex.add_re, ← integral_add (integrable_form hw hC _ _) (integrable_form hw hC _ _)]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_add (U b) (U b')] with x h1
  rw [h1]; simp only [Pi.add_apply]; ring

lemma Q_smul_right (r : ℝ) (a b : L2) :
    Q w a (r • b) = r * Q w a b := by
  unfold Q
  rw [U_smul, ← Complex.re_ofReal_mul, ← integral_const_mul]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_smul (r : ℂ) (U b)] with x h1
  rw [h1]; simp only [Pi.smul_apply, smul_eq_mul]; ring

lemma Q_comm (a b : L2) : Q w a b = Q w b a := by
  unfold Q
  rw [← Complex.conj_re, ← integral_conj]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp [mul_comm, mul_left_comm]

lemma Q_add_left (hw : Continuous w) (hC : ∀ x, |w x| ≤ C) (a a' b : L2) :
    Q w (a + a') b = Q w a b + Q w a' b := by
  rw [Q_comm, Q_add_right hw hC, Q_comm (w := w) b a, Q_comm (w := w) b a']

lemma Q_smul_left (r : ℝ) (a b : L2) :
    Q w (r • a) b = r * Q w a b := by
  rw [Q_comm, Q_smul_right, Q_comm]

lemma norm_sq_eq_integral (f : Lp ℂ 2 μ) : ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  have h := MeasureTheory.L2.inner_def (𝕜 := ℂ) f f
  have h2 : (inner ℂ f f : ℂ) = ((‖f‖ : ℝ) : ℂ) ^ 2 := inner_self_eq_norm_sq_to_K f
  have h3 : (∫ x, (inner ℂ (f x) (f x) : ℂ) ∂μ) = ((∫ x, ‖f x‖ ^ 2 ∂μ : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp [inner_self_eq_norm_sq_to_K]
  rw [h3, h2] at h
  exact_mod_cast h

lemma integrable_norm_sq (f : Lp ℂ 2 μ) : Integrable (fun x => ‖f x‖ ^ 2) μ := by
  have h := integrable_form (w := fun _ : Circ => (1 : ℝ)) continuous_const (C := 1)
    (fun x => by simp) f f
  have h2 := h.re
  refine h2.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [Complex.ofReal_one, mul_one, RCLike.re_to_complex]
  rw [Complex.conj_mul']
  rw [← Complex.ofReal_pow, Complex.ofReal_re]

lemma Q_self (hw : Continuous w) (hC : ∀ x, |w x| ≤ C) (a : L2) :
    Q w a a = ∫ x, ‖U a x‖ ^ 2 * w x ∂μ := by
  unfold Q
  have hre := integral_re (integrable_form hw hC (U a) (U a))
  simp only [RCLike.re_to_complex] at hre
  rw [← hre]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only
  have : (starRingEnd ℂ) (U a x) * (w x : ℂ) * U a x = (((‖U a x‖ ^ 2 * w x : ℝ)) : ℂ) := by
    rw [mul_right_comm, Complex.conj_mul']
    push_cast; ring
  rw [this, Complex.ofReal_re]

lemma Q_self_le (hw : Continuous w) {c C : ℝ} (hc : 0 ≤ c) (hlo : ∀ x, c ≤ w x)
    (hhi : ∀ x, w x ≤ C) (a : L2) :
    c * (2 * ‖a‖ ^ 2) ≤ Q w a a ∧ Q w a a ≤ C * (2 * ‖a‖ ^ 2) := by
  have hC : ∀ x, |w x| ≤ C := fun x => by
    rw [abs_of_nonneg (hc.trans (hlo x))]; exact hhi x
  rw [Q_self hw hC, ← norm_U_sq, norm_sq_eq_integral]
  have hI := integrable_norm_sq (U a)
  have hI2 := integrable_form hw hC (U a) (U a)
  have hw1 : Integrable (fun x => ‖U a x‖ ^ 2 * w x) μ := by
    have := hI2.re
    refine this.congr (Filter.Eventually.of_forall fun x => ?_)
    have : (starRingEnd ℂ) (U a x) * (w x : ℂ) * U a x = (((‖U a x‖ ^ 2 * w x : ℝ)) : ℂ) := by
      rw [mul_right_comm, Complex.conj_mul']
      push_cast; ring
    simp only [RCLike.re_to_complex]
    rw [this, Complex.ofReal_re]
  constructor
  · rw [← integral_const_mul]
    refine integral_mono (hI.const_mul c) hw1 fun x => ?_
    simp only
    nlinarith [hlo x, sq_nonneg ‖U a x‖]
  · rw [← integral_const_mul]
    refine integral_mono hw1 (hI.const_mul C) fun x => ?_
    simp only
    nlinarith [hhi x, sq_nonneg ‖U a x‖]

/-! ### The weight `1/q₀` and the form on `Hd` -/

/-- `1/q₀` as a continuous function on the circle. -/
def wq (K r : ℝ) : Circ → ℝ :=
  Function.Periodic.lift (f := fun θ : ℝ => 1 / q0LP K r θ) (c := 2 * Real.pi) (by
    intro θ
    simp only [q0LP, Real.cos_add_two_pi])

lemma wq_coe (K r θ : ℝ) : wq K r (θ : Circ) = 1 / q0LP K r θ :=
  Function.Periodic.lift_coe _ θ

lemma inv_q0LP (K r θ : ℝ) :
    1 / q0LP K r θ = Zvm (2 * K * r) * Real.exp (-(2 * K * r * Real.cos θ)) := by
  have hZ := Zvm_pos (2 * K * r)
  unfold q0LP
  rw [one_div, inv_div, Real.exp_neg]; field_simp

lemma continuous_wq (K r : ℝ) : Continuous (wq K r) :=
  continuous_coinduced_dom.mpr (by
    have : Continuous fun θ : ℝ => 1 / q0LP K r θ := by
      simp only [inv_q0LP]
      fun_prop
    exact this)

lemma wq_bounds (K r : ℝ) (x : Circ) :
    Zvm (2 * K * r) * Real.exp (-|2 * K * r|) ≤ wq K r x ∧
      wq K r x ≤ Zvm (2 * K * r) * Real.exp |2 * K * r| := by
  obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [wq_coe]
  have hZ := Zvm_pos (2 * K * r)
  rw [inv_q0LP]
  have h1 := Real.abs_cos_le_one θ
  have h2 : |2 * K * r * Real.cos θ| ≤ |2 * K * r| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) h1
  constructor
  · gcongr
    linarith [neg_abs_le (2 * K * r * Real.cos θ), abs_nonneg (2 * K * r * Real.cos θ), le_abs_self (2 * K * r * Real.cos θ)]
  · gcongr
    linarith [neg_abs_le (2 * K * r * Real.cos θ), le_abs_self (2 * K * r * Real.cos θ)]

lemma wq_abs_le (K r : ℝ) (x : Circ) : |wq K r x| ≤ Zvm (2 * K * r) * Real.exp |2 * K * r| := by
  have hZ := Zvm_pos (2 * K * r)
  have h := wq_bounds K r x
  rw [abs_of_nonneg ((by positivity : 0 ≤ Zvm (2 * K * r) * Real.exp (-|2 * K * r|)).trans h.1)]
  exact h.2

variable (P : Params)

/-- **(A1)** The weighted form `⟪u,v⟫_{-1,1/q₀}` on `Hd P` at level `-1`, sum over classes of the
scalar forms (with `Hd`'s `√λₖ`-normalisation): `∑ₖ Re ∫ conj(Uₖ) (1/q₀) Vₖ` (Haar measure). -/
def formH (K r : ℝ) (u v : Hd P) : ℝ := ∑ k, Q (wq K r) (u k) (v k)

variable {P}

lemma formH_add_right (K r : ℝ) (u v v' : Hd P) :
    formH P K r u (v + v') = formH P K r u v + formH P K r u v' := by
  unfold formH
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ =>
    Q_add_right (continuous_wq K r) (wq_abs_le K r) _ _ _

lemma formH_smul_right (K r t : ℝ) (u v : Hd P) :
    formH P K r u (t • v) = t * formH P K r u v := by
  unfold formH
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => Q_smul_right t _ _

lemma formH_comm (K r : ℝ) (u v : Hd P) : formH P K r u v = formH P K r v u :=
  Finset.sum_congr rfl fun _ _ => Q_comm _ _

lemma formH_add_left (K r : ℝ) (u u' v : Hd P) :
    formH P K r (u + u') v = formH P K r u v + formH P K r u' v := by
  rw [formH_comm, formH_add_right, formH_comm K r v u, formH_comm K r v u']

lemma formH_smul_left (K r t : ℝ) (u v : Hd P) :
    formH P K r (t • u) v = t * formH P K r u v := by
  rw [formH_comm, formH_smul_right, formH_comm]

/-- **(A3)** norm equivalence: `c ‖u‖² ≤ ⟪u,u⟫_{-1,1/q₀} ≤ C ‖u‖²` on all of `Hd`
(mean zero is built in: `Hd` has no zero mode), with explicit `c = 2 Z₀ e^{-|2Kr|}`,
`C = 2 Z₀ e^{|2Kr|}`. -/
theorem formH_equiv (K r : ℝ) (u : Hd P) :
    (2 * (Zvm (2 * K * r) * Real.exp (-|2 * K * r|))) * ‖u‖ ^ 2 ≤ formH P K r u u ∧
      formH P K r u u ≤ (2 * (Zvm (2 * K * r) * Real.exp |2 * K * r|)) * ‖u‖ ^ 2 := by
  have hZ := Zvm_pos (2 * K * r)
  have hc : 0 ≤ Zvm (2 * K * r) * Real.exp (-|2 * K * r|) := by positivity
  have hk := fun k => Q_self_le (continuous_wq K r) hc (fun x => (wq_bounds K r x).1)
    (fun x => (wq_bounds K r x).2) (u k)
  rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum, Finset.mul_sum]
  constructor
  · refine Finset.sum_le_sum fun k _ => ?_
    have := (hk k).1; linarith
  · refine Finset.sum_le_sum fun k _ => ?_
    have := (hk k).2; linarith

theorem formH_nonneg (K r : ℝ) (u : Hd P) : 0 ≤ formH P K r u u := by
  have hZ := Zvm_pos (2 * K * r)
  have := (formH_equiv K r u).1
  have h2 : 0 ≤ (2 * (Zvm (2 * K * r) * Real.exp (-|2 * K * r|))) * ‖u‖ ^ 2 := by positivity
  linarith

/-- The form at the stable branch `(K, r₀)` of the paper: bounds with `c, C > 0`. -/
theorem formH_equiv_stBranch (hK : 1 < P.K) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ u : Hd P,
      c * ‖u‖ ^ 2 ≤ formH P P.K (stBranch P hK).r₀ u u ∧
        formH P P.K (stBranch P hK).r₀ u u ≤ C * ‖u‖ ^ 2 := by
  have hZ := Zvm_pos (2 * P.K * (stBranch P hK).r₀)
  exact ⟨_, _, by positivity, by positivity, fun u => formH_equiv _ _ u⟩

end SpecForm
end Kuramoto

