module

public import KuramotoLean.NoiseMoments2
public import KuramotoLean.NoiseEvent
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Analysis.InnerProductSpace.Orthonormal

/-!
# Hilbert-space (dimension-free) moments of the noise (block D5, continued)

Luçon–Poquet, arXiv:1505.00497, Lemma 4.3 (`lem:moments Z`), `eq:Znts`.
The step `(E|M(h_l)|^{2m})^{1/m} ≤ C E[M(h_l)]` summed over a basis is not BDG; the correct
route is a dimension-free bound for vector martingales (Pinelis 1994, Thm 3.1/3.2 with `D = 1`),
controlled by the trace `∑_l A^{F_l}` of the bracket.

Contents.
* `ItoVec`: the continuous-time Pinelis input (one field).
* `moment_vec`, `moment_vec_zero`: `E ‖M‖₂^{2m} ≤ 2·... (2m)! V^m e^{1/2}` uniformly in `L`.
* `bessel_of_bound` and the three Bessel bounds (D5): `∑_l |∂_θ e^{τL*}h_l(x)|² ≤ C(1+τ^{-5/16})²`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set intervalIntegral Real
open scoped ENNReal NNReal

namespace Kuramoto
namespace Moments

section vec

variable {P : Params} {δ : ℝ} {w : ℕ → Idx P.d} {N : ℕ} {Ω : Type*} [m : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {S : ParticleSystem P δ w N μ}

/-- **Pinelis' Hilbert-space step in continuous time** (Pinelis, *Optimum bounds for the
distributions of martingales in Banach spaces*, Ann. Probab. 1994, Thm 3.1 and the proof of
Thm 3.2 with `D = 1`: `ℝ^L` with the Euclidean norm is `(2,1)`-smooth; for continuous time see
Kallenberg–Sztencel, *Some dimension-free features of vector-valued martingales*, PTRF 1991).
For finitely many admissible test functions `F_1, …, F_L` the vector martingale
`(M^{F_1}, …, M^{F_L})` satisfies, for `λ ≥ 0` and `s ≤ t`,
`E[cosh(λ ‖M_t - M_s‖₂) exp(-λ²/2 ∑_l (A^{F_l}_t - A^{F_l}_s))] ≤ 1`.
(`cosh(λ‖M‖)exp(-λ²/2 ∑ A)` is a supermartingale; the field is its increment form, which for
`s = 0` is the supermartingale expectation bound.) The point is that the trace `∑_l A^{F_l}`
appears, so nothing depends on `L`. -/
structure ItoVec (I : Ito.ItoInterface S) : Prop where
  /-- Increment form of the cosh-supermartingale. -/
  cosh_incr : ∀ {ι : Type} (J : Finset ι) (F : ι → ℝ → Idx P.d → ℝ → ℝ), (∀ l, Ito.IsTestVec (F l)) →
    ∀ ⦃s t : ℝ≥0⦄, s ≤ t → ∀ lam : ℝ, 0 ≤ lam →
      ∫⁻ ω, ENNReal.ofReal (Real.cosh (lam * Real.sqrt (∑ l ∈ J, (Ito.Mproc S (F l) t ω -
        Ito.Mproc S (F l) s ω) ^ 2)) *
        Real.exp (-(lam ^ 2 / 2) * ∑ l ∈ J, (Ito.Aproc S (F l) t ω - Ito.Aproc S (F l) s ω))) ∂μ ≤ 1

lemma pow_le_cosh (y : ℝ) (n : ℕ) : y ^ (2 * n) / ((2 * n).factorial : ℝ) ≤ Real.cosh y :=
  le_hasSum (Real.hasSum_cosh y) n (fun j _ => by
    have : y ^ (2 * j) = (y ^ j) ^ 2 := pow_mul' y 2 j
    rw [this]; positivity)

variable {I : Ito.ItoInterface S}

/-- **Dimension-free moment bound** (task 2): if `∑_l (A^{F_l}_t - A^{F_l}_s) ≤ V` surely, then
`E ‖M_t - M_s‖₂^{2m} ≤ e^{1/2} (2m)! V^m`, with a constant independent of `L`. -/
theorem moment_vec (hI : ItoVec I) {ι : Type} {J : Finset ι} {F : ι → ℝ → Idx P.d → ℝ → ℝ}
    (hF : ∀ l, Ito.IsTestVec (F l)) {s t : ℝ≥0} (hst : s ≤ t) {V : ℝ} (hV : 0 < V)
    (hA : ∀ᵐ ω ∂μ, ∑ l ∈ J, (Ito.Aproc S (F l) t ω - Ito.Aproc S (F l) s ω) ≤ V) (n : ℕ) :
    ∫⁻ ω, ENNReal.ofReal ((Real.sqrt (∑ l ∈ J, (Ito.Mproc S (F l) t ω -
        Ito.Mproc S (F l) s ω) ^ 2)) ^ (2 * n)) ∂μ ≤
      ENNReal.ofReal (Real.exp (1 / 2) * (2 * n).factorial * V ^ n) := by
  set lam : ℝ := (Real.sqrt V)⁻¹ with hlam
  have hsq : 0 < Real.sqrt V := Real.sqrt_pos.mpr hV
  have hlam0 : 0 ≤ lam := by positivity
  have hl2 : lam ^ 2 * V = 1 := by
    rw [hlam, inv_pow, Real.sq_sqrt hV.le]; field_simp
  have hlp : lam ^ (2 * n) * V ^ n = 1 := by
    rw [pow_mul, ← mul_pow, hl2, one_pow]
  have hlp0 : 0 < lam ^ (2 * n) := by positivity
  have hfac : (0 : ℝ) < (2 * n).factorial := by exact_mod_cast Nat.factorial_pos _
  set c : ℝ := Real.exp (1 / 2) * (2 * n).factorial * V ^ n with hc
  have hc0 : 0 ≤ c := by positivity
  have key := hI.cosh_incr J F hF hst lam hlam0
  have hpt : ∀ᵐ ω ∂μ, ENNReal.ofReal ((Real.sqrt (∑ l ∈ J, (Ito.Mproc S (F l) t ω -
        Ito.Mproc S (F l) s ω) ^ 2)) ^ (2 * n)) ≤ ENNReal.ofReal c *
      ENNReal.ofReal (Real.cosh (lam * Real.sqrt (∑ l ∈ J, (Ito.Mproc S (F l) t ω -
        Ito.Mproc S (F l) s ω) ^ 2)) *
        Real.exp (-(lam ^ 2 / 2) * ∑ l ∈ J, (Ito.Aproc S (F l) t ω - Ito.Aproc S (F l) s ω))) := by
    filter_upwards [hA] with ω hAω
    set R := Real.sqrt (∑ l ∈ J, (Ito.Mproc S (F l) t ω - Ito.Mproc S (F l) s ω) ^ 2) with hR
    set B := ∑ l ∈ J, (Ito.Aproc S (F l) t ω - Ito.Aproc S (F l) s ω) with hB
    rw [← ENNReal.ofReal_mul hc0]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := pow_le_cosh (lam * R) n
    have hR0 : 0 ≤ R := Real.sqrt_nonneg _
    rw [div_le_iff₀ hfac, mul_pow] at h1
    have h2 : Real.exp (1 / 2) ≥ Real.exp (lam ^ 2 / 2 * B) := by
      apply Real.exp_le_exp.mpr
      have : lam ^ 2 * B ≤ lam ^ 2 * V := mul_le_mul_of_nonneg_left hAω (sq_nonneg _)
      linarith
    have h3 : Real.cosh (lam * R) = Real.cosh (lam * R) * Real.exp (-(lam ^ 2 / 2) * B) *
        Real.exp (lam ^ 2 / 2 * B) := by
      rw [mul_assoc, ← Real.exp_add]; simp
    have hcosh0 : 0 ≤ Real.cosh (lam * R) * Real.exp (-(lam ^ 2 / 2) * B) := by positivity
    have h4 : R ^ (2 * n) ≤ (2 * n).factorial * V ^ n * Real.cosh (lam * R) := by
      have : R ^ (2 * n) = lam ^ (2 * n) * V ^ n * R ^ (2 * n) := by rw [hlp, one_mul]
      rw [this]
      have h5 : lam ^ (2 * n) * R ^ (2 * n) ≤ Real.cosh (lam * R) * (2 * n).factorial := h1
      calc lam ^ (2 * n) * V ^ n * R ^ (2 * n) = V ^ n * (lam ^ (2 * n) * R ^ (2 * n)) := by ring
        _ ≤ V ^ n * (Real.cosh (lam * R) * (2 * n).factorial) := by gcongr
        _ = _ := by ring
    calc R ^ (2 * n) ≤ (2 * n).factorial * V ^ n * Real.cosh (lam * R) := h4
      _ = (2 * n).factorial * V ^ n * ((Real.cosh (lam * R) * Real.exp (-(lam ^ 2 / 2) * B)) *
          Real.exp (lam ^ 2 / 2 * B)) := by rw [← h3]
      _ ≤ (2 * n).factorial * V ^ n * ((Real.cosh (lam * R) * Real.exp (-(lam ^ 2 / 2) * B)) *
          Real.exp (1 / 2)) := by gcongr
      _ = c * (Real.cosh (lam * R) * Real.exp (-(lam ^ 2 / 2) * B)) := by rw [hc]; ring
  calc _ ≤ ∫⁻ ω, ENNReal.ofReal c * ENNReal.ofReal (Real.cosh (lam * Real.sqrt (∑ l ∈ J,
        (Ito.Mproc S (F l) t ω - Ito.Mproc S (F l) s ω) ^ 2)) *
        Real.exp (-(lam ^ 2 / 2) * ∑ l ∈ J, (Ito.Aproc S (F l) t ω - Ito.Aproc S (F l) s ω))) ∂μ :=
        lintegral_mono_ae hpt
    _ = ENNReal.ofReal c * ∫⁻ ω, ENNReal.ofReal (Real.cosh (lam * Real.sqrt (∑ l ∈ J,
        (Ito.Mproc S (F l) t ω - Ito.Mproc S (F l) s ω) ^ 2)) *
        Real.exp (-(lam ^ 2 / 2) * ∑ l ∈ J, (Ito.Aproc S (F l) t ω - Ito.Aproc S (F l) s ω))) ∂μ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal c * 1 := by gcongr
    _ = _ := by rw [mul_one]

/-- The same from time `0` (`M_0 = A_0 = 0`). -/
theorem moment_vec_zero (hI : ItoVec I) {ι : Type} {J : Finset ι} {F : ι → ℝ → Idx P.d → ℝ → ℝ}
    (hF : ∀ l, Ito.IsTestVec (F l)) (t : ℝ≥0) {V : ℝ} (hV : 0 < V)
    (hA : ∀ᵐ ω ∂μ, ∑ l ∈ J, Ito.Aproc S (F l) t ω ≤ V) (n : ℕ) :
    ∫⁻ ω, ENNReal.ofReal ((Real.sqrt (∑ l ∈ J, (Ito.Mproc S (F l) t ω) ^ 2)) ^ (2 * n)) ∂μ ≤
      ENNReal.ofReal (Real.exp (1 / 2) * (2 * n).factorial * V ^ n) := by
  have h0 : ∀ l ω, Ito.Mproc S (F l) 0 ω = 0 := fun l ω => Ito.martPath_zero _ _
  have h0' : ∀ l ω, Ito.Aproc S (F l) 0 ω = 0 := fun l ω => Ito.brPath_zero _ _
  have := moment_vec hI hF (bot_le : (0 : ℝ≥0) ≤ t) hV (by filter_upwards [hA] with ω hω; simpa [h0'] using hω) n
  simpa [h0] using this

end vec

/-! ## Bessel step (block D5) -/

section bessel

variable {P : Params} {δ r : ℝ} {hr : SelfCons P δ r} {V : V0Data P δ r} {I : LinearInputsFor P δ r hr V}

lemma sper_diff {f : ℝ → ℝ} (hf : SPer f) : Differentiable ℝ f :=
  (hf.cd 1).differentiable (by norm_num)

/-- Smooth periodic functions with the same `funH` at level `1` have the same derivative
(the zero mode is invisible in `funH`, and invisible to `∂_θ`). -/
lemma deriv_eq_of_funH_eq {u v : Idx P.d → ℝ → ℝ} (hu : SmoothPer P u) (hv : SmoothPer P v)
    (h : funH P 1 u hu = funH P 1 v hv) (k : Idx P.d) (θ : ℝ) :
    _root_.deriv (u k) θ = _root_.deriv (v k) θ := by
  set g : ℝ → ℝ := fun x => u k x + (-1 : ℝ) * v k x with hg
  have hgs : SPer g := (hu k).add ((hv k).const_mul (-1))
  have hfc : ∀ n : ℕ, fc g ((n : ℤ) + 1) = 0 := by
    intro n
    have e := coeff_funH hu 1 k n
    have e' := coeff_funH hv 1 k n
    rw [h] at e
    have : fc (u k) ((n : ℤ) + 1) = fc (v k) ((n : ℤ) + 1) := by rw [← e, ← e']
    rw [hg, fc_add (hu k).cont ((hv k).const_mul (-1)).cont, fc_const_mul (-1) (v k)
      ((n : ℤ) + 1), this]
    simp
  have hb := abs_deriv_le_tsum hgs θ
  simp only [hfc, norm_zero, mul_zero, tsum_zero] at hb
  have hd : _root_.deriv g θ = _root_.deriv (u k) θ - _root_.deriv (v k) θ := by
    rw [hg, deriv_fun_add (sper_diff (hu k) θ) (sper_diff ((hv k).const_mul (-1)) θ),
      deriv_const_mul _ (sper_diff (hv k) θ)]
    ring
  rw [hd] at hb
  have := abs_nonneg (_root_.deriv (u k) θ - _root_.deriv (v k) θ)
  have h0 : |_root_.deriv (u k) θ - _root_.deriv (v k) θ| = 0 := by linarith
  have := abs_eq_zero.mp h0
  linarith

/-- **Linearity of `h ↦ ∂_θ e^{τL*}h(x)`** (derived from `funH_eq`, linearity of `Tadj`, and
`deriv_eq_of_funH_eq`). -/
lemma AdjSmooth.dθ_lin (A : AdjSmooth I) {u v : Idx P.d → ℝ → ℝ} (hu : SmoothPer P u)
    (hv : SmoothPer P v) (a b : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) (k : Idx P.d) (θ : ℝ) :
    Ito.dθ (fun t θ => A.adjFun (fun k θ => a * u k θ + b * v k θ) t k θ) τ θ =
      a * Ito.dθ (fun t θ => A.adjFun u t k θ) τ θ +
        b * Ito.dθ (fun t θ => A.adjFun v t k θ) τ θ := by
  have hH : SmoothPer P (fun k θ => a * u k θ + b * v k θ) :=
    fun k => ((hu k).const_mul a).add ((hv k).const_mul b)
  have hU := A.smoothPer_adjFun hu τ
  have hV := A.smoothPer_adjFun hv τ
  have hHs := A.smoothPer_adjFun hH τ
  have hW : SmoothPer P (fun k θ => a * A.adjFun u τ k θ + b * A.adjFun v τ k θ) :=
    fun k => ((hU k).const_mul a).add ((hV k).const_mul b)
  have e1 : funH P 1 (A.adjFun (fun k θ => a * u k θ + b * v k θ) τ) hHs =
      funH P 1 (fun k θ => a * A.adjFun u τ k θ + b * A.adjFun v τ k θ) hW := by
    rw [A.funH_eq _ hH 1 le_rfl τ hτ, funH_add (fun k => (hU k).const_mul a)
      (fun k => (hV k).const_mul b), funH_smul hU, funH_smul hV,
      A.funH_eq _ hu 1 le_rfl τ hτ, A.funH_eq _ hv 1 le_rfl τ hτ,
      funH_add (fun k => (hu k).const_mul a) (fun k => (hv k).const_mul b),
      funH_smul hu, funH_smul hv, map_add, Complex.coe_smul, Complex.coe_smul, map_smul, map_smul, Complex.coe_smul, Complex.coe_smul]
    rfl
  have e2 := deriv_eq_of_funH_eq hHs hW e1 k θ
  show _root_.deriv (A.adjFun (fun k θ => a * u k θ + b * v k θ) τ k) θ = _
  rw [e2]
  show _root_.deriv (fun x => a * A.adjFun u τ k x + b * A.adjFun v τ k x) θ = _
  rw [deriv_fun_add (sper_diff ((hU k).const_mul a) θ) (sper_diff ((hV k).const_mul b) θ),
    deriv_const_mul _ (sper_diff (hU k) θ), deriv_const_mul _ (sper_diff (hV k) θ)]
  rfl

/-- **Duality step of the Bessel bound.** If `Λ` is real-linear on smooth periodic vectors with
`|Λ u| ≤ B ‖funH P 1 u‖`, and `funH P 1 (h_l)` is an orthonormal family, then
`∑_l Λ(h_l)² ≤ B²` for every finite subfamily (`Λ(h) = ⟨g, h⟩` for `g` of norm `≤ B`). -/
theorem bessel_of_bound {ι : Type*} [DecidableEq ι] (s : Finset ι) (h : ι → Idx P.d → ℝ → ℝ)
    (hh : ∀ l, SmoothPer P (h l)) (hon : Orthonormal ℝ (fun l => funH P 1 (h l) (hh l)))
    (Λ : (Idx P.d → ℝ → ℝ) → ℝ)
    (hlin : ∀ u v, SmoothPer P u → SmoothPer P v → ∀ a b : ℝ,
      Λ (fun k θ => a * u k θ + b * v k θ) = a * Λ u + b * Λ v)
    {B : ℝ} (hB : ∀ u (hu : SmoothPer P u), |Λ u| ≤ B * ‖funH P 1 u hu‖) :
    ∑ l ∈ s, Λ (h l) ^ 2 ≤ B ^ 2 := by
  set c : ι → ℝ := fun l => Λ (h l) with hc
  set H : Finset ι → Idx P.d → ℝ → ℝ := fun t k θ => ∑ l ∈ t, c l * h l k θ with hH
  have hz : Λ (fun _ _ => (0 : ℝ)) = 0 := by
    have := hlin (fun _ _ => (0 : ℝ)) (fun _ _ => (0 : ℝ)) (fun _ => SPer.zero)
      (fun _ => SPer.zero) 0 0
    simpa using this
  have key : ∀ t : Finset ι, ∃ hs : SmoothPer P (H t), Λ (H t) = ∑ l ∈ t, c l * c l ∧
      funH P 1 (H t) hs = ∑ l ∈ t, (c l : ℂ) • funH P 1 (h l) (hh l) := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      have e : H ∅ = fun _ _ => (0 : ℝ) := by funext k θ; simp [hH]
      rw [e]
      exact ⟨fun _ => SPer.zero, by simpa using hz,
        by simpa using funH_zero (P := P) 1 (fun _ => SPer.zero)⟩
    | insert a t ha ih =>
      obtain ⟨i1, i2, i3⟩ := ih
      have e : H (insert a t) = fun k θ => c a * h a k θ + 1 * H t k θ := by
        funext k θ; simp [hH, Finset.sum_insert ha]
      have hs' : SmoothPer P (fun k θ => c a * h a k θ + 1 * H t k θ) :=
        fun k => ((hh a k).const_mul _).add ((i1 k).const_mul _)
      have hs : SmoothPer P (H (insert a t)) := by
        rw [e]; exact hs'
      refine ⟨hs, ?_, ?_⟩
      · rw [e, hlin _ _ (hh a) i1, i2, Finset.sum_insert ha]; ring
      · rw [funH_congr 1 e hs hs', funH_add (fun k => (hh a k).const_mul _) (fun k => (i1 k).const_mul _),
          funH_smul (hh a), funH_smul i1, i3, Finset.sum_insert ha]
        rw [Complex.ofReal_one, one_smul]
  obtain ⟨k1, k2, k3⟩ := key s
  set S := ∑ l ∈ s, c l * c l with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun l _ => mul_self_nonneg _
  have hn : ‖funH P 1 (H s) k1‖ ^ 2 = S := by
    have := hon.inner_sum (fun l => c l) (fun l => c l) s
    have k3' : funH P 1 (H s) k1 = ∑ l ∈ s, c l • funH P 1 (h l) (hh l) := by
      rw [k3]; exact Finset.sum_congr rfl fun l _ => (Complex.coe_smul (c l) _).symm
    rw [← k3', real_inner_self_eq_norm_sq] at this
    have e : (∑ l ∈ s, (starRingEnd ℝ) (c l) * (c l)) = S := by
      simp [hS]
    rw [e] at this
    exact this
  have h1 := hB _ k1
  rw [k2] at h1
  have h3 : S ≤ B * Real.sqrt S := by
    refine (le_abs_self _).trans (h1.trans_eq ?_)
    congr 1
    rw [← Real.sqrt_sq (norm_nonneg _), hn]
  have : Real.sqrt S ≤ B ∨ Real.sqrt S = 0 := by
    by_cases hz0 : Real.sqrt S = 0
    · exact Or.inr hz0
    · left
      have hp : 0 < Real.sqrt S := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hz0)
      have : Real.sqrt S * Real.sqrt S ≤ B * Real.sqrt S := by
        rwa [Real.mul_self_sqrt hS0]
      exact le_of_mul_le_mul_right this hp
  have e : ∑ l ∈ s, Λ (h l) ^ 2 = S := by simp [hS, hc, sq]
  rw [e]
  rcases this with h5 | h5
  · calc S = Real.sqrt S ^ 2 := (Real.sq_sqrt hS0).symm
      _ ≤ B ^ 2 := by gcongr
  · have : S = 0 := (Real.sqrt_eq_zero hS0).mp h5
    rw [this]; positivity

/-- **Bessel bound, sup version** (block D5): for `h_l` with `funH P 1 h_l` orthonormal,
`∑_l |∂_θ e^{τL*}h_l(θ)|² ≤ (C (1 + τ^{-5/16}))²` for every `τ > 0`, class `k` and angle `θ`,
uniformly in the finite subfamily `s`. -/
theorem AdjSmooth.bessel_sup (A : AdjSmooth I) {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (h : ι → Idx P.d → ℝ → ℝ) (hh : ∀ l, SmoothPer P (h l))
    (hon : Orthonormal ℝ (fun l => funH P 1 (h l) (hh l))) {τ : ℝ} (hτ : 0 < τ) (k : Idx P.d) (θ : ℝ) :
    ∑ l ∈ s, Ito.dθ (fun t θ => A.adjFun (h l) t k θ) τ θ ^ 2 ≤
      (A.supC * (1 + τ ^ (-(5 / 16 : ℝ)))) ^ 2 :=
  bessel_of_bound s h hh hon (fun u => Ito.dθ (fun t θ => A.adjFun u t k θ) τ θ)
    (fun u v hu hv a b => A.dθ_lin hu hv a b hτ.le k θ)
    (fun u hu => by
      have := A.supC_spec hu hτ k θ
      linarith)

/-- **Bessel bound, increment version** (block D5): with `AdjSup.sup_incr`,
`∑_l |∂_θ(e^{(τ+ρ)L*} - e^{τL*})h_l(θ)|² ≤ (C ρ^{1/8} τ^{-7/16})²`. -/
theorem bessel_incr {ι : Type*} [DecidableEq ι] (A : AdjSup I) (s : Finset ι)
    (h : ι → Idx P.d → ℝ → ℝ) (hh : ∀ l, SmoothPer P (h l))
    (hon : Orthonormal ℝ (fun l => funH P 1 (h l) (hh l))) {τ ρ : ℝ} (hτ : 0 < τ) (hρ : 0 ≤ ρ)
    (k : Idx P.d) (θ : ℝ) :
    ∑ l ∈ s, (Ito.dθ (fun t θ => A.adjFun (h l) t k θ) (τ + ρ) θ -
        Ito.dθ (fun t θ => A.adjFun (h l) t k θ) τ θ) ^ 2 ≤
      (A.Cinc * ρ ^ (1 / 8 : ℝ) * τ ^ (-(7 / 16 : ℝ))) ^ 2 :=
  bessel_of_bound s h hh hon (fun u => Ito.dθ (fun t θ => A.adjFun u t k θ) (τ + ρ) θ -
      Ito.dθ (fun t θ => A.adjFun u t k θ) τ θ)
    (fun u v hu hv a b => by
      rw [A.toAdjSmooth.dθ_lin hu hv a b (by linarith) k θ,
        A.toAdjSmooth.dθ_lin hu hv a b hτ.le k θ]
      ring)
    (fun u hu => by
      have := A.sup_incr u hu τ ρ hτ hρ k θ
      linarith)

end bessel

/-! ## Summed bracket bounds -/

section sumbr

variable {P : Params} {δ r : ℝ} {hr : SelfCons P δ r} {V : V0Data P δ r} {w : ℕ → Idx P.d} {N : ℕ} {I : LinearInputsFor P δ r hr V}

/-- **Summed bracket increment bound** (block D5): if `∑_{l∈s} (∂_θ F^{l,k}_u)² ≤ G(u)` for all
`k, θ`, then `∑_l (A^{F_l}_b - A^{F_l}_a) ≤ (∑_k (λ^k)²/N^k) ∫_a^b G`. The path must be
continuous (so that the integrands are integrable and the sum commutes with the integral). -/
theorem brPath_sub_le_sum {ι : Type*} (s : Finset ι) (F : ι → ℝ → Idx P.d → ℝ → ℝ)
    (hF : ∀ l, Ito.IsTestVec (F l)) (x : ℝ≥0 → Fin N → ℝ) (hx : ∀ j, Continuous fun u => x u j)
    {a b : ℝ≥0} (hab : a ≤ b) {G : ℝ → ℝ} (hG0 : ∀ u ∈ Icc (a : ℝ) b, 0 ≤ G u)
    (hG : IntervalIntegrable G volume (a : ℝ) b)
    (hbd : ∀ u ∈ Ioo (0 : ℝ) b, ∀ k θ,
      ∑ l ∈ s, (Ito.dθ (fun s θ => F l s k θ) u θ) ^ 2 ≤ G u) :
    ∑ l ∈ s, (Ito.brPath P w N (F l) x b - Ito.brPath P w N (F l) x a) ≤
      (∑ k : Idx P.d, P.lam k ^ 2 / classCount P w N k) * ∫ u in (a : ℝ)..b, G u := by
  have hcont : ∀ l k j, Continuous fun u : ℝ =>
      (Ito.dθ (fun s θ => F l s k θ) u (x u.toNNReal j)) ^ 2 := fun l k j =>
    ((Ito.continuous_dθ (hF l k).1).comp
      (continuous_id.prodMk ((hx j).comp continuous_real_toNNReal))).pow 2
  unfold Ito.brPath
  have step : ∀ l ∈ s, ((∑ k : Idx P.d, (P.lam k / classCount P w N k) ^ 2 *
        ∑ j ∈ Finset.univ.filter (fun j : Fin N => w j = k),
          ∫ u in (0 : ℝ)..b, (Ito.dθ (fun s θ => F l s k θ) u (x u.toNNReal j)) ^ 2) -
      (∑ k : Idx P.d, (P.lam k / classCount P w N k) ^ 2 *
        ∑ j ∈ Finset.univ.filter (fun j : Fin N => w j = k),
          ∫ u in (0 : ℝ)..a, (Ito.dθ (fun s θ => F l s k θ) u (x u.toNNReal j)) ^ 2)) =
      ∑ k : Idx P.d, (P.lam k / classCount P w N k) ^ 2 *
        ∑ j ∈ Finset.univ.filter (fun j : Fin N => w j = k),
          ((∫ u in (0 : ℝ)..b, (Ito.dθ (fun s θ => F l s k θ) u (x u.toNNReal j)) ^ 2) -
           ∫ u in (0 : ℝ)..a, (Ito.dθ (fun s θ => F l s k θ) u (x u.toNNReal j)) ^ 2) := by
    intro l _
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← mul_sub, ← Finset.sum_sub_distrib]
  rw [Finset.sum_congr rfl step, Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ => ?_
  have hmid : ∑ l ∈ s, (P.lam k / classCount P w N k) ^ 2 *
        ∑ j ∈ Finset.univ.filter (fun j : Fin N => w j = k),
          ((∫ u in (0 : ℝ)..b, (Ito.dθ (fun s θ => F l s k θ) u (x u.toNNReal j)) ^ 2) -
           ∫ u in (0 : ℝ)..a, (Ito.dθ (fun s θ => F l s k θ) u (x u.toNNReal j)) ^ 2) =
      (P.lam k / classCount P w N k) ^ 2 *
        ∑ j ∈ Finset.univ.filter (fun j : Fin N => w j = k),
          ((∫ u in (0 : ℝ)..b, ∑ l ∈ s, (Ito.dθ (fun s θ => F l s k θ) u (x u.toNNReal j)) ^ 2) -
           ∫ u in (0 : ℝ)..a, ∑ l ∈ s, (Ito.dθ (fun s θ => F l s k θ) u (x u.toNNReal j)) ^ 2) := by
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [intervalIntegral.integral_finsetSum (fun l _ => (hcont l k j).intervalIntegrable _ _),
      intervalIntegral.integral_finsetSum (fun l _ => (hcont l k j).intervalIntegrable _ _),
      Finset.sum_sub_distrib]
  rw [hmid]
  have hj : ∀ j ∈ Finset.univ.filter (fun j : Fin N => w j = k),
      (∫ u in (0 : ℝ)..b, ∑ l ∈ s, (Ito.dθ (fun s θ => F l s k θ) u (x u.toNNReal j)) ^ 2) -
        (∫ u in (0 : ℝ)..a, ∑ l ∈ s, (Ito.dθ (fun s θ => F l s k θ) u (x u.toNNReal j)) ^ 2) ≤
        ∫ u in (a : ℝ)..b, G u := fun j _ =>
    interval_sub_le _ G a.2 (by exact_mod_cast hab)
      (fun u => Finset.sum_nonneg fun l _ => sq_nonneg _) hG0 hG
      (fun u hu => hbd u hu k _)
  have hsum := (Finset.sum_le_sum hj).trans_eq (by
    rw [Finset.sum_const, card_filter_fin_eq_classCount, nsmul_eq_mul])
  have hI : 0 ≤ ∫ u in (a : ℝ)..b, G u :=
    integral_nonneg (by exact_mod_cast hab) (fun u hu => hG0 u hu)
  by_cases h0 : classCount P w N k = 0
  · have : (Finset.univ.filter (fun j : Fin N => w j = k)) = ∅ := by
      rw [← Finset.card_eq_zero, card_filter_fin_eq_classCount, h0]
    simp [this, h0]
  · have hpos : (0 : ℝ) < classCount P w N k := by exact_mod_cast Nat.pos_of_ne_zero h0
    calc (P.lam k / classCount P w N k) ^ 2 * _
        ≤ (P.lam k / classCount P w N k) ^ 2 *
          (classCount P w N k * ∫ u in (a : ℝ)..b, G u) := by gcongr
      _ = _ := by field_simp

variable {ι : Type*} [DecidableEq ι] (A : AdjSup I) (J : Finset ι) (h : ι → Idx P.d → ℝ → ℝ)
  (hh : ∀ l, SmoothPer P (h l)) (hon : Orthonormal ℝ (fun l => funH P 1 (h l) (hh l)))
  (x : ℝ≥0 → Fin N → ℝ) (hx : ∀ j, Continuous fun u => x u j)

include hh hon hx in
/-- **Summed bracket bound `v₂`** (Bessel version of `brPath_Fadj_le`, `‖h_l‖_1 = 1`):
`∑_l (A^{F^t_l}_t - A^{F^t_l}_s) ≤ S · 2C² ((t-s) + (8/3)(t-s)^{3/8})`, independent of `J`. -/
theorem brPath_Fadj_le_sum {s t : ℝ≥0} (hst : s ≤ t) :
    ∑ l ∈ J, (Ito.brPath P w N (A.toAdjSmooth.Fadj (h l) t) x t -
        Ito.brPath P w N (A.toAdjSmooth.Fadj (h l) t) x s) ≤
      (∑ k : Idx P.d, P.lam k ^ 2 / classCount P w N k) *
        (2 * A.toAdjSmooth.supC ^ 2 * (((t : ℝ) - s) + ((t : ℝ) - s) ^ (3 / 8 : ℝ) / (3 / 8))) := by
  set G : ℝ → ℝ := fun u => 2 * A.toAdjSmooth.supC ^ 2 *
    (1 + ((t : ℝ) - u) ^ (-(5 / 8 : ℝ))) with hG
  have hGint : IntervalIntegrable G volume (s : ℝ) t := by
    refine IntervalIntegrable.const_mul (intervalIntegrable_const.add ?_) _
    exact intervalIntegrable_sub_rpow (r := 5 / 8) (by norm_num)
  have hG0 : ∀ u ∈ Icc (s : ℝ) t, 0 ≤ G u := fun u hu => by
    have := A.toAdjSmooth.supC_pos
    have h2 : 0 ≤ (t : ℝ) - u := by linarith [hu.2]
    simp only [hG]; positivity
  refine (brPath_sub_le_sum J (fun l => A.toAdjSmooth.Fadj (h l) t)
    (fun l => A.toAdjSmooth.isTestVec_Fadj (hh l) t) x hx hst hG0 hGint ?_).trans_eq ?_
  · intro u hu k θ
    have hτ : 0 < (t : ℝ) - u := by linarith [hu.2]
    have hb := A.toAdjSmooth.bessel_sup J h hh hon hτ k θ
    have hy : (((t : ℝ) - u) ^ (-(5 / 16 : ℝ))) ^ 2 = ((t : ℝ) - u) ^ (-(5 / 8 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hτ.le]; norm_num
    have hC := A.toAdjSmooth.supC_pos
    have := sq_le_two_mul (d := A.toAdjSmooth.supC * (1 + ((t : ℝ) - u) ^ (-(5 / 16 : ℝ))))
      (Real.rpow_nonneg hτ.le (-(5 / 16 : ℝ))) hC.le
      (by rw [abs_of_nonneg (by positivity)])
    rw [hy] at this
    simp only [hG]
    refine le_trans (le_of_eq ?_) (hb.trans this)
    exact Finset.sum_congr rfl fun l _ => rfl
  · congr 1
    simp only [hG]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add intervalIntegrable_const
      (intervalIntegrable_sub_rpow (r := 5 / 8) (by norm_num)),
      integral_sub_rpow (by norm_num) (by norm_num) (by exact_mod_cast hst)]
    simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one]
    norm_num

include hh hon hx in
/-- **Summed bracket bound `v₁`** (Bessel version of `brPath_Gdiff_le`):
`∑_l A^{F^t_l - F^s_l}_s ≤ S · C² (t-s)^{1/4} · 8 s^{1/8}`. -/
theorem brPath_Gdiff_le_sum {s t : ℝ≥0} (hst : s ≤ t) :
    ∑ l ∈ J, Ito.brPath P w N (Gdiff A.toAdjSmooth (h l) t s) x s ≤
      (∑ k : Idx P.d, P.lam k ^ 2 / classCount P w N k) *
        (A.Cinc ^ 2 * ((t : ℝ) - s) ^ (1 / 4 : ℝ) * ((s : ℝ) ^ (1 / 8 : ℝ) / (1 / 8))) := by
  set ρ : ℝ := (t : ℝ) - s with hρ
  have hρ0 : 0 ≤ ρ := by have : (s : ℝ) ≤ t := by exact_mod_cast hst
                         linarith
  set G : ℝ → ℝ := fun u => A.Cinc ^ 2 * ρ ^ (1 / 4 : ℝ) * ((s : ℝ) - u) ^ (-(7 / 8 : ℝ)) with hG
  have hGint : IntervalIntegrable G volume ((0 : ℝ≥0) : ℝ) s := by
    refine IntervalIntegrable.const_mul ?_ _
    exact intervalIntegrable_sub_rpow (r := 7 / 8) (by norm_num)
  have hG0 : ∀ u ∈ Icc (((0 : ℝ≥0)) : ℝ) s, 0 ≤ G u := fun u hu => by
    have := A.Cinc_pos
    have h2 : 0 ≤ (s : ℝ) - u := by linarith [hu.2]
    simp only [hG]; positivity
  have h0 : ∀ l, Ito.brPath P w N (Gdiff A.toAdjSmooth (h l) t s) x 0 = 0 := fun l =>
    Ito.brPath_zero _ _
  have key := brPath_sub_le_sum (w := w) J (fun l => Gdiff A.toAdjSmooth (h l) t s)
    (fun l => isTestVec_Gdiff A.toAdjSmooth (hh l) t s) x hx (zero_le : (0 : ℝ≥0) ≤ s) hG0 hGint ?_
  · simp only [h0, sub_zero] at key
    refine key.trans_eq ?_
    congr 1
    simp only [hG]
    rw [intervalIntegral.integral_const_mul,
      show ((0 : ℝ≥0) : ℝ) = 0 from rfl,
      integral_sub_rpow (a := 0) (b := (s : ℝ)) (r := 7 / 8) (by norm_num) (by norm_num) s.2]
    norm_num
  · intro u hu k θ
    have hτ : 0 < (s : ℝ) - u := by linarith [hu.2]
    have hd : ∀ l, Ito.dθ (fun u θ => Gdiff A.toAdjSmooth (h l) t s u k θ) u θ =
        Ito.dθ (fun t θ => A.adjFun (h l) t k θ) (((s : ℝ) - u) + ρ) θ -
          Ito.dθ (fun t θ => A.adjFun (h l) t k θ) ((s : ℝ) - u) θ := by
      intro l
      have := Ito.dθ_comb (A.toAdjSmooth.isTestVec_Fadj (hh l) t k).1
        (A.toAdjSmooth.isTestVec_Fadj (hh l) s k).1 1 (-1) u θ
      have e : Ito.dθ (fun u θ => Gdiff A.toAdjSmooth (h l) t s u k θ) u θ =
          Ito.dθ (Ito.comb 1 (-1) (fun u θ => A.toAdjSmooth.Fadj (h l) t u k θ)
            (fun u θ => A.toAdjSmooth.Fadj (h l) s u k θ)) u θ := rfl
      rw [e, this]
      have e1 : Ito.dθ (fun u θ => A.toAdjSmooth.Fadj (h l) t u k θ) u θ =
          Ito.dθ (fun t θ => A.adjFun (h l) t k θ) (((s : ℝ) - u) + ρ) θ := by
        show Ito.dθ (fun t θ => A.adjFun (h l) t k θ) ((t : ℝ) - u) θ = _
        congr 1; rw [hρ]; ring
      have e2 : Ito.dθ (fun u θ => A.toAdjSmooth.Fadj (h l) s u k θ) u θ =
          Ito.dθ (fun t θ => A.adjFun (h l) t k θ) ((s : ℝ) - u) θ := rfl
      rw [e1, e2]; ring
    simp only [hd]
    have hb := bessel_incr A J h hh hon hτ hρ0 k θ
    refine hb.trans_eq ?_
    simp only [hG]
    have e3 : (ρ ^ (1 / 8 : ℝ)) ^ 2 = ρ ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hρ0]; norm_num
    have e4 : (((s : ℝ) - u) ^ (-(7 / 16 : ℝ))) ^ 2 = ((s : ℝ) - u) ^ (-(7 / 8 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hτ.le]; norm_num
    rw [mul_pow, mul_pow, e3, e4]

end sumbr

/-! ## Assembly: the Hilbert-valued noise (block D5, `eq:Znts`) -/

section assembly

variable {P : Params} {δ r : ℝ} {hr : SelfCons P δ r} {V : V0Data P δ r} {w : ℕ → Idx P.d} {N : ℕ} {I : LinearInputsFor P δ r hr V}
  {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {S : ParticleSystem P δ w N μ}

/-- Pathwise decomposition `Z_t(h) - Z_s(h) = (M^{F^t}_t - M^{F^t}_s) + M^{F^t - F^s}_s`
(for continuous paths). -/
lemma Zproc_decomp (A : AdjSmooth I) {h : Idx P.d → ℝ → ℝ} (hh : SmoothPer P h) (s t : ℝ≥0)
    {ω : Ω} (hω : Continuous fun u => S.φ u ω) :
    Zproc A S h t ω - Zproc A S h s ω =
      (Ito.Mproc S (A.Fadj h t) t ω - Ito.Mproc S (A.Fadj h t) s ω) +
        Ito.Mproc S (Gdiff A h t s) s ω := by
  have hFt := A.isTestVec_Fadj hh t
  have hFs := A.isTestVec_Fadj hh s
  have := Ito.martPath_comb (P := P) (δ := δ) (w := w) (N := N) (F := A.Fadj h t)
    (G := A.Fadj h s) (fun k => (hFt k).1) (fun k => (hFs k).1) 1 (-1) hω s
  have this' : Ito.martPath P δ w N (Gdiff A h t s) (fun u => S.φ u ω) s =
      1 * Ito.martPath P δ w N (A.Fadj h t) (fun u => S.φ u ω) s +
        (-1) * Ito.martPath P δ w N (A.Fadj h s) (fun u => S.φ u ω) s := this
  simp only [Zproc_eq, Ito.Mproc]
  rw [this']
  ring

/-- **Moments of the finite-dimensional noise `(Z_t(h_l))_{l ∈ J}`, uniformly in `J`**
([LP, Lemma 4.3], `eq:Znts`, via the Bessel step and the Hilbert-space bound): if `funH P 1 h_l`
is orthonormal in `Hd P`, `T ≥ t`, and every class has at least `cN` rotators, then with
`V = momK/(cN) · (t-s)^{1/4}`,
`E (∑_{l∈J} |Z_t(h_l) - Z_s(h_l)|²)^n ≤ 4^n · 2 e^{1/2} (2n)! V^n`. -/
theorem moment_Zvec {ι : Type} [DecidableEq ι] (I' : Ito.ItoInterface S) (hI : ItoVec I')
    (A : AdjSup I) {T : ℝ} (hT : 0 < T) {c : ℝ} (hc : 0 < c) (hN : 0 < N)
    (hcls : ∀ k, c * N ≤ classCount P w N k) (J : Finset ι) (h : ι → Idx P.d → ℝ → ℝ)
    (hh : ∀ l, SmoothPer P (h l)) (hon : Orthonormal ℝ (fun l => funH P 1 (h l) (hh l)))
    {s t : ℝ≥0} (hst : s < t) (htT : (t : ℝ) ≤ T) (n : ℕ) :
    ∫⁻ ω, ENNReal.ofReal ((∑ l ∈ J, (Zproc A.toAdjSmooth S (h l) t ω -
        Zproc A.toAdjSmooth S (h l) s ω) ^ 2) ^ n) ∂μ ≤
      ENNReal.ofReal (4 ^ n * (2 * (Real.exp (1 / 2) * (2 * n).factorial *
        (momK A T / (c * N) * ((t : ℝ) - s) ^ (1 / 4 : ℝ)) ^ n))) := by
  set ρ : ℝ := (t : ℝ) - s with hρ
  have hst' : (s : ℝ) < t := by exact_mod_cast hst
  have hρ0 : 0 < ρ := by rw [hρ]; linarith
  have hρT : ρ ≤ T := by rw [hρ]; linarith [NNReal.coe_nonneg s]
  have hsT : (s : ℝ) ≤ T := by linarith
  have hcN : 0 < c * (N : ℝ) := by positivity
  have hK := momK_pos A hT
  set V : ℝ := momK A T / (c * N) * ρ ^ (1 / 4 : ℝ) with hV
  have hV0 : 0 < V := by rw [hV]; positivity
  have hSle := sum_lam_sq_le (w := w) hc hN hcls
  have hS0 : 0 ≤ ∑ k : Idx P.d, P.lam k ^ 2 / classCount P w N k :=
    Finset.sum_nonneg fun k _ => by positivity
  have hs18 : (s : ℝ) ^ (1 / 8 : ℝ) ≤ T ^ (1 / 8 : ℝ) := Real.rpow_le_rpow s.2 hsT (by norm_num)
  have hρ1 : ρ ≤ T ^ ((1 : ℝ) - 1 / 4) * ρ ^ (1 / 4 : ℝ) := by
    have := rpow_le_mul hρ0 hρT (show (1 / 4 : ℝ) ≤ 1 by norm_num)
    rwa [Real.rpow_one] at this
  have hρ2 : ρ ^ (3 / 8 : ℝ) ≤ T ^ ((3 / 8 : ℝ) - 1 / 4) * ρ ^ (1 / 4 : ℝ) :=
    rpow_le_mul hρ0 hρT (by norm_num)
  have hC1 := A.toAdjSmooth.supC_pos
  have hC2 := A.Cinc_pos
  -- bounds on the brackets for every continuous path
  have hb2 : ∀ x : ℝ≥0 → Fin N → ℝ, (∀ j, Continuous fun u => x u j) →
      ∑ l ∈ J, (Ito.brPath P w N (A.toAdjSmooth.Fadj (h l) t) x t -
        Ito.brPath P w N (A.toAdjSmooth.Fadj (h l) t) x s) ≤ V := by
    intro x hx
    refine (brPath_Fadj_le_sum A J h hh hon x hx hst.le).trans ?_
    have hX : 2 * A.toAdjSmooth.supC ^ 2 * (ρ + ρ ^ (3 / 8 : ℝ) / (3 / 8)) ≤
        2 * A.toAdjSmooth.supC ^ 2 * (T ^ ((1 : ℝ) - 1 / 4) + T ^ ((3 / 8 : ℝ) - 1 / 4) / (3 / 8)) *
          ρ ^ (1 / 4 : ℝ) := by
      have : ρ + ρ ^ (3 / 8 : ℝ) / (3 / 8) ≤ (T ^ ((1 : ℝ) - 1 / 4) +
          T ^ ((3 / 8 : ℝ) - 1 / 4) / (3 / 8)) * ρ ^ (1 / 4 : ℝ) := by
        rw [add_mul, div_mul_eq_mul_div]; gcongr
      calc _ ≤ 2 * A.toAdjSmooth.supC ^ 2 * ((T ^ ((1 : ℝ) - 1 / 4) +
          T ^ ((3 / 8 : ℝ) - 1 / 4) / (3 / 8)) * ρ ^ (1 / 4 : ℝ)) := by gcongr
        _ = _ := by ring
    have hX0 : 0 ≤ 2 * A.toAdjSmooth.supC ^ 2 * (ρ + ρ ^ (3 / 8 : ℝ) / (3 / 8)) := by positivity
    have hY : 2 * A.toAdjSmooth.supC ^ 2 * (T ^ ((1 : ℝ) - 1 / 4) +
        T ^ ((3 / 8 : ℝ) - 1 / 4) / (3 / 8)) * ρ ^ (1 / 4 : ℝ) ≤ momK A T * ρ ^ (1 / 4 : ℝ) := by
      unfold momK
      have : 0 ≤ A.Cinc ^ 2 * (T ^ (1 / 8 : ℝ) / (1 / 8)) := by positivity
      gcongr
      linarith
    calc _ ≤ 1 / (c * N) * (momK A T * ρ ^ (1 / 4 : ℝ)) := by
          refine mul_le_mul hSle ?_ hX0 (by positivity)
          exact hX.trans (by linarith [hY])
      _ = V := by rw [hV]; field_simp
  have hb1 : ∀ x : ℝ≥0 → Fin N → ℝ, (∀ j, Continuous fun u => x u j) →
      ∑ l ∈ J, Ito.brPath P w N (Gdiff A.toAdjSmooth (h l) t s) x s ≤ V := by
    intro x hx
    refine (brPath_Gdiff_le_sum A J h hh hon x hx hst.le).trans ?_
    have hX0 : 0 ≤ A.Cinc ^ 2 * ρ ^ (1 / 4 : ℝ) * ((s : ℝ) ^ (1 / 8 : ℝ) / (1 / 8)) := by
      positivity
    have hX : A.Cinc ^ 2 * ρ ^ (1 / 4 : ℝ) * ((s : ℝ) ^ (1 / 8 : ℝ) / (1 / 8)) ≤
        A.Cinc ^ 2 * (T ^ (1 / 8 : ℝ) / (1 / 8)) * ρ ^ (1 / 4 : ℝ) := by
      calc _ ≤ A.Cinc ^ 2 * ρ ^ (1 / 4 : ℝ) * (T ^ (1 / 8 : ℝ) / (1 / 8)) := by gcongr
        _ = _ := by ring
    have hY : A.Cinc ^ 2 * (T ^ (1 / 8 : ℝ) / (1 / 8)) * ρ ^ (1 / 4 : ℝ) ≤
        momK A T * ρ ^ (1 / 4 : ℝ) := by
      unfold momK
      have : 0 ≤ 2 * A.toAdjSmooth.supC ^ 2 * (T ^ ((1 : ℝ) - 1 / 4) +
          T ^ ((3 / 8 : ℝ) - 1 / 4) / (3 / 8)) := by positivity
      gcongr
      linarith
    calc _ ≤ 1 / (c * N) * (momK A T * ρ ^ (1 / 4 : ℝ)) := by
          refine mul_le_mul hSle ?_ hX0 (by positivity)
          exact hX.trans hY
      _ = V := by rw [hV]; field_simp
  -- the two vector moment bounds
  have hae : ∀ᵐ ω ∂μ, ∀ j, Continuous fun u => S.φ u ω j := by
    filter_upwards [S.solves] with ω hω j
    exact continuous_pi_iff.mp hω.1 j
  have hFt : ∀ l, Ito.IsTestVec (A.toAdjSmooth.Fadj (h l) t) := fun l =>
    A.toAdjSmooth.isTestVec_Fadj (hh l) t
  have hG : ∀ l, Ito.IsTestVec (Gdiff A.toAdjSmooth (h l) t s) := fun l =>
    isTestVec_Gdiff A.toAdjSmooth (hh l) t s
  have hm1 := moment_vec_zero (J := J) hI hG s hV0 (by
    filter_upwards [hae] with ω hω
    exact hb1 _ hω) n
  have hm2 := moment_vec (J := J) hI hFt hst.le hV0 (by
    filter_upwards [hae] with ω hω
    exact hb2 _ hω) n
  -- measurability
  have hmt : ∀ F : ℝ → Idx P.d → ℝ → ℝ, Ito.IsTestVec F → ∀ u, Measurable (Ito.Mproc S F u) :=
    fun F hF u => (((I'.mart hF).stronglyMeasurable u).mono (I'.ℱ.le u)).measurable
  have hXm : Measurable fun ω => ((Real.sqrt (∑ l ∈ J, (Ito.Mproc S (A.toAdjSmooth.Fadj (h l) t) t ω -
      Ito.Mproc S (A.toAdjSmooth.Fadj (h l) t) s ω) ^ 2)) ^ (2 * n)) := by
    have := fun l => (hmt _ (hFt l) t).sub (hmt _ (hFt l) s)
    refine (Real.continuous_sqrt.measurable.comp (Finset.measurable_sum _ fun l _ => (this l).pow_const 2)).pow_const _
  set X : Ω → ℝ := fun ω => ∑ l ∈ J, (Ito.Mproc S (A.toAdjSmooth.Fadj (h l) t) t ω -
      Ito.Mproc S (A.toAdjSmooth.Fadj (h l) t) s ω) ^ 2 with hX
  set Y : Ω → ℝ := fun ω => ∑ l ∈ J, (Ito.Mproc S (Gdiff A.toAdjSmooth (h l) t s) s ω) ^ 2 with hY
  have hX0 : ∀ ω, 0 ≤ X ω := fun ω => Finset.sum_nonneg fun l _ => sq_nonneg _
  have hY0 : ∀ ω, 0 ≤ Y ω := fun ω => Finset.sum_nonneg fun l _ => sq_nonneg _
  have hsq : ∀ z : ℝ, 0 ≤ z → Real.sqrt z ^ (2 * n) = z ^ n := fun z hz => by
    rw [pow_mul, Real.sq_sqrt hz]
  have hpt : ∀ᵐ ω ∂μ, ENNReal.ofReal ((∑ l ∈ J, (Zproc A.toAdjSmooth S (h l) t ω -
        Zproc A.toAdjSmooth S (h l) s ω) ^ 2) ^ n) ≤ ENNReal.ofReal (4 ^ n) *
      (ENNReal.ofReal (Real.sqrt (X ω) ^ (2 * n)) + ENNReal.ofReal (Real.sqrt (Y ω) ^ (2 * n))) := by
    filter_upwards [S.solves] with ω hω
    have hdec : ∀ l ∈ J, Zproc A.toAdjSmooth S (h l) t ω - Zproc A.toAdjSmooth S (h l) s ω =
        (Ito.Mproc S (A.toAdjSmooth.Fadj (h l) t) t ω - Ito.Mproc S (A.toAdjSmooth.Fadj (h l) t) s ω) +
          Ito.Mproc S (Gdiff A.toAdjSmooth (h l) t s) s ω := fun l _ =>
      Zproc_decomp A.toAdjSmooth (hh l) s t hω.1
    rw [Finset.sum_congr rfl fun l hl => by rw [hdec l hl]]
    rw [hsq _ (hX0 ω), hsq _ (hY0 ω), ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : ∑ l ∈ J, ((Ito.Mproc S (A.toAdjSmooth.Fadj (h l) t) t ω -
          Ito.Mproc S (A.toAdjSmooth.Fadj (h l) t) s ω) +
        Ito.Mproc S (Gdiff A.toAdjSmooth (h l) t s) s ω) ^ 2 ≤ 2 * (X ω + Y ω) := by
      rw [hX, hY]
      simp only [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun l _ => ?_
      nlinarith [sq_nonneg ((Ito.Mproc S (A.toAdjSmooth.Fadj (h l) t) t ω -
          Ito.Mproc S (A.toAdjSmooth.Fadj (h l) t) s ω) - Ito.Mproc S (Gdiff A.toAdjSmooth (h l) t s) s ω)]
    have h0 : 0 ≤ ∑ l ∈ J, ((Ito.Mproc S (A.toAdjSmooth.Fadj (h l) t) t ω -
          Ito.Mproc S (A.toAdjSmooth.Fadj (h l) t) s ω) +
        Ito.Mproc S (Gdiff A.toAdjSmooth (h l) t s) s ω) ^ 2 := Finset.sum_nonneg fun l _ => sq_nonneg _
    have h2 := pow_le_pow_left₀ h0 h1 n
    have h3 := abs_add_pow_le (X ω) (Y ω) n
    rw [abs_of_nonneg (hX0 ω), abs_of_nonneg (hY0 ω), abs_of_nonneg (add_nonneg (hX0 ω) (hY0 ω))] at h3
    calc _ ≤ (2 * (X ω + Y ω)) ^ n := h2
      _ = 2 ^ n * (X ω + Y ω) ^ n := mul_pow _ _ _
      _ ≤ 2 ^ n * (2 ^ n * (X ω ^ n + Y ω ^ n)) := by gcongr
      _ = 4 ^ n * (X ω ^ n + Y ω ^ n) := by rw [← mul_assoc, ← mul_pow]; norm_num
  have hYm : Measurable fun ω => ((Real.sqrt (Y ω)) ^ (2 * n)) := by
    have := fun l => hmt _ (hG l) s
    exact (Real.continuous_sqrt.measurable.comp (Finset.measurable_sum _ fun l _ =>
      (this l).pow_const 2)).pow_const _
  calc _ ≤ ∫⁻ ω, ENNReal.ofReal (4 ^ n) * (ENNReal.ofReal (Real.sqrt (X ω) ^ (2 * n)) +
        ENNReal.ofReal (Real.sqrt (Y ω) ^ (2 * n))) ∂μ := lintegral_mono_ae hpt
    _ = ENNReal.ofReal (4 ^ n) * (∫⁻ ω, ENNReal.ofReal (Real.sqrt (X ω) ^ (2 * n)) ∂μ +
        ∫⁻ ω, ENNReal.ofReal (Real.sqrt (Y ω) ^ (2 * n)) ∂μ) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_add_left' hXm.ennreal_ofReal.aemeasurable]
    _ ≤ ENNReal.ofReal (4 ^ n) * (ENNReal.ofReal (Real.exp (1 / 2) * (2 * n).factorial * V ^ n) +
        ENNReal.ofReal (Real.exp (1 / 2) * (2 * n).factorial * V ^ n)) := by gcongr
    _ = _ := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring

end assembly

section final

variable {P : Params} {δ r : ℝ} {hr : SelfCons P δ r} {V : V0Data P δ r} {w : ℕ → Idx P.d} {N : ℕ} {I : LinearInputsFor P δ r hr V}
  {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {S : ParticleSystem P δ w N μ} {ι : Type} [DecidableEq ι]

/-- The finite-dimensional truncation `(Z_t(h_l))_{l∈J}` of the noise, a vector in `ℝ^J` with the
Euclidean norm (time `t : ℝ` is read through `toNNReal`). Its norm is the `H^{-1}` norm of `Z_t`
restricted to the span of `h_l`, `l ∈ J`, when `funH P 1 (h_l)` is orthonormal. -/
def Zvec (A : AdjSmooth I) (S : ParticleSystem P δ w N μ) (J : Finset ι)
    (h : ι → Idx P.d → ℝ → ℝ) (t : ℝ) (ω : Ω) : EuclideanSpace ℝ J :=
  WithLp.toLp 2 fun l : J => Zproc A S (h l) t.toNNReal ω

lemma norm_Zvec_sub_pow (A : AdjSmooth I) (J : Finset ι) (h : ι → Idx P.d → ℝ → ℝ) (s t : ℝ)
    (ω : Ω) (n : ℕ) :
    ‖Zvec A S J h t ω - Zvec A S J h s ω‖ ^ (2 * n) =
      (∑ l ∈ J, (Zproc A S (h l) t.toNNReal ω - Zproc A S (h l) s.toNNReal ω) ^ 2) ^ n := by
  rw [pow_mul, EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  congr 1
  rw [← Finset.sum_coe_sort J]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp [Zvec, Real.norm_eq_abs, sq_abs]

lemma Zvec_zero (A : AdjSmooth I) (J : Finset ι) (h : ι → Idx P.d → ℝ → ℝ) (ω : Ω) :
    Zvec A S J h 0 ω = 0 := by
  ext l
  simp [Zvec, Zproc_eq, Ito.Mproc, Ito.martPath_zero]

lemma measurable_Zvec (I' : Ito.ItoInterface S) (A : AdjSmooth I) (J : Finset ι)
    (h : ι → Idx P.d → ℝ → ℝ) (hh : ∀ l, SmoothPer P (h l)) (t : ℝ) :
    Measurable (Zvec A S J h t) := by
  have hmt : ∀ l, Measurable (Ito.Mproc S (A.Fadj (h l) t.toNNReal) t.toNNReal) := fun l =>
    (((I'.mart (A.isTestVec_Fadj (hh l) _)).stronglyMeasurable _).mono (I'.ℱ.le _)).measurable
  exact (PiLp.continuous_toLp 2 (fun _ : J => ℝ)).measurable.comp
    (Measurable.of_eval fun l => hmt l)

/-- **The `hmom` hypothesis of `NoiseEvent.prob_noise_le` for the actual noise**
([LP, Lemma 4.3], `eq:Znts`, `ε = 1/8`): for every finite `J`, with a constant independent of `J`
and `N`,
`E ‖Z_t - Z_s‖^{2n} ≤ (C/N^n) ((t-s)^{n/4} + (t-s)^n)`, `C = 4^n · 2 e^{1/2} (2n)! (momK/c)^n`. -/
theorem hmom_Zvec (I' : Ito.ItoInterface S) (hI : ItoVec I') (A : AdjSup I) {T : ℝ} (hT : 0 < T)
    {c : ℝ} (hc : 0 < c) (hN : 0 < N) (hcls : ∀ k, c * N ≤ classCount P w N k) (J : Finset ι)
    (h : ι → Idx P.d → ℝ → ℝ) (hh : ∀ l, SmoothPer P (h l))
    (hon : Orthonormal ℝ (fun l => funH P 1 (h l) (hh l))) (n : ℕ) :
    ∀ s t : ℝ, 0 ≤ s → s < t → t ≤ T →
      ∫⁻ ω, ENNReal.ofReal (‖Zvec A.toAdjSmooth S J h t ω - Zvec A.toAdjSmooth S J h s ω‖ ^ (2 * n)) ∂μ ≤
        ENNReal.ofReal ((4 ^ n * (2 * (Real.exp (1 / 2) * (2 * n).factorial *
          (momK A T / c) ^ n))) / (N : ℝ) ^ n * ((t - s) ^ ((n : ℝ) / 4) + (t - s) ^ n)) := by
  intro s t hs hst htT
  have h1 : s.toNNReal < t.toNNReal := Real.toNNReal_lt_toNNReal_iff_of_nonneg hs |>.mpr hst
  have h2 : ((t.toNNReal : ℝ≥0) : ℝ) ≤ T := by
    rw [Real.coe_toNNReal _ (hs.trans hst.le)]; exact htT
  have key := moment_Zvec I' hI A hT hc hN hcls J h hh hon h1 h2 n
  simp only [norm_Zvec_sub_pow]
  refine key.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [Real.coe_toNNReal _ (hs.trans hst.le), Real.coe_toNNReal _ hs]
  have hd : 0 < t - s := by linarith
  have hK := momK_pos A hT
  have e : (momK A T / (c * N) * (t - s) ^ (1 / 4 : ℝ)) ^ n =
      (momK A T / c) ^ n / (N : ℝ) ^ n * (t - s) ^ ((n : ℝ) / 4) := by
    rw [mul_pow, ← Real.rpow_natCast ((t - s) ^ (1 / 4 : ℝ)), ← Real.rpow_mul hd.le,
      show (1 / 4 * (n : ℝ)) = (n : ℝ) / 4 by ring]
    simp only [div_pow, mul_pow]
    field_simp
  rw [e]
  have hX : 0 ≤ (4 ^ n * (2 * (Real.exp (1 / 2) * (2 * n).factorial * (momK A T / c) ^ n))) /
      (N : ℝ) ^ n := by positivity
  calc _ = (4 ^ n * (2 * (Real.exp (1 / 2) * (2 * n).factorial * (momK A T / c) ^ n))) /
      (N : ℝ) ^ n * (t - s) ^ ((n : ℝ) / 4) := by ring
    _ ≤ _ := by
      gcongr
      have : 0 ≤ (t - s) ^ n := by positivity
      linarith

end final

section prop41

/-- `NoiseEvent.prob_noise_le` with pathwise continuity only almost surely. -/
theorem prob_noise_le_ae {Ω : Type*} [MeasurableSpace Ω] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] (μ : Measure Ω) [SFinite μ] {T : ℝ} (hT : 1 ≤ T) {m : ℕ} {ζ : ℝ}
    (hζ : 0 < ζ) (hm : 4 * (1 + ζ) < m) {C : ℝ} (hC : 0 ≤ C) {N : ℝ} (hN : 0 < N)
    (Z : ℝ → Ω → E) (hZm : ∀ t, Measurable (Z t))
    (hZc : ∀ᵐ ω ∂μ, ContinuousOn (fun t => Z t ω) (Icc 0 T)) (hZ0 : ∀ ω, Z 0 ω = 0)
    (hmom : ∀ s t : ℝ, 0 ≤ s → s < t → t ≤ T →
      ∫⁻ ω, ENNReal.ofReal (‖Z t ω - Z s ω‖ ^ (2 * m)) ∂μ ≤
        ENNReal.ofReal (C / N ^ m * ((t - s) ^ ((m : ℝ) / 4) + (t - s) ^ m))) :
    μ {ω | ∃ t ∈ Icc (0 : ℝ) T, Real.sqrt (T / N) * N ^ ζ ≤ ‖Z t ω‖} ≤
      ENNReal.ofReal (KuramotoLean.NoiseEvent.noiseConst m ζ C * N ^ (-(2 * (m : ℝ) * ζ))) := by
  classical
  obtain ⟨b, hb, hbm, hb0⟩ := exists_measurable_superset_of_null
    (show μ {ω | ¬ ContinuousOn (fun t => Z t ω) (Icc 0 T)} = 0 from ae_iff.mp hZc)
  set Z' : ℝ → Ω → E := fun t => bᶜ.indicator (Z t) with hZ'
  have hae : ∀ᵐ ω ∂μ, ω ∉ b := measure_eq_zero_iff_ae_notMem.mp hb0
  have hae' : ∀ t, ∀ᵐ ω ∂μ, Z' t ω = Z t ω := fun t => by
    filter_upwards [hae] with ω hω
    simp [hZ', hω]
  have main := KuramotoLean.NoiseEvent.prob_noise_le μ hT hζ hm hC hN Z'
    (fun t => (hZm t).indicator hbm.compl)
    (fun ω => by
      by_cases hω : ω ∈ b
      · have : (fun t => Z' t ω) = fun _ => 0 := by funext t; simp [hZ', hω]
        rw [this]; exact continuousOn_const
      · have : (fun t => Z' t ω) = fun t => Z t ω := by funext t; simp [hZ', hω]
        rw [this]
        by_contra hcon
        exact hω (hb (show ω ∈ {ω | ¬ ContinuousOn (fun t => Z t ω) (Icc 0 T)} from hcon)))
    (fun ω => by simp [hZ', hZ0])
    (fun s t hs hst htT => by
      refine le_trans (le_of_eq (lintegral_congr_ae ?_)) (hmom s t hs hst htT)
      filter_upwards [hae' t, hae' s] with ω h1 h2
      rw [h1, h2])
  have hsub : {ω | ∃ t ∈ Icc (0 : ℝ) T, Real.sqrt (T / N) * N ^ ζ ≤ ‖Z t ω‖} ⊆
      {ω | ∃ t ∈ Icc (0 : ℝ) T, Real.sqrt (T / N) * N ^ ζ ≤ ‖Z' t ω‖} ∪ b := by
    intro ω ⟨t, ht, hle⟩
    by_cases hω : ω ∈ b
    · exact Or.inr hω
    · exact Or.inl ⟨t, ht, by simpa [hZ', hω] using hle⟩
  calc _ ≤ _ := measure_mono hsub
    _ ≤ _ := measure_union_le _ b
    _ ≤ _ := by rw [hb0, add_zero]; exact main

end prop41

section prop41b

variable {P : Params} {δ r : ℝ} {hr : SelfCons P δ r} {V : V0Data P δ r} {w : ℕ → Idx P.d} {N : ℕ} {I : LinearInputsFor P δ r hr V}
  {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {S : ParticleSystem P δ w N μ} {ι : Type} [DecidableEq ι]

/-- **[LP, Prop. 4.1] for the actual noise, finite-dimensional truncations, uniformly in `J`.**
For `T ≥ 1`, `m > 4(1+ζ)`, classes of size `≥ cN`, and `funH P 1 (h_l)` orthonormal in `Hd P`,
`P(∃ t ≤ T, ‖(Z_t(h_l))_{l∈J}‖ ≥ √(T/N) N^ζ) ≤ C' N^{-2mζ}` with `C'` independent of `N`, `J`.
Pathwise continuity of the coordinates `t ↦ Z_t(h_l)` on `[0,T]` is a hypothesis (it is not
derived in the project). -/
theorem prop41_Zvec (I' : Ito.ItoInterface S) (hI : ItoVec I') (A : AdjSup I) {T : ℝ} (hT : 1 ≤ T)
    {c : ℝ} (hc : 0 < c) (hN : 0 < N) (hcls : ∀ k, c * N ≤ classCount P w N k) (J : Finset ι)
    (h : ι → Idx P.d → ℝ → ℝ) (hh : ∀ l, SmoothPer P (h l))
    (hon : Orthonormal ℝ (fun l => funH P 1 (h l) (hh l))) {n : ℕ} {ζ : ℝ} (hζ : 0 < ζ)
    (hn : 4 * (1 + ζ) < n)
    (hcoord : ∀ l ∈ J, ∀ᵐ ω ∂μ, ContinuousOn
      (fun t : ℝ => Zproc A.toAdjSmooth S (h l) t.toNNReal ω) (Icc 0 T)) :
    μ {ω | ∃ t ∈ Icc (0 : ℝ) T, Real.sqrt (T / N) * (N : ℝ) ^ ζ ≤
        ‖Zvec A.toAdjSmooth S J h t ω‖} ≤
      ENNReal.ofReal (KuramotoLean.NoiseEvent.noiseConst n ζ
        (4 ^ n * (2 * (Real.exp (1 / 2) * (2 * n).factorial * (momK A T / c) ^ n))) *
        (N : ℝ) ^ (-(2 * (n : ℝ) * ζ))) := by
  have hT0 : 0 < T := by linarith
  have hK := momK_pos A hT0
  have hae : ∀ᵐ ω ∂μ, ContinuousOn (fun t => Zvec A.toAdjSmooth S J h t ω) (Icc 0 T) := by
    filter_upwards [(Filter.eventually_all_finset J).2 hcoord] with ω hω
    refine (PiLp.continuous_toLp 2 (fun _ : J => ℝ)).comp_continuousOn ?_
    exact continuousOn_pi.2 fun l => hω l l.2
  exact prob_noise_le_ae μ hT hζ hn (by positivity) (by exact_mod_cast hN)
    (Zvec A.toAdjSmooth S J h) (measurable_Zvec I' _ J h hh) hae
    (fun ω => Zvec_zero _ J h ω) (hmom_Zvec I' hI A hT0 hc hN hcls J h hh hon n)

end prop41b

section prop41c

variable {P : Params} {δ r : ℝ} {hr : SelfCons P δ r} {V : V0Data P δ r} {w : ℕ → Idx P.d} {N : ℕ} {I : LinearInputsFor P δ r hr V}
  {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {S : ParticleSystem P δ w N μ}

lemma norm_Zvec_sq (A : AdjSmooth I) (J : Finset ℕ) (h : ℕ → Idx P.d → ℝ → ℝ) (t : ℝ) (ω : Ω) :
    ‖Zvec A S J h t ω‖ ^ 2 = ∑ l ∈ J, Zproc A S (h l) t.toNNReal ω ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    ← Finset.sum_coe_sort J]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp [Zvec, Real.norm_eq_abs, sq_abs]

/-- **[LP, Prop. 4.1] for the actual noise in `H^{-1}`** (the event `(A^N)ᶜ`, one block).
Let `(h_l)_{l ∈ ℕ}` be smooth with `funH P 1 (h_l)` an orthonormal family of `Hd P` (a basis of
`H^1`), so that `‖Z_t‖²_{-1} = ∑_l Z_t(h_l)² = ⨆_k ∑_{l<k} Z_t(h_l)²` (the supremum, in `ℝ≥0∞`,
is the monotone limit; no summability is assumed). Then
`P(∃ t ≤ T, ‖Z_t‖_{-1} > √(T/N) N^ζ) ≤ C' N^{-2mζ}`, with `C'` independent of `N` and of the
number of basis elements (uniform in `L`, by the Hilbert-space step and the Bessel bound). -/
theorem prop41_Z (I' : Ito.ItoInterface S) (hI : ItoVec I') (A : AdjSup I) {T : ℝ} (hT : 1 ≤ T)
    {c : ℝ} (hc : 0 < c) (hN : 0 < N) (hcls : ∀ k, c * N ≤ classCount P w N k)
    (h : ℕ → Idx P.d → ℝ → ℝ) (hh : ∀ l, SmoothPer P (h l))
    (hon : Orthonormal ℝ (fun l => funH P 1 (h l) (hh l))) {n : ℕ} {ζ : ℝ} (hζ : 0 < ζ)
    (hn : 4 * (1 + ζ) < n)
    (hcoord : ∀ l, ∀ᵐ ω ∂μ, ContinuousOn
      (fun t : ℝ => Zproc A.toAdjSmooth S (h l) t.toNNReal ω) (Icc 0 T)) :
    μ {ω | ∃ t ∈ Icc (0 : ℝ) T, ENNReal.ofReal ((Real.sqrt (T / N) * (N : ℝ) ^ ζ) ^ 2) <
        ⨆ k : ℕ, ENNReal.ofReal (∑ l ∈ Finset.range k,
          Zproc A.toAdjSmooth S (h l) t.toNNReal ω ^ 2)} ≤
      ENNReal.ofReal (KuramotoLean.NoiseEvent.noiseConst n ζ
        (4 ^ n * (2 * (Real.exp (1 / 2) * (2 * n).factorial * (momK A T / c) ^ n))) *
        (N : ℝ) ^ (-(2 * (n : ℝ) * ζ))) := by
  set E : ℕ → Set Ω := fun k => {ω | ∃ t ∈ Icc (0 : ℝ) T, Real.sqrt (T / N) * (N : ℝ) ^ ζ ≤
        ‖Zvec A.toAdjSmooth S (Finset.range k) h t ω‖} with hE
  have hmono : Monotone E := by
    intro j k hjk ω ⟨t, ht, hle⟩
    refine ⟨t, ht, hle.trans ?_⟩
    have h1 := norm_Zvec_sq (S := S) A.toAdjSmooth (Finset.range j) h t ω
    have h2 := norm_Zvec_sq (S := S) A.toAdjSmooth (Finset.range k) h t ω
    have : ∑ l ∈ Finset.range j, Zproc A.toAdjSmooth S (h l) t.toNNReal ω ^ 2 ≤
        ∑ l ∈ Finset.range k, Zproc A.toAdjSmooth S (h l) t.toNNReal ω ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hjk) (fun _ _ _ => sq_nonneg _)
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by rw [h1, h2]; exact this)
  have hsub : {ω | ∃ t ∈ Icc (0 : ℝ) T, ENNReal.ofReal ((Real.sqrt (T / N) * (N : ℝ) ^ ζ) ^ 2) <
        ⨆ k : ℕ, ENNReal.ofReal (∑ l ∈ Finset.range k,
          Zproc A.toAdjSmooth S (h l) t.toNNReal ω ^ 2)} ⊆ ⋃ k, E k := by
    intro ω ⟨t, ht, hlt⟩
    obtain ⟨k, hk⟩ := lt_iSup_iff.mp hlt
    refine Set.mem_iUnion.2 ⟨k, t, ht, ?_⟩
    have hk' := (ENNReal.ofReal_lt_ofReal_iff'.mp hk).1
    have h1 := norm_Zvec_sq (S := S) A.toAdjSmooth (Finset.range k) h t ω
    have hc0 : 0 ≤ Real.sqrt (T / N) * (N : ℝ) ^ ζ := by positivity
    exact (sq_le_sq₀ hc0 (norm_nonneg _)).1 (by rw [h1]; exact hk'.le)
  calc _ ≤ μ (⋃ k, E k) := measure_mono hsub
    _ = ⨆ k, μ (E k) := hmono.measure_iUnion
    _ ≤ _ := iSup_le fun k => prop41_Zvec I' hI A hT hc hN hcls (Finset.range k) h hh hon hζ hn
        (fun l _ => hcoord l)

end prop41c

end Moments
end Kuramoto
