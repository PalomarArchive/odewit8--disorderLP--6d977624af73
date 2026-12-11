module

public import KuramotoLean.LinearLink
public import KuramotoLean.WeakForm
public import KuramotoLean.ItoInterface
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Moments of the noise `Z_t(h)` (block D5)

Luçon–Poquet, arXiv:1505.00497, Lemma 4.3 (`lem:moments Z`), eq. `eq:SPDE_weak_F`, `eq:SPDE_Ztth`,
`eq:Znts`, App. B (`eq:B.10`–`eq:B.12`).

Contents.
* `AdjSmooth`: the regularity input (block C4) on the adjoint semigroup `e^{tL*}h`.
* `weak_form_of_eigen_loc`: `Weak.weak_form_of_eigen` with the eigen-equation only for `s ∈ [0,t]`.
* `Zpath`: `Z_t(h) := M^{F}_t`, `F_s = e^{(t-s)L*}h`, and its identification with
  `⟨ν_t,h⟩ - ⟨ν_0,F_0⟩ - ∫⟨D,F_s⟩ - ∫⟨R,∂F_s⟩` (`Zpath_eq`).
* `lintegral_pow_le_of_exp`: scalar `E|X|^{2m} ≤ 2 e^{1/2} (2m)! v^m` from the exponential bound
  (replaces BDG; elementary, via `|y|^{2m}/(2m)! ≤ e^{|y|}`).
* `lintegral_exp_increment_le`: `E exp(α(M_t-M_s) - α²/2 (A_t-A_s)) ≤ 1` from the supermartingale.
* `moment_Zdiff`: the bound for one test function `h` and `Z_t(h) - Z_s(h)`, given the bracket
  bounds (which are the consequence of (B.10)–(B.12)).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set intervalIntegral Real
open scoped ENNReal NNReal

namespace Kuramoto
namespace Moments

/-! ## Scalar moments from the exponential bound -/

section scalar

variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω}

/-- `|y|^{2m} ≤ (2m)! (e^{y} + e^{-y})`. -/
lemma pow_le_exp_add (y : ℝ) (n : ℕ) :
    |y| ^ (2 * n) ≤ (2 * n).factorial * (Real.exp y + Real.exp (-y)) := by
  have h := Real.pow_div_factorial_le_exp |y| (abs_nonneg y) (2 * n)
  have hf : (0 : ℝ) < (2 * n).factorial := by exact_mod_cast Nat.factorial_pos _
  have h2 : Real.exp |y| ≤ Real.exp y + Real.exp (-y) := by
    rcases abs_cases y with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]; linarith [Real.exp_pos (-y)]
    · rw [h]; linarith [Real.exp_pos y]
  rw [div_le_iff₀ hf] at h
  nlinarith

/-- **Scalar moment bound from the exponential bound** ([LP, Lemma 4.3] route D5').
If `B ≤ v` and `E exp(±a X - a²/2 B) ≤ 1` for `a = v^{-1/2}`, then
`E|X|^{2m} ≤ 2 e^{1/2} (2m)! v^m` (`X` is `AE`-measurable through the first integrand). -/
theorem lintegral_pow_le_of_exp {X B : Ω → ℝ} {v : ℝ} (hv : 0 < v) (hB : ∀ ω, B ω ≤ v)
    (hm1 : AEMeasurable (fun ω => Real.exp ((Real.sqrt v)⁻¹ * X ω -
      ((Real.sqrt v)⁻¹) ^ 2 / 2 * B ω)) μ)
    (h1 : ∫⁻ ω, ENNReal.ofReal (Real.exp ((Real.sqrt v)⁻¹ * X ω -
      ((Real.sqrt v)⁻¹) ^ 2 / 2 * B ω)) ∂μ ≤ 1)
    (h2 : ∫⁻ ω, ENNReal.ofReal (Real.exp (-(Real.sqrt v)⁻¹ * X ω -
      (-(Real.sqrt v)⁻¹) ^ 2 / 2 * B ω)) ∂μ ≤ 1) (n : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (|X ω| ^ (2 * n)) ∂μ ≤
      ENNReal.ofReal (2 * Real.exp (1 / 2) * (2 * n).factorial * v ^ n) := by
  set a : ℝ := (Real.sqrt v)⁻¹ with ha
  have hsv : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv
  have ha2 : a ^ 2 = v⁻¹ := by
    rw [ha, inv_pow, Real.sq_sqrt hv.le]
  set c : ℝ := (2 * n).factorial * v ^ n * Real.exp (1 / 2) with hc
  have hc0 : 0 ≤ c := by positivity
  -- pointwise bound
  have hpt : ∀ ω, |X ω| ^ (2 * n) ≤
      c * (Real.exp (a * X ω - a ^ 2 / 2 * B ω) + Real.exp (-a * X ω - (-a) ^ 2 / 2 * B ω)) := by
    intro ω
    have h := pow_le_exp_add (a * X ω) n
    rw [abs_mul, mul_pow, abs_of_pos (by positivity : 0 < a)] at h
    have hanp : 0 < a ^ (2 * n) := by positivity
    have e1 : Real.exp (a * X ω) ≤ Real.exp (a * X ω - a ^ 2 / 2 * B ω) * Real.exp (1 / 2) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have : a ^ 2 / 2 * B ω ≤ 1 / 2 := by
        have := mul_le_mul_of_nonneg_left (hB ω) (by positivity : 0 ≤ a ^ 2 / 2)
        calc a ^ 2 / 2 * B ω ≤ a ^ 2 / 2 * v := this
          _ = 1 / 2 := by rw [ha2]; field_simp
      linarith
    have e2 : Real.exp (-(a * X ω)) ≤
        Real.exp (-a * X ω - (-a) ^ 2 / 2 * B ω) * Real.exp (1 / 2) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have : (-a) ^ 2 / 2 * B ω ≤ 1 / 2 := by
        have := mul_le_mul_of_nonneg_left (hB ω) (by positivity : 0 ≤ (-a) ^ 2 / 2)
        calc (-a) ^ 2 / 2 * B ω ≤ (-a) ^ 2 / 2 * v := this
          _ = 1 / 2 := by rw [neg_sq, ha2]; field_simp
      linarith
    have hav : (a ^ 2) ^ n = v⁻¹ ^ n := by rw [ha2]
    have hv' : a ^ (2 * n) = (v ^ n)⁻¹ := by
      rw [pow_mul, ha2, inv_pow]
    rw [hv'] at h hanp
    have hvn : 0 < v ^ n := by positivity
    have h3 : |X ω| ^ (2 * n) ≤ v ^ n * ((2 * n).factorial * (Real.exp (a * X ω) +
        Real.exp (-(a * X ω)))) := by
      have := mul_le_mul_of_nonneg_left h hvn.le
      rwa [← mul_assoc, mul_inv_cancel₀ hvn.ne', one_mul] at this
    calc |X ω| ^ (2 * n) ≤ v ^ n * ((2 * n).factorial * (Real.exp (a * X ω) +
        Real.exp (-(a * X ω)))) := h3
      _ ≤ v ^ n * ((2 * n).factorial * (Real.exp (a * X ω - a ^ 2 / 2 * B ω) * Real.exp (1 / 2)
          + Real.exp (-a * X ω - (-a) ^ 2 / 2 * B ω) * Real.exp (1 / 2))) := by
        gcongr
      _ = _ := by rw [hc]; ring
  calc ∫⁻ ω, ENNReal.ofReal (|X ω| ^ (2 * n)) ∂μ
      ≤ ∫⁻ ω, ENNReal.ofReal c * (ENNReal.ofReal (Real.exp (a * X ω - a ^ 2 / 2 * B ω)) +
          ENNReal.ofReal (Real.exp (-a * X ω - (-a) ^ 2 / 2 * B ω))) ∂μ := by
        refine lintegral_mono fun ω => ?_
        rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le,
          ← ENNReal.ofReal_mul hc0]
        exact ENNReal.ofReal_le_ofReal (hpt ω)
    _ = ENNReal.ofReal c * (∫⁻ ω, ENNReal.ofReal (Real.exp (a * X ω - a ^ 2 / 2 * B ω)) ∂μ +
          ∫⁻ ω, ENNReal.ofReal (Real.exp (-a * X ω - (-a) ^ 2 / 2 * B ω)) ∂μ) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_add_left' hm1.ennreal_ofReal]
    _ ≤ ENNReal.ofReal c * (1 + 1) := by gcongr
    _ = ENNReal.ofReal (2 * Real.exp (1 / 2) * (2 * n).factorial * v ^ n) := by
        rw [show (1 : ℝ≥0∞) + 1 = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul hc0]
        congr 1; rw [hc]; ring

end scalar

/-! ## Increments of a positive supermartingale -/

section ratio

variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 m}

/-- For a strictly positive supermartingale `Y`, `E[Y_t / Y_s] ≤ 1` for `s ≤ t`. This turns the
supermartingale `exp(αM - α²A/2)` of `ItoInterface.expMart` into an exponential bound for the
increments `M_t - M_s`, `A_t - A_s` (the martingale `M²` of [LP, proof of Lemma 4.3]). -/
theorem lintegral_ratio_le {Y : ℝ≥0 → Ω → ℝ} (hY : Supermartingale Y ℱ μ)
    (hpos : ∀ t ω, 0 < Y t ω) {s t : ℝ≥0} (hst : s ≤ t) :
    ∫⁻ ω, ENNReal.ofReal (Y t ω * (Y s ω)⁻¹) ∂μ ≤ 1 := by
  set g : ℕ → Ω → ℝ := fun n ω => min ((Y s ω)⁻¹) n with hg
  have hgs : ∀ n, StronglyMeasurable[ℱ s] (g n) := fun n =>
    (((hY.stronglyMeasurable s).measurable.inv).min measurable_const).stronglyMeasurable
  have hg0 : ∀ n ω, 0 ≤ g n ω := fun n ω =>
    le_min (inv_nonneg.mpr (hpos s ω).le) (Nat.cast_nonneg n)
  have hgn : ∀ n ω, g n ω ≤ n := fun n ω => min_le_right _ _
  have hgm : ∀ n, StronglyMeasurable (g n) := fun n => (hgs n).mono (ℱ.le s)
  have hint : ∀ n u, Integrable (fun ω => g n ω * Y u ω) μ := by
    intro n u
    refine ((hY.integrable u).norm.const_mul (n : ℝ)).mono'
      ((hgm n).aestronglyMeasurable.mul (hY.integrable u).aestronglyMeasurable) ?_
    refine Filter.Eventually.of_forall fun ω => ?_
    rw [norm_mul, Real.norm_of_nonneg (hg0 n ω)]
    exact mul_le_mul_of_nonneg_right (hgn n ω) (norm_nonneg _)
  have hmain : ∀ n, ∫ ω, g n ω * Y t ω ∂μ ≤ 1 := by
    intro n
    have hce : μ[fun ω => g n ω * Y t ω | ℱ s] =ᵐ[μ] fun ω => g n ω * μ[Y t | ℱ s] ω :=
      condExp_mul_of_stronglyMeasurable_left (hgs n) (hint n t) (hY.integrable t)
    have hle : (fun ω => g n ω * μ[Y t | ℱ s] ω) ≤ᵐ[μ] fun ω => g n ω * Y s ω := by
      filter_upwards [hY.condExp_ae_le hst] with ω hω
      exact mul_le_mul_of_nonneg_left hω (hg0 n ω)
    have h1 : ∫ ω, g n ω * Y t ω ∂μ = ∫ ω, μ[fun ω => g n ω * Y t ω | ℱ s] ω ∂μ :=
      (integral_condExp (ℱ.le s)).symm
    have h2 : ∫ ω, μ[fun ω => g n ω * Y t ω | ℱ s] ω ∂μ ≤ ∫ ω, g n ω * Y s ω ∂μ :=
      integral_mono_ae integrable_condExp (hint n s) (hce.trans_le hle)
    have h3 : ∫ ω, g n ω * Y s ω ∂μ ≤ ∫ _ω, (1 : ℝ) ∂μ := by
      refine integral_mono (hint n s) (integrable_const _) fun ω => ?_
      have := mul_le_mul_of_nonneg_right (min_le_left ((Y s ω)⁻¹) (n : ℝ)) (hpos s ω).le
      simpa [hg, inv_mul_cancel₀ (hpos s ω).ne'] using this
    simpa using h1.trans_le (h2.trans h3)
  have hlin : ∀ n, ∫⁻ ω, ENNReal.ofReal (g n ω * Y t ω) ∂μ ≤ 1 := by
    intro n
    rw [← ofReal_integral_eq_lintegral_ofReal (hint n t)
      (Filter.Eventually.of_forall fun ω => mul_nonneg (hg0 n ω) (hpos t ω).le)]
    simpa using ENNReal.ofReal_le_ofReal (hmain n)
  have hmeas : ∀ n, AEMeasurable (fun ω => ENNReal.ofReal (g n ω * Y t ω)) μ := fun n =>
    ((hint n t).aemeasurable).ennreal_ofReal
  have hlim : ∀ ω, Filter.liminf (fun n => ENNReal.ofReal (g n ω * Y t ω)) Filter.atTop =
      ENNReal.ofReal (Y t ω * (Y s ω)⁻¹) := by
    intro ω
    refine Filter.Tendsto.liminf_eq (tendsto_atTop_of_eventually_const (i₀ := ⌈(Y s ω)⁻¹⌉₊) ?_)
    intro n hn
    have : (Y s ω)⁻¹ ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn)
    simp only [hg, min_eq_left this, mul_comm]
  calc ∫⁻ ω, ENNReal.ofReal (Y t ω * (Y s ω)⁻¹) ∂μ
      = ∫⁻ ω, Filter.liminf (fun n => ENNReal.ofReal (g n ω * Y t ω)) Filter.atTop ∂μ := by
        simp only [hlim]
    _ ≤ Filter.liminf (fun n => ∫⁻ ω, ENNReal.ofReal (g n ω * Y t ω) ∂μ) Filter.atTop :=
        lintegral_liminf_le' hmeas
    _ ≤ 1 := Filter.liminf_le_of_frequently_le' (Filter.Frequently.of_forall hlin)

end ratio

/-! ## Moments of increments of `M^F` -/

section ito

variable {P : Params} {δ : ℝ} {w : ℕ → Idx P.d} {N : ℕ} {Ω : Type*} [m : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {S : ParticleSystem P δ w N μ}
  (I : Ito.ItoInterface S)

include I in
/-- The exponential bound for increments: `E exp(α(M_t - M_s) - α²/2 (A_t - A_s)) ≤ 1` and
measurability of the integrand. -/
lemma exp_increment {F : ℝ → Idx P.d → ℝ → ℝ} (hF : Ito.IsTestVec F) (α : ℝ) {s t : ℝ≥0}
    (hst : s ≤ t) :
    AEMeasurable (fun ω => Real.exp (α * (Ito.Mproc S F t ω - Ito.Mproc S F s ω) -
      α ^ 2 / 2 * (Ito.Aproc S F t ω - Ito.Aproc S F s ω))) μ ∧
    ∫⁻ ω, ENNReal.ofReal (Real.exp (α * (Ito.Mproc S F t ω - Ito.Mproc S F s ω) -
      α ^ 2 / 2 * (Ito.Aproc S F t ω - Ito.Aproc S F s ω))) ∂μ ≤ 1 := by
  have hY := I.expMart F hF α
  have key : ∀ ω, Real.exp (α * (Ito.Mproc S F t ω - Ito.Mproc S F s ω) -
      α ^ 2 / 2 * (Ito.Aproc S F t ω - Ito.Aproc S F s ω)) =
      Real.exp (α * Ito.Mproc S F t ω - α ^ 2 / 2 * Ito.Aproc S F t ω) *
        (Real.exp (α * Ito.Mproc S F s ω - α ^ 2 / 2 * Ito.Aproc S F s ω))⁻¹ := by
    intro ω
    rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring
  have hr := lintegral_ratio_le (ℱ := I.ℱ) (Y := fun t ω =>
      Real.exp (α * Ito.Mproc S F t ω - α ^ 2 / 2 * Ito.Aproc S F t ω)) hY
      (fun _ _ => Real.exp_pos _) hst
  refine ⟨?_, ?_⟩
  · simp only [key]
    exact (hY.integrable t).aemeasurable.mul (hY.integrable s).aemeasurable.inv
  · simp only [key]; exact hr

include I in
/-- **Moment bound for the increment of `M^F`** ([LP, proof of Lemma 4.3], `M²` term; replaces
BDG): if the bracket increment `A_t - A_s ≤ v` surely, then
`E|M_t - M_s|^{2n} ≤ 2 e^{1/2} (2n)! v^n`. -/
theorem moment_increment {F : ℝ → Idx P.d → ℝ → ℝ} (hF : Ito.IsTestVec F) {s t : ℝ≥0}
    (hst : s ≤ t) {v : ℝ} (hv : 0 < v)
    (hA : ∀ ω, Ito.Aproc S F t ω - Ito.Aproc S F s ω ≤ v) (n : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (|Ito.Mproc S F t ω - Ito.Mproc S F s ω| ^ (2 * n)) ∂μ ≤
      ENNReal.ofReal (2 * Real.exp (1 / 2) * (2 * n).factorial * v ^ n) :=
  lintegral_pow_le_of_exp hv hA (exp_increment I hF _ hst).1
    (exp_increment I hF _ hst).2 (exp_increment I hF _ hst).2 n

include I in
/-- The same from time `0`: if `A^F_t ≤ v` surely then `E|M^F_t|^{2n} ≤ 2 e^{1/2} (2n)! v^n`. -/
theorem moment_Mproc {F : ℝ → Idx P.d → ℝ → ℝ} (hF : Ito.IsTestVec F) (t : ℝ≥0) {v : ℝ}
    (hv : 0 < v) (hA : ∀ ω, Ito.Aproc S F t ω ≤ v) (n : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (|Ito.Mproc S F t ω| ^ (2 * n)) ∂μ ≤
      ENNReal.ofReal (2 * Real.exp (1 / 2) * (2 * n).factorial * v ^ n) := by
  have h0 : ∀ ω, Ito.Mproc S F 0 ω = 0 := fun ω => Ito.martPath_zero _ _
  have h0' : ∀ ω, Ito.Aproc S F 0 ω = 0 := fun ω => Ito.brPath_zero _ _
  have := moment_increment I hF (bot_le : (0 : ℝ≥0) ≤ t) hv (by simpa [h0'] using hA) n
  simpa [h0] using this

end ito

/-! ## The regularity input on the adjoint semigroup (block C4) -/

section adj

variable {P : Params} {δ r : ℝ} {hr : SelfCons P δ r} {V : V0Data P δ r}

/-- **Regularity of the adjoint semigroup** (block C4; [LP, App. B], `eq:B.10`–`eq:B.12`,
Prop. `prop:reg_semigroup_adjoint`). For a smooth periodic function vector `h`, `adjFun h t` is a
classical realisation of `e^{tL*}h` (`ψ = 0`):

* `contDiff`, `periodic`, `bdd`: `(t,θ) ↦ adjFun h t k θ` is jointly `C^∞`, `2π`-periodic in `θ`,
  with `∂_θ` bounded. A smooth extension across the initial time makes
  `F_s = adjFun h (t-s)` a global admissible test function in the sense of
  `Ito.IsTestVec`;
* `funH_eq_aux` (and the derived `funH_eq`): `adjFun h t` is `e^{tL*}h` in `Hd`, `t ≥ 0`;
* `pde`: `∂_t adjFun = Ladj (adjFun)` up to a constant per class (the paper's `L*` differs from
  `Ladj` by such a constant, see `LinearLink`), for `t ≥ 0`;
* `zero`: `adjFun h 0 = h` up to a constant per class (`Tadj 0 = id`, constants invisible in `Hd`).
-/
structure AdjSmooth (I : LinearInputsFor P δ r hr V) where
  /-- `adjFun h t = e^{tL*}h`. -/
  adjFun : (Idx P.d → ℝ → ℝ) → ℝ → Idx P.d → ℝ → ℝ
  /-- Joint smoothness. -/
  contDiff : ∀ h, SmoothPer P h → ∀ (k : Idx P.d) (n : ℕ),
    ContDiff ℝ n (Function.uncurry fun t θ => adjFun h t k θ)
  /-- Periodicity in `θ`. -/
  periodic : ∀ h, SmoothPer P h → ∀ t k θ, adjFun h t k (θ + 2 * π) = adjFun h t k θ
  /-- Boundedness of `∂_θ`. -/
  bdd : ∀ h, SmoothPer P h → ∃ C : ℝ, ∀ t k θ,
    |Ito.dθ (fun t θ => adjFun h t k θ) t θ| ≤ C
  /-- `adjFun h t` is `e^{tL*}h`, `t ≥ 0`. -/
  funH_eq_aux : ∀ h (hh : SmoothPer P h) (s : ℝ), 1 ≤ s → ∀ t : ℝ, 0 ≤ t →
    ∀ hw : SmoothPer P (adjFun h t), funH P s (adjFun h t) hw = I.Tadj s 0 t (funH P s h hh)
  /-- `∂_t adjFun = Ladj adjFun + c`, `t ≥ 0`. -/
  pde : ∀ h, SmoothPer P h → ∃ c : ℝ → Idx P.d → ℝ, ∀ t : ℝ, 0 ≤ t → ∀ k θ,
    Ito.dt (fun t θ => adjFun h t k θ) t θ =
      Ladj P δ (qvec P δ (2 * P.K * r)) (adjFun h t) k θ + c t k
  /-- `adjFun h 0 = h` modulo constants. -/
  zero : ∀ h, SmoothPer P h → ∃ c : Idx P.d → ℝ, ∀ k θ, adjFun h 0 k θ = h k θ + c k

namespace AdjSmooth

variable {I : LinearInputsFor P δ r hr V} (A : AdjSmooth I)

/-- Each time slice of `adjFun` is smooth and periodic (from `contDiff` and `periodic`). -/
lemma smooth_adjFun {h : Idx P.d → ℝ → ℝ} (hh : SmoothPer P h) (t : ℝ) :
    SmoothPer P (A.adjFun h t) := fun k =>
  ⟨fun n => (A.contDiff h hh k n).comp (contDiff_const.prodMk contDiff_id),
    fun θ => A.periodic h hh t k θ⟩

/-- `adjFun h t` is `e^{tL*}h` in `Hd`, `t ≥ 0` (the smoothness of the slice is derived). -/
lemma funH_eq (h : Idx P.d → ℝ → ℝ) (hh : SmoothPer P h) (s : ℝ) (hs : 1 ≤ s) (t : ℝ)
    (ht : 0 ≤ t) : funH P s (A.adjFun h t) (A.smooth_adjFun hh t) = I.Tadj s 0 t (funH P s h hh) :=
  A.funH_eq_aux h hh s hs t ht _

/-- The time-reversed test function `F_u = e^{(t-u)L*}h` of [LP, `eq:SPDE_weak_F`]. -/
def Fadj (h : Idx P.d → ℝ → ℝ) (t : ℝ) : ℝ → Idx P.d → ℝ → ℝ :=
  fun u k θ => A.adjFun h (t - u) k θ

lemma isTestVec_Fadj {h : Idx P.d → ℝ → ℝ} (hh : SmoothPer P h) (t : ℝ) :
    Ito.IsTestVec (A.Fadj h t) := by
  intro k
  refine ⟨?_, fun u θ => A.periodic h hh _ k θ, ?_⟩
  · exact (A.contDiff h hh k 2).comp ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd)
  · obtain ⟨C, hC⟩ := A.bdd h hh
    exact ⟨C, fun u θ => hC (t - u) k θ⟩

/-- `∂_u F_u + L* F_u` is constant in `θ` for `u ∈ [0,t]`: `F_u = e^{(t-u)L*}h` solves the backward
equation ([LP, `eq:SPDE_weak_F`]). -/
lemma Fadj_eigen {h : Idx P.d → ℝ → ℝ} (hh : SmoothPer P h) :
    ∃ c : ℝ → Idx P.d → ℝ, ∀ t u : ℝ, u ≤ t → ∀ k θ,
      Ito.dt (fun u θ => A.Fadj h t u k θ) u θ +
        Ladj P δ (qvec P δ (2 * P.K * r)) (A.Fadj h t u) k θ = c (t - u) k := by
  obtain ⟨c, hc⟩ := A.pde h hh
  refine ⟨fun τ k => -c τ k, fun t u hu k θ => ?_⟩
  have h1 := Ito.hasDerivAt_g_t (A.contDiff h hh k 2) (t - u) θ
  have h2 : HasDerivAt (fun u : ℝ => t - u) (-1) u := by
    simpa using (hasDerivAt_id u).const_sub t
  have h3 := h1.scomp u h2
  have e : Ito.dt (fun u θ => A.Fadj h t u k θ) u θ =
      -Ito.dt (fun t θ => A.adjFun h t k θ) (t - u) θ := by
    have := h3.deriv
    simpa [Function.comp_def, Fadj, Ito.dt] using this
  rw [e, hc (t - u) (by linarith) k θ]
  show _ + Ladj P δ (qvec P δ (2 * P.K * r)) (A.adjFun h (t - u)) k θ = _
  ring

end AdjSmooth

end adj

/-! ## Identification of `Z_t(h)` with `M^F_t` -/

section ident

open Weak

variable {P : Params} {δ r : ℝ} {hr : SelfCons P δ r} {V : V0Data P δ r} {w : ℕ → Idx P.d} {N : ℕ}

/-- **`Weak.weak_form_of_eigen` with the eigen-equation only on `[0,t]`** (the proof only uses it
there). -/
theorem weak_form_of_eigen_loc (hpos : ∀ k, 0 < classCount P w N k) {qv : Idx P.d → ℝ → ℝ}
    (hq : ∀ k, Smooth2 (qv k)) (hst : Stationary δ qv)
    (hmass : ∀ k, ∫ θ in (0 : ℝ)..(2 * π), qv k θ = 1)
    {x : ℝ≥0 → Fin N → ℝ} (hx : Continuous x) {F : ℝ → Idx P.d → ℝ → ℝ}
    (hF : Ito.IsTestVec F) (c : ℝ → Idx P.d → ℝ) (t : ℝ≥0)
    (hc : ∀ s : ℝ, 0 ≤ s → s ≤ t → ∀ k θ,
      Ito.dt (fun s θ => F s k θ) s θ + Ladj P δ qv (F s) k θ = c s k) :
    Ito.martPath P δ w N F x t =
      nuPair P w N (x t) qv (F t) - nuPair P w N (x 0) qv (F 0)
      - ∫ s in (0 : ℝ)..(t : ℝ),
        (Dpair P w N qv (F s) + Rpair P w N (x s.toNNReal) qv (F s)) := by
  rw [weak_form hpos hq hst hx hF t]
  congr 1
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [Set.uIcc_of_le (NNReal.coe_nonneg t)] at hs
  have : nuPair P w N (x s.toNNReal) qv
      (fun k θ => Ito.dt (fun s θ => F s k θ) s θ + Ladj P δ qv (F s) k θ) = 0 := by
    have h : (fun k θ => Ito.dt (fun s θ => F s k θ) s θ + Ladj P δ qv (F s) k θ) =
        fun k _ => c s k := by funext k θ; exact hc s hs.1 hs.2 k θ
    rw [h]; exact nuPair_const hpos _ hmass _
  simp only [this]; ring

variable {I : LinearInputsFor P δ r hr V} (A : AdjSmooth I)

/-- **The noise `Z_t(h)`** of [LP, `eq:SPDE_Ztth`], defined pathwise as the martingale part
`M^F_t` of the test function `F_s = e^{(t-s)L*}h`. -/
def Zpath (w : ℕ → Idx P.d) (h : Idx P.d → ℝ → ℝ) (t : ℝ≥0) (x : ℝ≥0 → Fin N → ℝ) : ℝ :=
  Ito.martPath P δ w N (A.Fadj h t) x t

/-- `⟨ν, F_t⟩ = ⟨ν, h⟩`: `F_t = e^{0·L*}h = h` up to constants, invisible against `ν`. -/
lemma nuPair_Fadj_end (hpos : ∀ k, 0 < classCount P w N k) {h : Idx P.d → ℝ → ℝ}
    (hh : SmoothPer P h) (y : Fin N → ℝ) (t : ℝ) :
    nuPair P w N y (qvec P δ (2 * P.K * r)) (A.Fadj h t t) =
      nuPair P w N y (qvec P δ (2 * P.K * r)) h := by
  obtain ⟨c, hc⟩ := A.zero h hh
  have hF : A.Fadj h t t = fun k θ => h k θ + c k := by
    funext k θ; simp [AdjSmooth.Fadj, hc]
  rw [hF]
  unfold nuPair
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [nuK_add (P := P) (w := w) (N := N) y
    ((q_contDiff δ (P.ω k) (2 * P.K * r) 0).continuous) ((hh k).cd 0).continuous continuous_const]
  have hmass : ∀ k, ∫ θ in (0 : ℝ)..(2 * π), qvec P δ (2 * P.K * r) k θ = 1 :=
    fun k => q_integral _ _ _
  rw [nuK_const hpos y hmass k (c k)]; ring

/-- **Identification of `Z_t(h)`** ([LP, `eq:SPDE_weak_F`, `eq:SPDE_Ztth`]): along a continuous
path `x`,
`Z_t(h) = ⟨ν_t,h⟩ - ⟨ν_0,F_0⟩ - ∫₀ᵗ (⟨D_N,F_s⟩ + ⟨R_N(ν_s),∂_θF_s⟩) ds`, `F_s = e^{(t-s)L*}h`. -/
theorem Zpath_eq (hpos : ∀ k, 0 < classCount P w N k)
    (hr : momC P (qvec P δ (2 * P.K * r)) = r) {h : Idx P.d → ℝ → ℝ} (hh : SmoothPer P h)
    {x : ℝ≥0 → Fin N → ℝ} (hx : Continuous x) (t : ℝ≥0) :
    Zpath A w h t x =
      nuPair P w N (x t) (qvec P δ (2 * P.K * r)) h
      - nuPair P w N (x 0) (qvec P δ (2 * P.K * r)) (A.Fadj h t 0)
      - ∫ s in (0 : ℝ)..(t : ℝ),
        (Dpair P w N (qvec P δ (2 * P.K * r)) (A.Fadj h t s) +
          Rpair P w N (x s.toNNReal) (qvec P δ (2 * P.K * r)) (A.Fadj h t s)) := by
  obtain ⟨c, hc⟩ := A.Fadj_eigen hh
  have hmass : ∀ k, ∫ θ in (0 : ℝ)..(2 * π), qvec P δ (2 * P.K * r) k θ = 1 :=
    fun k => q_integral _ _ _
  have := weak_form_of_eigen_loc (δ := δ) (w := w) hpos
    (qv := qvec P δ (2 * P.K * r)) (fun _ => ⟨q_contDiff _ _ _ 2, q_periodic _ _ _⟩)
    (stationary_qvec δ r hr) hmass hx (A.isTestVec_Fadj hh t)
    (fun s k => c ((t : ℝ) - s) k) t
    (fun s _ hst k θ => hc t s hst k θ)
  rw [Zpath, this, nuPair_Fadj_end A hpos hh]

end ident

/-! ## The moment bound for one test function -/

section zmoment

variable {P : Params} {δ r : ℝ} {hr : SelfCons P δ r} {V : V0Data P δ r} {w : ℕ → Idx P.d} {N : ℕ}

lemma abs_add_pow_le (a b : ℝ) (p : ℕ) :
    |a + b| ^ p ≤ 2 ^ p * (|a| ^ p + |b| ^ p) := by
  have h1 : |a + b| ≤ 2 * max |a| |b| := by
    calc |a + b| ≤ |a| + |b| := abs_add_le a b
      _ ≤ 2 * max |a| |b| := by linarith [le_max_left |a| |b|, le_max_right |a| |b|]
  have h2 : |a + b| ^ p ≤ (2 * max |a| |b|) ^ p := pow_le_pow_left₀ (abs_nonneg _) h1 p
  rw [mul_pow] at h2
  refine h2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rcases max_choice |a| |b| with h | h <;> rw [h]
  · linarith [pow_nonneg (abs_nonneg b) p]
  · linarith [pow_nonneg (abs_nonneg a) p]

lemma isTest_comb {g g' : ℝ → ℝ → ℝ} (hg : Ito.IsTest g) (hg' : Ito.IsTest g') (a b : ℝ) :
    Ito.IsTest (Ito.comb a b g g') := by
  refine ⟨Ito.contDiff_comb hg.1 hg'.1 a b, fun t θ => ?_, ?_⟩
  · simp only [Ito.comb, hg.2.1 t θ, hg'.2.1 t θ]
  · obtain ⟨C, hC⟩ := hg.2.2
    obtain ⟨C', hC'⟩ := hg'.2.2
    refine ⟨|a| * C + |b| * C', fun t θ => ?_⟩
    rw [Ito.dθ_comb hg.1 hg'.1 a b]
    calc |a * Ito.dθ g t θ + b * Ito.dθ g' t θ|
        ≤ |a * Ito.dθ g t θ| + |b * Ito.dθ g' t θ| := abs_add_le _ _
      _ ≤ |a| * C + |b| * C' := by
        rw [abs_mul, abs_mul]
        gcongr
        · exact hC t θ
        · exact hC' t θ

variable {I : LinearInputsFor P δ r hr V} (A : AdjSmooth I)

/-- The difference test function `F^t - F^s`, `F^t_u = e^{(t-u)L*}h`, of the first term `M¹` in
[LP, proof of Lemma 4.3]. -/
def Gdiff (h : Idx P.d → ℝ → ℝ) (t s : ℝ) : ℝ → Idx P.d → ℝ → ℝ :=
  fun u k θ => 1 * A.Fadj h t u k θ + (-1) * A.Fadj h s u k θ

lemma isTestVec_Gdiff {h : Idx P.d → ℝ → ℝ} (hh : SmoothPer P h) (t s : ℝ) :
    Ito.IsTestVec (Gdiff A h t s) := fun k =>
  isTest_comb (A.isTestVec_Fadj hh t k) (A.isTestVec_Fadj hh s k) 1 (-1)

/-- The noise `Z_t(h)` along the trajectories of a particle system. -/
def Zproc {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (S : ParticleSystem P δ w N μ) (h : Idx P.d → ℝ → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  Zpath A w h t (fun s => S.φ s ω)

variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {S : ParticleSystem P δ w N μ}

/-- Time-reversed test functions `g_τ(s,θ) = v(τ - s, θ)` have `genInt` jointly continuous in `(τ, s)`. -/
lemma continuous_genInt_rev {v : ℝ → ℝ → ℝ} (hv : ContDiff ℝ 2 (Function.uncurry v))
    {x : ℝ≥0 → Fin N → ℝ} (hx : Continuous x) (j : Fin N) :
    Continuous (Function.uncurry fun τ s : ℝ =>
      Ito.genInt P δ w N (fun s θ => v (τ - s) θ) x j s) := by
  have hxs : Continuous fun s : ℝ => x s.toNNReal := hx.comp continuous_real_toNNReal
  have hxj : Continuous fun s : ℝ => x s.toNNReal j := (continuous_apply j).comp hxs
  have hdr : Continuous fun s : ℝ => drift P δ w N (x s.toNNReal) j :=
    (continuous_apply j).comp ((drift_lipschitz P δ w N).continuous.comp hxs)
  have e : ∀ τ s : ℝ, Ito.genInt P δ w N (fun s θ => v (τ - s) θ) x j s =
      -Ito.dt v (τ - s) (x s.toNNReal j) + 1 / 2 * Ito.dθθ v (τ - s) (x s.toNNReal j) +
        drift P δ w N (x s.toNNReal) j * Ito.dθ v (τ - s) (x s.toNNReal j) := by
    intro τ s
    unfold Ito.genInt
    have h1 : Ito.dt (fun s θ => v (τ - s) θ) s (x s.toNNReal j) =
        -Ito.dt v (τ - s) (x s.toNNReal j) := by
      have := (Ito.hasDerivAt_g_t hv (τ - s) (x s.toNNReal j)).comp s
        ((hasDerivAt_id s).const_sub τ)
      rw [show Ito.dt (fun s θ => v (τ - s) θ) s (x s.toNNReal j) = _ from this.deriv]
      simp
    rw [h1]; rfl
  have hc : Continuous fun p : ℝ × ℝ => (p.1 - p.2, x p.2.toNNReal j) :=
    (continuous_fst.sub continuous_snd).prodMk (hxj.comp continuous_snd)
  have hu : ∀ {f : ℝ → ℝ → ℝ}, Continuous (Function.uncurry f) →
      Continuous fun p : ℝ × ℝ => f (p.1 - p.2) (x p.2.toNNReal j) := fun hf => hf.comp hc
  show Continuous fun p : ℝ × ℝ => Ito.genInt P δ w N (fun s θ => v (p.1 - s) θ) x j p.2
  simp only [e]
  exact (((hu (Ito.continuous_dt hv)).neg).add
    (continuous_const.mul (hu (Ito.continuous_dθθ hv)))).add
    ((hdr.comp continuous_snd).mul (hu (Ito.continuous_dθ hv)))

/-- `t ↦ Z_t(h)` (as a function of `t ∈ ℝ`, with `t.toNNReal`) is continuous along every
continuous path `x`: direct from the definition (a jointly continuous parameter integral). -/
lemma continuous_Zpath {h : Idx P.d → ℝ → ℝ} (hh : SmoothPer P h) {x : ℝ≥0 → Fin N → ℝ}
    (hx : Continuous x) : Continuous fun t : ℝ => Zpath A w h t.toNNReal x := by
  unfold Zpath Ito.martPath
  refine continuous_finsetSum _ fun k _ => continuous_const.mul
    (continuous_finsetSum _ fun j _ => ?_)
  have hv : ContDiff ℝ 2 (Function.uncurry fun t θ => A.adjFun h t k θ) :=
    A.contDiff h hh k 2
  have hxs : Continuous fun s : ℝ => x s.toNNReal := hx.comp continuous_real_toNNReal
  unfold Ito.partMart
  have hq : Continuous fun t : ℝ => ((t.toNNReal : ℝ≥0) : ℝ) :=
    NNReal.continuous_coe.comp continuous_real_toNNReal
  have h1 : Continuous fun t : ℝ => A.adjFun h (((t.toNNReal : ℝ≥0) : ℝ) - ((t.toNNReal : ℝ≥0) : ℝ)) k
      (x t.toNNReal j) :=
    hv.continuous.comp ((hq.sub hq).prodMk ((continuous_apply j).comp hxs))
  have h2 : Continuous fun t : ℝ => A.adjFun h (((t.toNNReal : ℝ≥0) : ℝ) - 0) k (x 0 j) :=
    hv.continuous.comp ((hq.sub continuous_const).prodMk continuous_const)
  have h3 := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (a₀ := 0) (μ := volume)
    (f := fun t s : ℝ => Ito.genInt P δ w N
      (fun s θ => A.adjFun h (((t.toNNReal : ℝ≥0) : ℝ) - s) k θ) x j s)
    ((continuous_genInt_rev (P := P) (δ := δ) (w := w) hv hx j).comp
      ((hq.comp continuous_fst).prodMk continuous_snd)) hq
  exact (h1.sub h2).sub h3

lemma Zproc_eq (h : Idx P.d → ℝ → ℝ) (t : ℝ≥0) (ω : Ω) :
    Zproc A S h t ω = Ito.Mproc S (A.Fadj h t) t ω := rfl

/-- **Pathwise continuity of the coordinates `t ↦ Z_t(h)`**, derived from the continuity of the
angles (`S.solves`) and the smoothness of `e^{tL*}h`. -/
lemma ae_continuous_Zproc (S : ParticleSystem P δ w N μ) {h : Idx P.d → ℝ → ℝ}
    (hh : SmoothPer P h) :
    ∀ᵐ ω ∂μ, Continuous fun t : ℝ => Zproc A S h t.toNNReal ω := by
  filter_upwards [S.solves] with ω hω
  exact continuous_Zpath A hh hω.1

/-- **Moments of `Z_t(h) - Z_s(h)` for one test function `h`** ([LP, proof of Lemma 4.3]).
With `F^t_u = e^{(t-u)L*}h`, `Z_t - Z_s = (M^{F^t}_t - M^{F^t}_s) + M^{F^t - F^s}_s` (the terms
`M²` and `M¹` of the paper with `s' = s`, `t' = t`). If the brackets satisfy
`A^{F^t - F^s}_s ≤ v₁` and `A^{F^t}_t - A^{F^t}_s ≤ v₂` surely (this is where (B.10)–(B.12)
enter: `v₁ ≲ N⁻¹ (t-s)^{1/2-2ε}`, `v₂ ≲ N⁻¹ (t-s)^{1/2-ε}`-type bounds), then
`E|Z_t(h) - Z_s(h)|^{2n} ≤ 2^{2n} · 2 e^{1/2} (2n)! (v₁^n + v₂^n)`. -/
theorem moment_Zdiff (I' : Ito.ItoInterface S) {h : Idx P.d → ℝ → ℝ} (hh : SmoothPer P h)
    {s t : ℝ≥0} (hst : s ≤ t) {v₁ v₂ : ℝ} (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hA₁ : ∀ ω, Ito.Aproc S (Gdiff A h t s) s ω ≤ v₁)
    (hA₂ : ∀ ω, Ito.Aproc S (A.Fadj h t) t ω - Ito.Aproc S (A.Fadj h t) s ω ≤ v₂) (n : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (|Zproc A S h t ω - Zproc A S h s ω| ^ (2 * n)) ∂μ ≤
      ENNReal.ofReal (2 ^ (2 * n) * (2 * Real.exp (1 / 2) * (2 * n).factorial *
        (v₁ ^ n + v₂ ^ n))) := by
  set c : ℝ := 2 * Real.exp (1 / 2) * (2 * n).factorial with hc
  have hc0 : 0 ≤ c := by positivity
  have hFt := A.isTestVec_Fadj hh t
  have hFs := A.isTestVec_Fadj hh s
  have hG := isTestVec_Gdiff A hh t s
  have hae : ∀ᵐ ω ∂μ, Zproc A S h t ω - Zproc A S h s ω =
      (Ito.Mproc S (A.Fadj h t) t ω - Ito.Mproc S (A.Fadj h t) s ω) +
        Ito.Mproc S (Gdiff A h t s) s ω := by
    filter_upwards [S.solves] with ω hω
    have := Ito.martPath_comb (P := P) (δ := δ) (w := w) (N := N) (F := A.Fadj h t)
      (G := A.Fadj h s) (fun k => (hFt k).1) (fun k => (hFs k).1) 1 (-1) hω.1 s
    have this' : Ito.martPath P δ w N (Gdiff A h t s) (fun u => S.φ u ω) s =
        1 * Ito.martPath P δ w N (A.Fadj h t) (fun u => S.φ u ω) s +
          (-1) * Ito.martPath P δ w N (A.Fadj h s) (fun u => S.φ u ω) s := this
    simp only [Zproc_eq, Ito.Mproc]
    rw [this']
    ring
  have hM1 := moment_Mproc I' hG s hv₁ hA₁ n
  have hM2 := moment_increment I' hFt hst hv₂ hA₂ n
  have hmeas : AEMeasurable (fun ω => ENNReal.ofReal
      (|Ito.Mproc S (A.Fadj h t) t ω - Ito.Mproc S (A.Fadj h t) s ω| ^ (2 * n))) μ := by
    have hmt : ∀ u, Measurable (Ito.Mproc S (A.Fadj h t) u) := fun u =>
      (((I'.mart hFt).stronglyMeasurable u).mono (I'.ℱ.le u)).measurable
    exact (((continuous_abs.measurable.comp ((hmt t).sub (hmt s))).pow_const _)
      ).ennreal_ofReal.aemeasurable
  calc ∫⁻ ω, ENNReal.ofReal (|Zproc A S h t ω - Zproc A S h s ω| ^ (2 * n)) ∂μ
      ≤ ∫⁻ ω, ENNReal.ofReal (2 ^ (2 * n)) *
          (ENNReal.ofReal (|Ito.Mproc S (A.Fadj h t) t ω - Ito.Mproc S (A.Fadj h t) s ω| ^ (2 * n))
          + ENNReal.ofReal (|Ito.Mproc S (Gdiff A h t s) s ω| ^ (2 * n))) ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [hae] with ω hω
        rw [hω, ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (by
          have := abs_add_pow_le (Ito.Mproc S (A.Fadj h t) t ω - Ito.Mproc S (A.Fadj h t) s ω)
            (Ito.Mproc S (Gdiff A h t s) s ω) (2 * n)
          linarith [this])
    _ = ENNReal.ofReal (2 ^ (2 * n)) * (∫⁻ ω, ENNReal.ofReal
          (|Ito.Mproc S (A.Fadj h t) t ω - Ito.Mproc S (A.Fadj h t) s ω| ^ (2 * n)) ∂μ
          + ∫⁻ ω, ENNReal.ofReal (|Ito.Mproc S (Gdiff A h t s) s ω| ^ (2 * n)) ∂μ) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left' hmeas]
    _ ≤ ENNReal.ofReal (2 ^ (2 * n)) * (ENNReal.ofReal (c * v₂ ^ n) + ENNReal.ofReal (c * v₁ ^ n)) := by
        gcongr
    _ = ENNReal.ofReal (2 ^ (2 * n) * (c * (v₁ ^ n + v₂ ^ n))) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

end zmoment

end Moments
end Kuramoto
