module

public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.PSeries
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# Traveling waves in the stochastic Kuramoto model

Luçon and Poquet, arXiv:1505.00497v2, Theorem 2.3. In a finite population of
noisy coupled rotators with symmetric frequency disorder, an imbalance between
frequency classes drives a synchronized profile around the circle. Over times
of order √N the empirical profile follows this motion uniformly after a
logarithmic waiting time. The theorem uses a locally constructed stationary
branch, with positive probability for each indexed class including frequency zero.
-/

@[expose] public section

open Real MeasureTheory Set Filter Topology

noncomputable section

namespace KuramotoLP

/-- Class labels `k = -d, …, d`. -/
abbrev Idx (d : ℕ) := Finset.Icc (-(d : ℤ)) d

theorem neg_mem_interval {d : ℕ} (k : Idx d) :
    -k.val ∈ Finset.Icc (-(d : ℤ)) d := by
  obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp k.property
  exact Finset.mem_Icc.mpr ⟨neg_le_neg hu, (neg_le_neg hl).trans_eq (neg_neg _)⟩

/-- The reflection `k ↦ -k` on class labels. -/
def Idx.neg {d : ℕ} (k : Idx d) : Idx d :=
  ⟨-k.1, neg_mem_interval k⟩

/-- Model parameters: coupling `K`, symmetric frequencies `ω` and symmetric class weights `lam`
(the law `λ` of the disorder). -/
structure Params where
  /-- Number of positive-index classes. -/
  d : ℕ
  /-- Coupling strength. -/
  K : ℝ
  /-- Frequency of class `k`. -/
  ω : Idx d → ℝ
  /-- Probability `λᵏ` of class `k`. -/
  lam : Idx d → ℝ
  lam_pos : ∀ k, 0 < lam k
  sum_lam : ∑ k, lam k = 1
  ω_neg : ∀ k, ω (Idx.neg k) = -ω k
  lam_neg : ∀ k, lam (Idx.neg k) = lam k

/-- The stationary profile `S δ ω₀ θ x` of [LP, (1.9)], with `4πδω₀ = 2π a`, `a = 2δω₀`. -/
noncomputable def S (δ ω₀ θ x : ℝ) : ℝ :=
  exp (x * cos θ + 2 * δ * ω₀ * θ) *
    ((1 - exp (4 * π * δ * ω₀)) * (∫ u in (0 : ℝ)..θ, exp (-x * cos u - 2 * δ * ω₀ * u)) +
      exp (4 * π * δ * ω₀) * (∫ u in (0 : ℝ)..(2 * π), exp (-x * cos u - 2 * δ * ω₀ * u)))

/-- The normalising constant `Z δ ω₀ x = ∫₀^{2π} S`. -/
noncomputable def Z (δ ω₀ x : ℝ) : ℝ := ∫ θ in (0 : ℝ)..(2 * π), S δ ω₀ θ x

/-- The normalised density `q = S / Z`. -/
noncomputable def q (δ ω₀ x θ : ℝ) : ℝ := S δ ω₀ θ x / Z δ ω₀ x

/-- `Ψ_δ(x)`-type functional: `∑ₖ λᵏ (∫₀^{2π} cos θ S(ω^k)) / Z(ω^k)`. -/
noncomputable def Ψδ (P : Params) (δ x : ℝ) : ℝ :=
  ∑ k, P.lam k * (∫ θ in (0 : ℝ)..(2 * π), cos θ * S δ (P.ω k) θ x) / Z δ (P.ω k) x

/-- Positive Fourier modes in square-summable coordinates. -/
abbrev L2 := lp (fun _mode : ℕ => ℂ) 2

def freq (n : ℕ) : ℝ := n + 1

lemma freq_pos (n : ℕ) : 0 < freq n := by unfold freq; positivity

def ofMem (f : ℕ → ℂ) (hf : Memℓp f 2) : L2 := ⟨(f : PreLp fun _mode : ℕ => ℂ), hf⟩

/-- Each component carries the square root of the weight of its class. -/
abbrev Hd (P : Params) := PiLp 2 (fun _class : Idx P.d => L2)

def eN (m : ℤ) (θ : ℝ) : ℂ := Complex.exp (-(m : ℂ) * Complex.I * (θ : ℂ))

def fc (u : ℝ → ℝ) (m : ℤ) : ℂ :=
  (((2 * π)⁻¹ : ℝ) : ℂ) * ∫ θ in (0 : ℝ)..(2 * π), (u θ : ℂ) * eN m θ

/-- Fourier coordinates of the rotated synchronized profile in the weighted H⁻¹ norm. -/
def LPprofileCoeff (P : Params) (δ r ψ : ℝ) (k : Idx P.d) (n : ℕ) : ℂ :=
  Complex.exp (((-(freq n * ψ) : ℝ) : ℂ) * Complex.I) *
    ((Real.sqrt (P.lam k) : ℂ) * (((freq n ^ (-1 : ℝ) : ℝ) : ℂ) *
      fc (q δ (P.ω k) (2 * P.K * r)) ((n : ℤ) + 1)))

/-- Classwise square-summable representation of this smooth periodic density. -/
noncomputable def LPprofile (P : Params) (δ r ψ : ℝ) : Hd P := by
  classical
  exact WithLp.toLp 2 fun k =>
    if h : Memℓp (LPprofileCoeff P δ r ψ k) 2 then ofMem _ h else 0

section ParticlesAndMeasures

open Filter Topology MeasureTheory ProbabilityTheory Set Real

open scoped ENNReal NNReal

variable (P : Params)

/-- `Nᵏ`: number of the first `N` rotators whose frequency class is `k`. -/
def classCount (w : ℕ → Idx P.d) (N : ℕ) (k : Idx P.d) : ℕ :=
  ((Finset.range N).filter (fun j => w j = k)).card

/-- Empirical proportion `λ_Nᵏ = Nᵏ / N`. -/
noncomputable def propN (w : ℕ → Idx P.d) (N : ℕ) (k : Idx P.d) : ℝ :=
  (classCount P w N k : ℝ) / N

/-- Disorder fluctuation `ξ_Nᵏ = √N (λ_Nᵏ - λᵏ)` [LP, (2.2)]. -/
noncomputable def xi (w : ℕ → Idx P.d) (N : ℕ) (k : Idx P.d) : ℝ :=
  Real.sqrt N * (propN P w N k - P.lam k)

/-- Admissible disorder sequence [LP, Def. 2.1]. -/
def Admissible (w : ℕ → Idx P.d) : Prop :=
  (∀ k, Tendsto (fun N => propN P w N k) atTop (𝓝 (P.lam k))) ∧
    ∀ ζ > (0 : ℝ), ∀ᶠ N : ℕ in atTop, ∀ k, |xi P w N k| ≤ (N : ℝ) ^ ζ

/-- The circle `𝕋 = ℝ/2πℤ`. -/
abbrev Circ := AddCircle (2 * π)

instance positivePeriod : Fact (0 < 2 * π) := ⟨by positivity⟩

/-- `μ̂_{n+1} = (2π)⁻¹ ∫ e^{-i(n+1)θ} μ(dθ)`. -/
def measCoeff (μ : Measure Circ) (n : ℕ) : ℂ :=
  (((2 * π)⁻¹ : ℝ) : ℂ) * ∫ x, fourier (-((n : ℤ) + 1)) x ∂μ

lemma norm_measCoeff_le (μ : Measure Circ) [IsProbabilityMeasure μ] (n : ℕ) :
    ‖measCoeff μ n‖ ≤ (2 * π)⁻¹ := by
  have h1 : ‖∫ x, fourier (-((n : ℤ) + 1)) x ∂μ‖ ≤ 1 := by
    have := norm_integral_le_of_norm_le_const (μ := μ) (C := 1)
      (f := fun x => fourier (-((n : ℤ) + 1)) x) (Filter.Eventually.of_forall fun x =>
        (ContinuousMap.norm_coe_le_norm _ x).trans (fourier_norm _).le)
    simpa using this
  rw [measCoeff, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]
  calc (2 * π)⁻¹ * ‖∫ x, fourier (-((n : ℤ) + 1)) x ∂μ‖ ≤ (2 * π)⁻¹ * 1 := by gcongr
    _ = (2 * π)⁻¹ := mul_one _

/-- `n ↦ (n+1)^{2s}` is summable for `s < -1/2`. -/
lemma summable_freq_rpow {s : ℝ} (hs : s < -1 / 2) :
    Summable fun n : ℕ => freq n ^ (2 * s) := by
  have h : Summable fun n : ℕ => (n : ℝ) ^ (2 * s) := Real.summable_nat_rpow.mpr (by linarith)
  have h' := (summable_nat_add_iff 1).mpr h
  refine h'.congr fun n => ?_
  simp [freq]

lemma memℓp_ofMeasure {s : ℝ} (hs : s < -1 / 2) (μ : Measure Circ) [IsProbabilityMeasure μ] :
    Memℓp (fun n => ((freq n ^ s : ℝ) : ℂ) * measCoeff μ n) 2 := by
  refine memℓp_gen ?_
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    ((summable_freq_rpow hs).mul_left ((2 * π)⁻¹ ^ 2))
  have hf := freq_pos n
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_pow,
    ← Real.rpow_natCast (freq n ^ s), ← Real.rpow_mul hf.le, mul_comm]
  push_cast
  rw [mul_comm s 2]
  gcongr
  exact norm_measCoeff_le μ n

/-- The probability measure `μ` as an element of level `s < -1/2`. -/
def ofMeasure {s : ℝ} (hs : s < -1 / 2) (μ : Measure Circ) [IsProbabilityMeasure μ] : L2 :=
  ofMem _ (memℓp_ofMeasure hs μ)

/-- A vector `(μᵏ)ₖ` of probability measures, one per frequency class. -/
structure ProbVec where
  /-- The measure of class `k`. -/
  μ : Idx P.d → Measure Circ
  isProb : ∀ k, IsProbabilityMeasure (μ k)

attribute [instance] ProbVec.isProb

/-- A vector of probability measures as an element of `H^s_d`, `s < -1/2`. -/
def ProbVec.toHd {s : ℝ} (hs : s < -1 / 2) (p : ProbVec P) : Hd P :=
  WithLp.toLp 2 fun k =>
    ofMem (fun n => (Real.sqrt (P.lam k) : ℂ) *
      (((freq n ^ s : ℝ) : ℂ) * measCoeff (p.μ k) n))
      ((memℓp_ofMeasure hs (p.μ k)).const_smul (Real.sqrt (P.lam k) : ℂ))

variable (δ : ℝ) (w : ℕ → Idx P.d) (N : ℕ)

/-- The drift of rotator `j` in the configuration `x` of lifted angles:
`δ ω(w j) - (K/N) ∑_l sin(x_j - x_l)`. -/
def drift (x : Fin N → ℝ) (j : Fin N) : ℝ :=
  δ * P.ω (w j) - P.K / N * ∑ l, Real.sin (x j - x l)

def IsPathSolution (b : Fin N → ℝ≥0 → ℝ) (x0 : Fin N → ℝ) (φ : ℝ≥0 → Fin N → ℝ) : Prop :=
  Continuous φ ∧ ∀ (t : ℝ≥0) (j : Fin N),
    φ t j = x0 j + (∫ s in (0 : ℝ)..t, drift P δ w N (φ s.toNNReal) j) + b j t

structure ParticleSystem {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] where
  /-- The Brownian motions driving the rotators. -/
  B : Fin N → ℝ≥0 → Ω → ℝ
  /-- The real lifts of the angles. -/
  φ : ℝ≥0 → Ω → Fin N → ℝ
  /-- Each `B j` is a real Brownian motion. -/
  brownian : ∀ j, IsBrownianReal (B j) μ
  /-- The Brownian motions are independent. -/
  iIndep_B : iIndepFun (fun (j : Fin N) (ω : Ω) (t : ℝ≥0) => B j t ω) μ
  /-- Each `B j t` is a random variable. -/
  measurable_B : ∀ j t, Measurable (B j t)
  /-- Each `φ t` is a random variable. -/
  measurable_φ : ∀ t, Measurable (φ t)
  /-- Every path of `φ` is continuous (continuous adapted process, K–S Def. 5.2.1; `φ` is
  only required to solve the integral equation almost surely). -/
  continuous_φ : ∀ ω, Continuous fun t => φ t ω
  /-- The initial angles are independent of the noise. -/
  indep_init : IndepFun (φ 0) (fun (ω : Ω) (j : Fin N) (t : ℝ≥0) => B j t ω) μ
  /-- Almost every path solves the integral equation. -/
  solves : ∀ᵐ ω ∂μ,
    IsPathSolution P δ w N (fun j t => B j t ω) (φ 0 ω) (fun t => φ t ω)

/-- The empirical measure of class `k` of the configuration `φ` of lifted angles:
`(Nᵏ)⁻¹ ∑_{j < N, w j = k} δ_{φ_j mod 2π}`. -/
def empirical (φ : Fin N → ℝ) (k : Idx P.d) : Measure Circ :=
  ((classCount P w N k : ℝ≥0∞))⁻¹ •
    ∑ j ∈ Finset.univ.filter (fun j : Fin N => w j = k), Measure.dirac ((φ j : ℝ) : Circ)

/-- The number of `j : Fin N` of class `k` is `classCount`. -/
lemma card_filter_fin_eq_classCount (k : Idx P.d) :
    (Finset.univ.filter (fun j : Fin N => w j = k)).card = classCount P w N k := by
  rw [Finset.card_filter, classCount, Finset.card_filter]
  exact Fin.sum_univ_eq_sum_range (fun i => if w i = k then 1 else 0) N

/-- The empirical measure of a class with at least one member is a probability measure. -/
lemma isProbabilityMeasure_empirical (φ : Fin N → ℝ) (k : Idx P.d)
    (hk : 0 < classCount P w N k) : IsProbabilityMeasure (empirical P w N φ k) := by
  refine ⟨?_⟩
  have hsum : ∀ T : Finset (Fin N), (∑ j ∈ T, Measure.dirac ((φ j : ℝ) : Circ)) univ = T.card := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | insert a T ha ih => simp [Finset.sum_insert ha, ih, Finset.card_insert_of_notMem ha, add_comm]
  rw [empirical, smul_apply, hsum, card_filter_fin_eq_classCount]
  have h0 : ((classCount P w N k : ℝ≥0∞)) ≠ 0 := by exact_mod_cast hk.ne'
  rw [smul_eq_mul]
  exact ENNReal.inv_mul_cancel h0 (ENNReal.natCast_ne_top _)

variable {P w N}

/-- The vector of empirical measures of the configuration `x`, when all classes are nonempty. -/
def empiricalVec (x : Fin N → ℝ) (h : ∀ k, 0 < classCount P w N k) : ProbVec P where
  μ k := empirical P w N x k
  isProb k := isProbabilityMeasure_empirical P w N x k (h k)

/-- The level `-1` is below the threshold `-1/2`. -/
lemma neg_one_lt : (-1 : ℝ) < -1 / 2 := by norm_num


variable {δ : ℝ} {w : ℕ → Idx P.d} {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ]

open Classical in
/-- `μ_{N,s}(ω) ∈ H^{-1}_d` (`0` if some class is empty, which never happens for large `N`). -/
def muN (S : ParticleSystem P δ w N μ) (s : ℝ) (ω : Ω) : Hd P :=
  if h : ∀ k, 0 < classCount P w N k then
    (empiricalVec (P := P) (w := w) (N := N) (S.φ s.toNNReal ω) h).toHd P neg_one_lt else 0

end ParticlesAndMeasures

open scoped NNReal ENNReal

/-- Luçon–Poquet, Theorem 2.3. On the local synchronized branch, the empirical
profile of the finite particle system follows a traveling wave on the square-root
time scale, uniformly after a logarithmic initial time. -/
def TravelingWaveLimit.{u} (P : Params) : Prop :=
    ∃ η : ℝ, 0 < η ∧ ∃ r : ℝ → ℝ, ∃ A C : ℝ, 0 ≤ A ∧ 0 ≤ C ∧
    ∀ δ : ℝ, |δ| ≤ η →
      0 < r δ ∧ r δ = Ψδ P δ (2 * P.K * r δ) ∧ |r δ - r 0| ≤ A * δ ^ 2 ∧
      ∃ b : (Idx P.d → ℝ) →ₗ[ℝ] ℝ,
      (∀ ξ, ∑ k, ξ k = 0 →
        |b ξ - δ * ∑ k, ξ k * P.ω k| ≤ C * δ ^ 2 * ∑ k, |ξ k|) ∧
      ∃ C0 : ℝ, 0 ≤ C0 ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ p0 : Hd P, ∃ θ0 : ℝ, ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (w : ℕ → Idx P.d), Admissible P w → ∀ tf : ℝ, 0 ≤ tf →
      ∀ (sys : ∀ N, ParticleSystem P δ w N μ),
        (∃ ψ, ‖p0 - LPprofile P δ (r δ) ψ‖ ≤ ε₀) →
        (∀ ε > 0, Tendsto (fun N => μ.real {ω | ε ≤ ‖muN (sys N) 0 ω - p0‖}) atTop (𝓝 0)) →
        ∀ ε > 0, Tendsto (fun N : ℕ => μ.real {ω | ENNReal.ofReal ε ≤
          ⨆ t : Icc (C0 * (N : ℝ) ^ (-1 / 2 : ℝ) * Real.log N) tf,
            ENNReal.ofReal ‖muN (sys N) (Real.sqrt N * (t : ℝ)) ω -
              LPprofile P δ (r δ) (θ0 + b (xi P w N) * (t : ℝ))‖}) atTop (𝓝 0)

/-- Luçon–Poquet Theorem 2.3 for positive weights in every indexed class. -/
theorem theorem_2_3.{u} (P : Params) (hK : 1 < P.K) : TravelingWaveLimit.{u} P := by
  sorry

end KuramotoLP
