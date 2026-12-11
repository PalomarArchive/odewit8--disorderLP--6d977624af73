module

public import KuramotoLean.ItoInterface
public import KuramotoLean.Linear
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-!
# The pathwise weak formulation (block D3)

Luçon–Poquet, arXiv:1505.00497, Prop. 3.1 (`prop:SPDE_weak`), `eq:D`, `eq:R`, `eq:ZNF`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set intervalIntegral Real
open scoped ENNReal NNReal

namespace Kuramoto
namespace Weak

variable (P : Params) (δ : ℝ) (w : ℕ → Idx P.d) (N : ℕ)

/-- The rotators of class `k`. -/
def cls (k : Idx P.d) : Finset (Fin N) := Finset.univ.filter (fun j : Fin N => w j = k)

/-- Class empirical pairing `⟨μᵏ, g⟩ = (1/Nᵏ) ∑_{j ∈ class k} g(x_j)`. -/
def muK (y : Fin N → ℝ) (k : Idx P.d) (g : ℝ → ℝ) : ℝ :=
  (classCount P w N k : ℝ)⁻¹ * ∑ j ∈ cls P w N k, g (y j)

/-- `⟨qᵏ, g⟩ = ∫₀^{2π} qᵏ g`. -/
def qK (qv : Idx P.d → ℝ → ℝ) (k : Idx P.d) (g : ℝ → ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(2 * π), qv k θ * g θ

/-- `⟨νᵏ, g⟩ = ⟨μᵏ, g⟩ - ⟨qᵏ, g⟩`, [LP, `eq:nut`]. -/
def nuK (y : Fin N → ℝ) (qv : Idx P.d → ℝ → ℝ) (k : Idx P.d) (g : ℝ → ℝ) : ℝ :=
  muK P w N y k g - qK P qv k g

/-- `⟨μ, f⟩_d = ∑ₖ λᵏ (1/Nᵏ) ∑_{j ∈ class k} fᵏ(x_j)`. -/
def muPair (y : Fin N → ℝ) (f : Idx P.d → ℝ → ℝ) : ℝ := ∑ k, P.lam k * muK P w N y k (f k)

/-- `⟨q, f⟩_d = ∑ₖ λᵏ ∫ qᵏ fᵏ`. -/
def qPair (qv f : Idx P.d → ℝ → ℝ) : ℝ := ∑ k, P.lam k * qK P qv k (f k)

/-- `⟨ν, f⟩_d = ⟨μ, f⟩_d - ⟨q, f⟩_d`. -/
def nuPair (y : Fin N → ℝ) (qv f : Idx P.d → ℝ → ℝ) : ℝ := ∑ k, P.lam k * nuK P w N y qv k (f k)

lemma nuPair_eq (y : Fin N → ℝ) (qv f : Idx P.d → ℝ → ℝ) :
    nuPair P w N y qv f = muPair P w N y f - qPair P qv f := by
  unfold nuPair muPair qPair nuK
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- The empirical convolution `(J∗μᵏ)(θ) = (1/Nᵏ) ∑_{l ∈ class k} J(θ - x_l)`. -/
def Jmu (y : Fin N → ℝ) (k : Idx P.d) (θ : ℝ) : ℝ :=
  (classCount P w N k : ℝ)⁻¹ * ∑ l ∈ cls P w N k, Jker P.K (θ - y l)

/-- **Step 1** [LP, proof of Prop. 3.1, first display]: the drift regrouped by classes,
`drift_j = δ ω^{w j} + ∑ₖ λ_Nᵏ (J∗μᵏ)(x_j)`. -/
theorem drift_regroup (hpos : ∀ k, 0 < classCount P w N k) (y : Fin N → ℝ) (j : Fin N) :
    drift P δ w N y j = δ * P.ω (w j) + ∑ k, propN P w N k * Jmu P w N y k (y j) := by
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast (Fin.pos j).ne'
  have h1 : ∀ k, propN P w N k * Jmu P w N y k (y j) =
      (N : ℝ)⁻¹ * ∑ l ∈ cls P w N k, Jker P.K (y j - y l) := by
    intro k
    have hk : (classCount P w N k : ℝ) ≠ 0 := by exact_mod_cast (hpos k).ne'
    unfold propN Jmu
    field_simp
  simp_rw [h1]
  rw [← Finset.mul_sum]
  have hc := Ito.classSum_eq (P := P) (w := w) (N := N) (fun _ l => Jker P.K (y j - y l))
  simp only [cls]
  rw [hc]
  unfold drift Jker
  have : ∑ l : Fin N, -P.K * Real.sin (y j - y l) = -P.K * ∑ l : Fin N, Real.sin (y j - y l) :=
    (Finset.mul_sum _ _ _).symm
  rw [this]
  field_simp
  ring


/-! ## The fluctuation convolution and the terms `D_N`, `R_N` -/

/-- `(J∗ν^l)(θ) = (J∗μ^l)(θ) - (J∗q^l)(θ)`. -/
def Jnu (y : Fin N → ℝ) (qv : Idx P.d → ℝ → ℝ) (l : Idx P.d) (θ : ℝ) : ℝ :=
  Jmu P w N y l θ - Jc P.K (qv l) θ

/-- `∑ₗ (λ_N^l - λ^l) J∗q^l`, the common factor of `D_N` and `R_N` [LP, `eq:D`, `eq:R`]. -/
def Aq (qv : Idx P.d → ℝ → ℝ) (θ : ℝ) : ℝ :=
  ∑ l, (propN P w N l - P.lam l) * Jc P.K (qv l) θ

/-- `∑ₗ λ_N^l J∗ν^l`. -/
def Gnu (y : Fin N → ℝ) (qv : Idx P.d → ℝ → ℝ) (θ : ℝ) : ℝ :=
  ∑ l, propN P w N l * Jnu P w N y qv l θ

/-- `∑ₗ (λ_N^l - λ^l) J∗ν^l`. -/
def Hnu (y : Fin N → ℝ) (qv : Idx P.d → ℝ → ℝ) (θ : ℝ) : ℝ :=
  ∑ l, (propN P w N l - P.lam l) * Jnu P w N y qv l θ

/-- `⟨D_N, F⟩_d := ∑ₖ λᵏ ∫ qᵏ (∑ₗ (λ_N^l - λ^l) J∗q^l) ∂_θ Fᵏ`: [LP, `eq:D`], after integrating
by parts (`D_N = -∂_θ(q ∑ (λ_N - λ) J∗q)`). -/
def Dpair (qv f : Idx P.d → ℝ → ℝ) : ℝ :=
  ∑ k, P.lam k * qK P qv k (fun θ => Aq P w N qv θ * _root_.deriv (f k) θ)

/-- `⟨R_N(ν), ∂_θ F⟩_d` [LP, `eq:R`]: the three terms
`(∑ (λ_N-λ) J∗q) ν`, `q ∑ (λ_N-λ) J∗ν`, `(∑ λ_N J∗ν) ν`, each paired against `∂_θ Fᵏ`. -/
def Rpair (y : Fin N → ℝ) (qv f : Idx P.d → ℝ → ℝ) : ℝ :=
  ∑ k, P.lam k *
    (nuK P w N y qv k (fun θ => Aq P w N qv θ * _root_.deriv (f k) θ)
      + qK P qv k (fun θ => Hnu P w N y qv θ * _root_.deriv (f k) θ)
      + nuK P w N y qv k (fun θ => Gnu P w N y qv θ * _root_.deriv (f k) θ))

/-! ## Continuity -/

lemma continuous_Jmu (y : Fin N → ℝ) (k : Idx P.d) : Continuous (Jmu P w N y k) := by
  unfold Jmu Jker
  fun_prop

lemma continuous_Jc {v : ℝ → ℝ} (hv : Continuous v) : Continuous (Jc P.K v) := by
  have : Jc P.K v = fun θ => -P.K * (sin θ * (∫ t in (0 : ℝ)..(2 * π), cos t * v t)
      - cos θ * (∫ t in (0 : ℝ)..(2 * π), sin t * v t)) := funext (Jc_eq P.K hv)
  rw [this]; fun_prop

variable {P w N}

lemma continuous_Jnu (y : Fin N → ℝ) {qv : Idx P.d → ℝ → ℝ} (hq : ∀ k, Continuous (qv k))
    (l : Idx P.d) : Continuous (Jnu P w N y qv l) :=
  (continuous_Jmu P w N y l).sub (continuous_Jc P (hq l))

lemma continuous_Aq {qv : Idx P.d → ℝ → ℝ} (hq : ∀ k, Continuous (qv k)) :
    Continuous (Aq P w N qv) := by
  unfold Aq
  exact continuous_finsetSum _ fun l _ => continuous_const.mul (continuous_Jc P (hq l))

lemma continuous_Gnu (y : Fin N → ℝ) {qv : Idx P.d → ℝ → ℝ} (hq : ∀ k, Continuous (qv k)) :
    Continuous (Gnu P w N y qv) := by
  unfold Gnu
  exact continuous_finsetSum _ fun l _ => continuous_const.mul (continuous_Jnu y hq l)

lemma continuous_Hnu (y : Fin N → ℝ) {qv : Idx P.d → ℝ → ℝ} (hq : ∀ k, Continuous (qv k)) :
    Continuous (Hnu P w N y qv) := by
  unfold Hnu
  exact continuous_finsetSum _ fun l _ => continuous_const.mul (continuous_Jnu y hq l)


/-! ## Stationarity of `q` against a test function -/

/-- The stationarity hypothesis on `q`, in flux form (`q_flux`):
`½ (qᵏ)' = qᵏ (δωᵏ + J∗q) + cᵏ` with `cᵏ` constant. -/
def Stationary (δ : ℝ) (qv : Idx P.d → ℝ → ℝ) : Prop :=
  ∀ k, ∃ c : ℝ, ∀ θ, (1 / 2 : ℝ) * _root_.deriv (qv k) θ =
    qv k θ * (δ * P.ω k + Jstar P qv θ) + c

/-- [LP, `eq:using_qi_stat`]: `⟨qᵏ, ½ f'' + (δωᵏ + J∗q) f'⟩ = 0` for a stationary `q`. -/
theorem qK_stationary {δ : ℝ} {qv : Idx P.d → ℝ → ℝ} (hq : ∀ k, Smooth2 (qv k))
    (hst : Stationary δ qv) {f : ℝ → ℝ} (hf : Smooth2 f) (k : Idx P.d) :
    qK P qv k (fun θ => (1 / 2 : ℝ) * _root_.deriv (_root_.deriv f) θ +
      (δ * P.ω k + Jstar P qv θ) * _root_.deriv f θ) = 0 := by
  obtain ⟨c, hc⟩ := hst k
  have hJ : Continuous (Jstar P qv) := (Jstar_contDiff P (fun k => (hq k).cont)).continuous
  have hI := ibp hf.d_cd1 (hq k).cd1 hf.d_per (hq k).per
  have hdf : Continuous (_root_.deriv f) := hf.d_cont
  have hddf : Continuous (_root_.deriv (_root_.deriv f)) := hf.dd_cont
  have hqc : Continuous (qv k) := (hq k).cont
  have hdq : Continuous (_root_.deriv (qv k)) := (hq k).d_cont
  have h1 : ∀ θ, qv k θ * ((1 / 2 : ℝ) * _root_.deriv (_root_.deriv f) θ +
      (δ * P.ω k + Jstar P qv θ) * _root_.deriv f θ) =
      (1 / 2 : ℝ) * (_root_.deriv (_root_.deriv f) θ * qv k θ) +
        ((1 / 2 : ℝ) * (_root_.deriv f θ * _root_.deriv (qv k) θ) - c * _root_.deriv f θ) := by
    intro θ
    have := hc θ
    linear_combination (-_root_.deriv f θ) * this
  have hint : ∫ θ in (0 : ℝ)..(2 * π), _root_.deriv f θ = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := f) (fun x _ =>
      (cd_diff (n := 1) (by simpa using hf.cd) x).hasDerivAt) (hdf.intervalIntegrable _ _)]
    have := hf.per 0
    simp only [zero_add] at this
    rw [this]; ring
  unfold qK
  simp_rw [h1]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, hI, hint]
  · ring
  · exact (hdf.mul hdq |>.const_mul _).intervalIntegrable _ _
  · exact (hdf.const_mul _).intervalIntegrable _ _
  · exact (hddf.mul hqc |>.const_mul _).intervalIntegrable _ _
  · exact ((hdf.mul hdq |>.const_mul _).sub (hdf.const_mul _)).intervalIntegrable _ _


/-! ## Linearity of the pairings -/

lemma muK_add (y : Fin N → ℝ) (k : Idx P.d) (g₁ g₂ : ℝ → ℝ) :
    muK P w N y k (fun θ => g₁ θ + g₂ θ) = muK P w N y k g₁ + muK P w N y k g₂ := by
  simp [muK, Finset.sum_add_distrib, mul_add]

lemma muK_sub (y : Fin N → ℝ) (k : Idx P.d) (g₁ g₂ : ℝ → ℝ) :
    muK P w N y k (fun θ => g₁ θ - g₂ θ) = muK P w N y k g₁ - muK P w N y k g₂ := by
  simp [muK, Finset.sum_sub_distrib, mul_sub]

lemma qK_add {qv : Idx P.d → ℝ → ℝ} {k : Idx P.d} (hq : Continuous (qv k)) {g₁ g₂ : ℝ → ℝ}
    (h₁ : Continuous g₁) (h₂ : Continuous g₂) :
    qK P qv k (fun θ => g₁ θ + g₂ θ) = qK P qv k g₁ + qK P qv k g₂ := by
  unfold qK
  simp_rw [mul_add]
  exact intervalIntegral.integral_add ((hq.mul h₁).intervalIntegrable _ _)
    ((hq.mul h₂).intervalIntegrable _ _)

lemma qK_sub {qv : Idx P.d → ℝ → ℝ} {k : Idx P.d} (hq : Continuous (qv k)) {g₁ g₂ : ℝ → ℝ}
    (h₁ : Continuous g₁) (h₂ : Continuous g₂) :
    qK P qv k (fun θ => g₁ θ - g₂ θ) = qK P qv k g₁ - qK P qv k g₂ := by
  unfold qK
  simp_rw [mul_sub]
  exact intervalIntegral.integral_sub ((hq.mul h₁).intervalIntegrable _ _)
    ((hq.mul h₂).intervalIntegrable _ _)

lemma nuK_add (y : Fin N → ℝ) {qv : Idx P.d → ℝ → ℝ} {k : Idx P.d} (hq : Continuous (qv k))
    {g₁ g₂ : ℝ → ℝ} (h₁ : Continuous g₁) (h₂ : Continuous g₂) :
    nuK P w N y qv k (fun θ => g₁ θ + g₂ θ) = nuK P w N y qv k g₁ + nuK P w N y qv k g₂ := by
  unfold nuK
  rw [muK_add, qK_add hq h₁ h₂]; ring

lemma nuK_sub (y : Fin N → ℝ) {qv : Idx P.d → ℝ → ℝ} {k : Idx P.d} (hq : Continuous (qv k))
    {g₁ g₂ : ℝ → ℝ} (h₁ : Continuous g₁) (h₂ : Continuous g₂) :
    nuK P w N y qv k (fun θ => g₁ θ - g₂ θ) = nuK P w N y qv k g₁ - nuK P w N y qv k g₂ := by
  unfold nuK
  rw [muK_sub, qK_sub hq h₁ h₂]; ring

/-! ## The antisymmetry step [LP, `aux:SPDE_weak1`] -/

lemma Jker_swap (K x θ : ℝ) : Jker K (θ - x) = -Jker K (x - θ) := by
  unfold Jker
  rw [show x - θ = -(θ - x) by ring, Real.sin_neg]; ring

/-- `∫ g(θ) J(θ - x) dθ = -(J∗g)(x)`. -/
lemma integral_mul_Jker (K : ℝ) (g : ℝ → ℝ) (x : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * π), g θ * Jker K (θ - x) = -Jc K g x := by
  unfold Jc
  rw [← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  simp only [Jker_swap K x θ]; ring

/-- `⟨g, J∗ν^l⟩ = -⟨ν^l, J∗g⟩` (the antisymmetry of `J`). -/
lemma integral_mul_Jnu (y : Fin N → ℝ) {qv : Idx P.d → ℝ → ℝ} (l : Idx P.d)
    (hq : Continuous (qv l)) {g : ℝ → ℝ} (hg : Continuous g) :
    ∫ θ in (0 : ℝ)..(2 * π), g θ * Jnu P w N y qv l θ = -nuK P w N y qv l (Jc P.K g) := by
  have hJg := continuous_Jc P hg
  have hJq := continuous_Jc P hq
  have e1 : ∫ θ in (0 : ℝ)..(2 * π), g θ * Jmu P w N y l θ = -muK P w N y l (Jc P.K g) := by
    have hpt : ∀ θ, g θ * Jmu P w N y l θ = ∑ j ∈ cls P w N l,
        (classCount P w N l : ℝ)⁻¹ * (g θ * Jker P.K (θ - y j)) := by
      intro θ
      unfold Jmu
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    simp_rw [hpt]
    rw [intervalIntegral.integral_finsetSum]
    · simp_rw [intervalIntegral.integral_const_mul, integral_mul_Jker]
      unfold muK
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    · intro j _
      exact (continuous_const.mul (hg.mul (by unfold Jker; fun_prop))).intervalIntegrable _ _
  have e2 : ∫ θ in (0 : ℝ)..(2 * π), g θ * Jc P.K (qv l) θ = -qK P qv l (Jc P.K g) := by
    have := Jc_antisymm P.K hg hq
    unfold qK
    simp_rw [mul_comm (qv l _)]
    linarith
  unfold nuK
  unfold Jnu
  simp_rw [mul_sub]
  have i1 : IntervalIntegrable (fun θ => g θ * Jmu P w N y l θ) volume 0 (2 * π) :=
    (hg.mul (continuous_Jmu P w N y l)).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun θ => g θ * Jc P.K (qv l) θ) volume 0 (2 * π) :=
    (hg.mul hJq).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub i1 i2, e1, e2]
  ring


/-- The combined function `g = ∑ᵢ λⁱ qⁱ (fⁱ)'` appearing in `L*`. -/
def gfun (P : Params) (qv f : Idx P.d → ℝ → ℝ) (t : ℝ) : ℝ := ∑ i, P.lam i * (qv i t * _root_.deriv (f i) t)

lemma continuous_gfun {qv f : Idx P.d → ℝ → ℝ} (hq : ∀ k, Continuous (qv k))
    (hf : ∀ k, Continuous (_root_.deriv (f k))) : Continuous (gfun P qv f) := by
  unfold gfun
  exact continuous_finsetSum _ fun i _ => continuous_const.mul ((hq i).mul (hf i))

/-- `Φ = ∑ₗ λˡ J∗νˡ`. -/
def Phi (P : Params) (w : ℕ → Idx P.d) (N : ℕ) (y : Fin N → ℝ) (qv : Idx P.d → ℝ → ℝ) (θ : ℝ) : ℝ :=
  ∑ l, P.lam l * Jnu P w N y qv l θ

lemma continuous_Phi (y : Fin N → ℝ) {qv : Idx P.d → ℝ → ℝ} (hq : ∀ k, Continuous (qv k)) :
    Continuous (Phi P w N y qv) := by
  unfold Phi
  exact continuous_finsetSum _ fun l _ => continuous_const.mul (continuous_Jnu y hq l)

lemma anti (y : Fin N → ℝ) {qv f : Idx P.d → ℝ → ℝ} (hq : ∀ k, Continuous (qv k))
    (hf : ∀ k, Continuous (_root_.deriv (f k))) :
    ∑ k, P.lam k * (nuK P w N y qv k (Jc P.K (gfun P qv f)) +
      qK P qv k (fun θ => Phi P w N y qv θ * _root_.deriv (f k) θ)) = 0 := by
  have hg := continuous_gfun hq hf
  have hΦ := continuous_Phi (w := w) y hq
  have S2 : ∑ k, P.lam k * qK P qv k (fun θ => Phi P w N y qv θ * _root_.deriv (f k) θ) =
      ∫ θ in (0 : ℝ)..(2 * π), gfun P qv f θ * Phi P w N y qv θ := by
    unfold qK gfun
    simp_rw [← intervalIntegral.integral_const_mul]
    rw [← intervalIntegral.integral_finsetSum]
    · refine intervalIntegral.integral_congr fun θ _ => ?_
      simp only [Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => by ring
    · intro k _
      exact (continuous_const.mul ((hq k).mul (hΦ.mul (hf k)))).intervalIntegrable _ _
  have S3 : ∫ θ in (0 : ℝ)..(2 * π), gfun P qv f θ * Phi P w N y qv θ =
      ∑ l, P.lam l * (-nuK P w N y qv l (Jc P.K (gfun P qv f))) := by
    unfold Phi
    simp_rw [Finset.mul_sum]
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun l _ => ?_
      rw [← integral_mul_Jnu y l (hq l) hg, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun θ _ => by ring
    · intro l _
      exact (hg.mul (continuous_const.mul (continuous_Jnu y hq l))).intervalIntegrable _ _
  simp_rw [mul_add, Finset.sum_add_distrib]
  rw [S2, S3]
  simp [Finset.sum_neg_distrib]

/-! ## The pointwise algebraic identity -/

lemma sum_propN_Jmu (y : Fin N → ℝ) (qv : Idx P.d → ℝ → ℝ) (θ : ℝ) :
    ∑ l, propN P w N l * Jmu P w N y l θ =
      Jstar P qv θ + Aq P w N qv θ + Gnu P w N y qv θ := by
  unfold Jstar Aq Gnu Jnu
  have h2 : ∑ l, propN P w N l * Jmu P w N y l θ =
      ∑ l, ((P.lam l * Jc P.K (qv l) θ + (propN P w N l - P.lam l) * Jc P.K (qv l) θ) +
        propN P w N l * (Jmu P w N y l θ - Jc P.K (qv l) θ)) :=
    Finset.sum_congr rfl fun l _ => by ring
  rw [h2, Finset.sum_add_distrib, Finset.sum_add_distrib]

variable {δ : ℝ}

/-- Per-class form of the pointwise identity. -/
lemma key_class (y : Fin N → ℝ) {qv f T : Idx P.d → ℝ → ℝ} (hq : ∀ k, Smooth2 (qv k))
    (hst : Stationary δ qv) (hf : ∀ k, Smooth2 (f k)) (hT : ∀ k, Continuous (T k))
    (k : Idx P.d) :
    muK P w N y k (fun θ => T k θ + (1 / 2 : ℝ) * _root_.deriv (_root_.deriv (f k)) θ +
        (δ * P.ω k + ∑ l, propN P w N l * Jmu P w N y l θ) * _root_.deriv (f k) θ) =
      nuK P w N y qv k (fun θ => T k θ + Ladj P δ qv f k θ) + qK P qv k (T k)
      + qK P qv k (fun θ => Aq P w N qv θ * _root_.deriv (f k) θ)
      + (nuK P w N y qv k (fun θ => Aq P w N qv θ * _root_.deriv (f k) θ)
        + qK P qv k (fun θ => Hnu P w N y qv θ * _root_.deriv (f k) θ)
        + nuK P w N y qv k (fun θ => Gnu P w N y qv θ * _root_.deriv (f k) θ))
      + (nuK P w N y qv k (Jc P.K (gfun P qv f)) +
        qK P qv k (fun θ => Phi P w N y qv θ * _root_.deriv (f k) θ)) := by
  have hqc : ∀ k, Continuous (qv k) := fun k => (hq k).cont
  have hdf : Continuous (_root_.deriv (f k)) := (hf k).d_cont
  have hddf : Continuous (_root_.deriv (_root_.deriv (f k))) := (hf k).dd_cont
  have hJ : Continuous (Jstar P qv) := (Jstar_contDiff P hqc).continuous
  have hA := continuous_Aq (w := w) (N := N) hqc
  have hG := continuous_Gnu (w := w) y hqc
  have hH := continuous_Hnu (w := w) y hqc
  have hΦ := continuous_Phi (w := w) y hqc
  have hJg := continuous_Jc P (continuous_gfun hqc fun k => (hf k).d_cont)
  set b : ℝ → ℝ := fun θ => (1 / 2 : ℝ) * _root_.deriv (_root_.deriv (f k)) θ +
      (δ * P.ω k + Jstar P qv θ) * _root_.deriv (f k) θ with hb
  have hbc : Continuous b := by
    simp only [hb]; fun_prop
  have he : (fun θ => T k θ + (1 / 2 : ℝ) * _root_.deriv (_root_.deriv (f k)) θ +
        (δ * P.ω k + ∑ l, propN P w N l * Jmu P w N y l θ) * _root_.deriv (f k) θ) =
      fun θ => ((T k θ + b θ) + Aq P w N qv θ * _root_.deriv (f k) θ) +
        Gnu P w N y qv θ * _root_.deriv (f k) θ := by
    funext θ
    simp only [hb, sum_propN_Jmu y qv θ]; ring
  have hGH : (fun θ => Gnu P w N y qv θ * _root_.deriv (f k) θ) =
      fun θ => Hnu P w N y qv θ * _root_.deriv (f k) θ +
        Phi P w N y qv θ * _root_.deriv (f k) θ := by
    funext θ
    unfold Gnu Hnu Phi
    rw [← add_mul, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun l _ => by ring
  have hL : (fun θ => T k θ + Ladj P δ qv f k θ) =
      fun θ => T k θ + (b θ - Jc P.K (gfun P qv f) θ) := by
    funext θ; simp only [Ladj, hb]; rfl
  have hqb : qK P qv k b = 0 := qK_stationary hq hst (hf k) k
  have mu : ∀ g, muK P w N y k g = nuK P w N y qv k g + qK P qv k g := fun g => by
    unfold nuK; ring
  have hq2 : qK P qv k (fun θ => Gnu P w N y qv θ * _root_.deriv (f k) θ) =
      qK P qv k (fun θ => Hnu P w N y qv θ * _root_.deriv (f k) θ) +
        qK P qv k (fun θ => Phi P w N y qv θ * _root_.deriv (f k) θ) := by
    rw [hGH]; exact qK_add (hqc k) (hH.mul hdf) (hΦ.mul hdf)
  have mub := mu b
  have muA := mu (fun θ => Aq P w N qv θ * _root_.deriv (f k) θ)
  have muG := mu (fun θ => Gnu P w N y qv θ * _root_.deriv (f k) θ)
  have muT := mu (T k)
  rw [he, muK_add, muK_add, muK_add, hL, nuK_add y (hqc k) (hT k)
      (g₂ := fun θ => b θ - Jc P.K (gfun P qv f) θ) (hbc.sub hJg),
    nuK_sub y (hqc k) (g₁ := b) (g₂ := Jc P.K (gfun P qv f)) hbc hJg]
  linarith


/-! ## Time derivative of the `q`-pairing -/

lemma hasDerivAt_qK_time {G : ℝ → ℝ → ℝ} (hG : ContDiff ℝ 2 (Function.uncurry G))
    {q : ℝ → ℝ} (hq : ContDiff ℝ 1 q) (s₀ : ℝ) :
    HasDerivAt (fun s => ∫ θ in (0 : ℝ)..(2 * π), q θ * G s θ)
      (∫ θ in (0 : ℝ)..(2 * π), q θ * Ito.dt G s₀ θ) s₀ := by
  have hf : ContDiffOn ℝ 1 (Function.uncurry fun s θ => q θ * G s θ)
      (Set.univ ×ˢ Set.uIcc (0 : ℝ) (2 * π)) := by
    refine ContDiff.contDiffOn ?_
    exact (hq.comp contDiff_snd).mul (hG.of_le (by norm_num))
  have h := (intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
    (f := fun s θ => q θ * G s θ) (x₀ := s₀) (u := Set.univ) Filter.univ_mem hf).hasDerivAt
  convert h using 1
  have hfd : ∀ θ, fderiv ℝ (fun s => q θ * G s θ) s₀ =
      (1 : ℝ →L[ℝ] ℝ).smulRight (q θ * Ito.dt G s₀ θ) := fun θ =>
    (((Ito.hasDerivAt_g_t hG s₀ θ).const_mul (q θ)).hasFDerivAt).fderiv
  have hcont : Continuous fun θ => q θ * Ito.dt G s₀ θ :=
    hq.continuous.mul ((Ito.continuous_dt hG).comp (continuous_const.prodMk continuous_id))
  have hint : IntervalIntegrable (fun θ => fderiv ℝ (fun s => q θ * G s θ) s₀) volume 0 (2 * π) := by
    simp_rw [hfd]
    have hc : Continuous fun c : ℝ => (1 : ℝ →L[ℝ] ℝ).smulRight c := by
      have : (fun c : ℝ => (1 : ℝ →L[ℝ] ℝ).smulRight c) = fun c => c • (1 : ℝ →L[ℝ] ℝ) := by
        funext c; ext; simp
      rw [this]; fun_prop
    exact (hc.comp hcont).intervalIntegrable _ _
  rw [ContinuousLinearMap.intervalIntegral_apply hint]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  rw [hfd]; simp


lemma integral_qK_dt {G : ℝ → ℝ → ℝ} (hG : ContDiff ℝ 2 (Function.uncurry G))
    {q : ℝ → ℝ} (hq : ContDiff ℝ 1 q) (t : ℝ) :
    ∫ s in (0 : ℝ)..t, ∫ θ in (0 : ℝ)..(2 * π), q θ * Ito.dt G s θ =
      (∫ θ in (0 : ℝ)..(2 * π), q θ * G t θ) - ∫ θ in (0 : ℝ)..(2 * π), q θ * G 0 θ := by
  have hc : Continuous (Function.uncurry fun s θ => q θ * Ito.dt G s θ) := by
    have : Function.uncurry (fun s θ => q θ * Ito.dt G s θ) =
        fun p => q p.2 * Function.uncurry (Ito.dt G) p := rfl
    rw [this]
    exact (hq.continuous.comp continuous_snd).mul (Ito.continuous_dt hG)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s => ∫ θ in (0 : ℝ)..(2 * π), q θ * G s θ)
    (fun s _ => hasDerivAt_qK_time hG hq s)
    ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc 0 (2 * π)
      ).intervalIntegrable _ _)

/-- **Pointwise identity** [LP, proof of Prop. 3.1, from `eq:expand_mui` to
`eq:first_attempt_mild`]: expanding `⟨μ, T + ½ f'' + (δω + ∑ λ_N J∗μ) f'⟩` with `μ = q + ν`. -/
theorem key (y : Fin N → ℝ) {qv f T : Idx P.d → ℝ → ℝ} (hq : ∀ k, Smooth2 (qv k))
    (hst : Stationary δ qv) (hf : ∀ k, Smooth2 (f k)) (hT : ∀ k, Continuous (T k)) :
    muPair P w N y (fun k θ => T k θ + (1 / 2 : ℝ) * _root_.deriv (_root_.deriv (f k)) θ +
        (δ * P.ω k + ∑ l, propN P w N l * Jmu P w N y l θ) * _root_.deriv (f k) θ) =
      nuPair P w N y qv (fun k θ => T k θ + Ladj P δ qv f k θ) + qPair P qv T
        + Dpair P w N qv f + Rpair P w N y qv f := by
  have hA := anti (w := w) y (qv := qv) (f := f) (fun k => (hq k).cont) (fun k => (hf k).d_cont)
  have h : ∀ k, P.lam k * muK P w N y k (fun θ => T k θ +
        (1 / 2 : ℝ) * _root_.deriv (_root_.deriv (f k)) θ +
        (δ * P.ω k + ∑ l, propN P w N l * Jmu P w N y l θ) * _root_.deriv (f k) θ) =
      P.lam k * nuK P w N y qv k (fun θ => T k θ + Ladj P δ qv f k θ)
      + P.lam k * qK P qv k (T k)
      + P.lam k * qK P qv k (fun θ => Aq P w N qv θ * _root_.deriv (f k) θ)
      + P.lam k * (nuK P w N y qv k (fun θ => Aq P w N qv θ * _root_.deriv (f k) θ)
        + qK P qv k (fun θ => Hnu P w N y qv θ * _root_.deriv (f k) θ)
        + nuK P w N y qv k (fun θ => Gnu P w N y qv θ * _root_.deriv (f k) θ))
      + P.lam k * (nuK P w N y qv k (Jc P.K (gfun P qv f)) +
        qK P qv k (fun θ => Phi P w N y qv θ * _root_.deriv (f k) θ)) := by
    intro k
    rw [key_class y hq hst hf hT k]; ring
  unfold muPair
  rw [Finset.sum_congr rfl (fun k _ => h k)]
  simp only [Finset.sum_add_distrib]
  simp only [nuPair, qPair, Dpair, Rpair]
  linarith

/-! ## The main identity -/

lemma isTest_smooth2 {g : ℝ → ℝ → ℝ} (hg : Ito.IsTest g) (s : ℝ) : Smooth2 (g s) :=
  ⟨hg.1.comp (contDiff_const.prodMk contDiff_id), fun θ => hg.2.1 s θ⟩

lemma isTest_contDiff {g : ℝ → ℝ → ℝ} (hg : Ito.IsTest g) :
    ContDiff ℝ 2 (Function.uncurry g) := hg.1

/-- **Pathwise weak formulation** [LP, Prop. 3.1, `eq:SPDE_weak`], for a continuous path `x`.
For every admissible vector test function `F`,
`M^F_t = ⟨ν_t,F_t⟩ - ⟨ν_0,F_0⟩ - ∫₀ᵗ (⟨ν_s, ∂_sF_s + L*F_s⟩ + ⟨D_N,F_s⟩ + ⟨R_N(ν_s),∂_θF_s⟩) ds`,
with `ν_s = μ_s - q` (here `ψ = 0`, `q = qv` stationary) and `L*` the project's `Ladj`.
The mean-zero condition on `F` is not needed. -/
theorem weak_form (hpos : ∀ k, 0 < classCount P w N k) {qv : Idx P.d → ℝ → ℝ}
    (hq : ∀ k, Smooth2 (qv k)) (hst : Stationary δ qv)
    {x : ℝ≥0 → Fin N → ℝ} (hx : Continuous x) {F : ℝ → Idx P.d → ℝ → ℝ}
    (hF : Ito.IsTestVec F) (t : ℝ≥0) :
    Ito.martPath P δ w N F x t =
      nuPair P w N (x t) qv (F t) - nuPair P w N (x 0) qv (F 0)
      - ∫ s in (0 : ℝ)..(t : ℝ),
        (nuPair P w N (x s.toNNReal) qv
            (fun k θ => Ito.dt (fun s θ => F s k θ) s θ + Ladj P δ qv (F s) k θ)
          + Dpair P w N qv (F s) + Rpair P w N (x s.toNNReal) qv (F s)) := by
  have hFc : ∀ k, ContDiff ℝ 2 (Function.uncurry fun s θ => F s k θ) := fun k => (hF k).1
  have hdt : ∀ s k, Continuous (fun θ => Ito.dt (fun s θ => F s k θ) s θ) := fun s k =>
    (Ito.continuous_dt (hFc k)).comp (continuous_const.prodMk continuous_id)
  -- the empirical generator term
  set Ifun : ℝ → ℝ := fun s => ∑ k, P.lam k / classCount P w N k *
    ∑ j ∈ cls P w N k, Ito.genInt P δ w N (fun s θ => F s k θ) x j s with hIfun
  have hInt : ∀ k j, IntervalIntegrable (Ito.genInt P δ w N (fun s θ => F s k θ) x j) volume 0 t :=
    fun k j => (Ito.continuous_genInt (hFc k) hx j).intervalIntegrable _ _
  have hIc : Continuous Ifun := by
    simp only [hIfun]
    exact continuous_finsetSum _ fun k _ => continuous_const.mul
      (continuous_finsetSum _ fun j _ => Ito.continuous_genInt (hFc k) hx j)
  -- step 1
  have step1 : Ito.martPath P δ w N F x t =
      muPair P w N (x t) (F t) - muPair P w N (x 0) (F 0) - ∫ s in (0 : ℝ)..(t : ℝ), Ifun s := by
    have hsum : ∫ s in (0 : ℝ)..(t : ℝ), Ifun s = ∑ k, P.lam k / classCount P w N k *
        ∑ j ∈ cls P w N k, ∫ s in (0 : ℝ)..(t : ℝ),
          Ito.genInt P δ w N (fun s θ => F s k θ) x j s := by
      simp only [hIfun]
      rw [intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum]
        exact fun j _ => hInt k j
      · exact fun k _ => (continuous_const.mul
          (continuous_finsetSum _ fun j _ => Ito.continuous_genInt (hFc k) hx j)).intervalIntegrable _ _
    rw [hsum]
    unfold Ito.martPath muPair muK Ito.partMart
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [cls, Finset.sum_sub_distrib]
    rw [div_eq_mul_inv]
    ring
  -- step 2
  have step2 : ∀ s, Ifun s = muPair P w N (x s.toNNReal) (fun k θ =>
      Ito.dt (fun s θ => F s k θ) s θ + (1 / 2 : ℝ) * _root_.deriv (_root_.deriv (F s k)) θ +
        (δ * P.ω k + ∑ l, propN P w N l * Jmu P w N (x s.toNNReal) l θ) *
          _root_.deriv (F s k) θ) := by
    intro s
    simp only [hIfun, muPair, muK]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [div_eq_mul_inv, mul_assoc]
    congr 2
    refine Finset.sum_congr rfl fun j hj => ?_
    have hwj : w j = k := (Finset.mem_filter.mp hj).2
    unfold Ito.genInt
    rw [drift_regroup P δ w N hpos, hwj]
    simp only [Ito.dθ, Ito.dθθ]
  -- step 3: the pointwise identity at each time
  set Tq : ℝ → ℝ := fun s => qPair P qv (fun k θ => Ito.dt (fun s θ => F s k θ) s θ) with hTq
  have step3 : ∀ s, nuPair P w N (x s.toNNReal) qv
            (fun k θ => Ito.dt (fun s θ => F s k θ) s θ + Ladj P δ qv (F s) k θ)
          + Dpair P w N qv (F s) + Rpair P w N (x s.toNNReal) qv (F s) = Ifun s - Tq s := by
    intro s
    rw [step2 s, key (x s.toNNReal) hq hst (fun k => isTest_smooth2 (hF k) s) (hdt s)]
    simp only [hTq]
    ring
  have hTc : Continuous Tq := by
    simp only [hTq, qPair, qK]
    refine continuous_finsetSum _ fun k _ => continuous_const.mul ?_
    have hc : Continuous (Function.uncurry fun s θ =>
        qv k θ * Ito.dt (fun s θ => F s k θ) s θ) := by
      have : Function.uncurry (fun s θ => qv k θ * Ito.dt (fun s θ => F s k θ) s θ) =
          fun p => qv k p.2 * Function.uncurry (Ito.dt fun s θ => F s k θ) p := rfl
      rw [this]
      exact ((hq k).cont.comp continuous_snd).mul (Ito.continuous_dt (hFc k))
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc 0 (2 * π)
  have hTint : ∫ s in (0 : ℝ)..(t : ℝ), Tq s = qPair P qv (F t) - qPair P qv (F 0) := by
    simp only [hTq, qPair, qK]
    rw [intervalIntegral.integral_finsetSum]
    · rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [intervalIntegral.integral_const_mul,
        integral_qK_dt (hFc k) (hq k).cd1 (t : ℝ)]
      ring
    · intro k _
      have hc : Continuous (Function.uncurry fun s θ =>
          qv k θ * Ito.dt (fun s θ => F s k θ) s θ) := by
        have : Function.uncurry (fun s θ => qv k θ * Ito.dt (fun s θ => F s k θ) s θ) =
            fun p => qv k p.2 * Function.uncurry (Ito.dt fun s θ => F s k θ) p := rfl
        rw [this]
        exact ((hq k).cont.comp continuous_snd).mul (Ito.continuous_dt (hFc k))
      exact (continuous_const.mul
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc 0 (2 * π))
        ).intervalIntegrable _ _
  simp_rw [step3]
  rw [intervalIntegral.integral_sub (hIc.intervalIntegrable _ _) (hTc.intervalIntegrable _ _),
    hTint, step1, nuPair_eq, nuPair_eq]
  ring


/-! ## Mass zero, the corollary, and the explicit profile `qvec` -/

/-- `⟨ν^k, c⟩ = 0` for a constant `c`: `ν^k` has total mass zero (`⟨μ^k,1⟩ = 1 = ∫ q^k`). -/
theorem nuK_const (hpos : ∀ k, 0 < classCount P w N k) (y : Fin N → ℝ)
    {qv : Idx P.d → ℝ → ℝ} (hmass : ∀ k, ∫ θ in (0 : ℝ)..(2 * π), qv k θ = 1)
    (k : Idx P.d) (c : ℝ) : nuK P w N y qv k (fun _ => c) = 0 := by
  have hk : (classCount P w N k : ℝ) ≠ 0 := by exact_mod_cast (hpos k).ne'
  have hcard : (cls P w N k).card = classCount P w N k := by
    exact card_filter_fin_eq_classCount P w N k
  unfold nuK muK qK
  rw [Finset.sum_const, hcard, nsmul_eq_mul, intervalIntegral.integral_mul_const, hmass k]
  field_simp
  ring

theorem nuPair_const (hpos : ∀ k, 0 < classCount P w N k) (y : Fin N → ℝ)
    {qv : Idx P.d → ℝ → ℝ} (hmass : ∀ k, ∫ θ in (0 : ℝ)..(2 * π), qv k θ = 1)
    (c : Idx P.d → ℝ) : nuPair P w N y qv (fun k _ => c k) = 0 := by
  unfold nuPair
  exact Finset.sum_eq_zero fun k _ => by rw [nuK_const hpos y hmass k (c k)]; ring

/-- **Corollary** (what the mild formulation needs, with `F_s = e^{(t-s)L*}h`): if
`∂_sF_s + L*F_s` is constant in `θ` for each class, it is invisible against `ν` and
`M^F_t = ⟨ν_t,F_t⟩ - ⟨ν_0,F_0⟩ - ∫ ⟨D_N,F_s⟩ - ∫ ⟨R_N(ν_s),∂_θF_s⟩`. -/
theorem weak_form_of_eigen (hpos : ∀ k, 0 < classCount P w N k) {qv : Idx P.d → ℝ → ℝ}
    (hq : ∀ k, Smooth2 (qv k)) (hst : Stationary δ qv)
    (hmass : ∀ k, ∫ θ in (0 : ℝ)..(2 * π), qv k θ = 1)
    {x : ℝ≥0 → Fin N → ℝ} (hx : Continuous x) {F : ℝ → Idx P.d → ℝ → ℝ}
    (hF : Ito.IsTestVec F) (c : ℝ → Idx P.d → ℝ)
    (hc : ∀ s k θ, Ito.dt (fun s θ => F s k θ) s θ + Ladj P δ qv (F s) k θ = c s k) (t : ℝ≥0) :
    Ito.martPath P δ w N F x t =
      nuPair P w N (x t) qv (F t) - nuPair P w N (x 0) qv (F 0)
      - ∫ s in (0 : ℝ)..(t : ℝ),
        (Dpair P w N qv (F s) + Rpair P w N (x s.toNNReal) qv (F s)) := by
  rw [weak_form hpos hq hst hx hF t]
  congr 1
  refine intervalIntegral.integral_congr fun s _ => ?_
  have : nuPair P w N (x s.toNNReal) qv
      (fun k θ => Ito.dt (fun s θ => F s k θ) s θ + Ladj P δ qv (F s) k θ) = 0 := by
    have h : (fun k θ => Ito.dt (fun s θ => F s k θ) s θ + Ladj P δ qv (F s) k θ) =
        fun k _ => c s k := by funext k θ; exact hc s k θ
    rw [h]; exact nuPair_const hpos _ hmass _
  rw [this]; ring

/-- The explicit profile `qvec P δ (2Kr)` is stationary, given self-consistency
`momC = r` (momS vanishes by `sum_lam_integral_sin_q`), from `q_flux`. -/
theorem stationary_qvec (δ r : ℝ) (hr : momC P (qvec P δ (2 * P.K * r)) = r) :
    Stationary δ (qvec P δ (2 * P.K * r)) := by
  intro k
  have hS : momS P (qvec P δ (2 * P.K * r)) = 0 := sum_lam_integral_sin_q P δ _
  refine ⟨(1 - exp (4 * π * δ * P.ω k)) / (2 * Z δ (P.ω k) (2 * P.K * r)), fun θ => ?_⟩
  have hJ : Jstar P (qvec P δ (2 * P.K * r)) θ = -P.K * r * sin θ := by
    rw [Jstar_eq P (v := qvec P δ (2 * P.K * r)) (fun k => (q_contDiff _ _ _ 0).continuous) θ, hr, hS]; ring
  show (1 / 2 : ℝ) * _root_.deriv (q δ (P.ω k) (2 * P.K * r)) θ = _
  rw [q_flux, hJ]
  show _ = q δ (P.ω k) (2 * P.K * r) θ * _ + _
  congr 2; ring

/-- **The weak formulation for the actual stationary profile** `q = qvec P δ (2Kr)`, `ψ = 0`. -/
theorem weak_form_qvec (hpos : ∀ k, 0 < classCount P w N k) (r : ℝ)
    (hr : momC P (qvec P δ (2 * P.K * r)) = r)
    {x : ℝ≥0 → Fin N → ℝ} (hx : Continuous x) {F : ℝ → Idx P.d → ℝ → ℝ}
    (hF : Ito.IsTestVec F) (t : ℝ≥0) :
    Ito.martPath P δ w N F x t =
      nuPair P w N (x t) (qvec P δ (2 * P.K * r)) (F t)
      - nuPair P w N (x 0) (qvec P δ (2 * P.K * r)) (F 0)
      - ∫ s in (0 : ℝ)..(t : ℝ),
        (nuPair P w N (x s.toNNReal) (qvec P δ (2 * P.K * r))
            (fun k θ => Ito.dt (fun s θ => F s k θ) s θ +
              Ladj P δ (qvec P δ (2 * P.K * r)) (F s) k θ)
          + Dpair P w N (qvec P δ (2 * P.K * r)) (F s)
          + Rpair P w N (x s.toNNReal) (qvec P δ (2 * P.K * r)) (F s)) :=
  weak_form hpos (fun _ => ⟨q_contDiff _ _ _ 2, q_periodic _ _ _⟩) (stationary_qvec δ r hr) hx hF t

end Weak
end Kuramoto
