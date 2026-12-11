module

public import KuramotoLean.NoiseMoments

/-!
# Moments of the noise `Z_t` in `‖·‖_{-1}` (block D5, continued)

Luçon–Poquet, arXiv:1505.00497, Lemma 4.3 (`lem:moments Z`), eq. `eq:Znts`.

Contents.
* `sob_deriv_le`: Sobolev embedding `H^{3/2+ε} ⊂ C^1` on the circle, proved by Cauchy–Schwarz
  (Young's inequality) on the Fourier coefficients.
* `AdjSmooth.sup_dθ_le`: the sup bound `|∂_θ e^{τL*}h| ≤ C (1 + τ^{-5/16}) ‖h‖_1` derived from the
  field `adj_reg` (B.11) of `LinearInputs`, `β = 5/16` (`ε = 1/8`), via `funH_eq` and the Sobolev
  embedding.
* `AdjSup`: `AdjSmooth` with the increment version (field), from (B.12).
* Bracket bounds for `M^{F^t - F^s}_s` and `M^{F^t}_t - M^{F^t}_s`, and the moment bound for one
  test function `h`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set intervalIntegral Real
open scoped ENNReal NNReal ComplexConjugate

namespace Kuramoto
namespace Moments

/-! ## Sobolev embedding `H^{3/2+ε} ⊂ C^1` -/

section sobolev

lemma norm_fc_deriv_succ {f : ℝ → ℝ} (hf : SPer f) (n : ℕ) :
    ‖fc (_root_.deriv f) ((n : ℤ) + 1)‖ = freq n * ‖fc f ((n : ℤ) + 1)‖ := by
  rw [fc_deriv hf, norm_mul, norm_mul, Complex.norm_I, one_mul, cast_idx_c, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (freq_pos n)]

lemma tsum_int_norm_deriv {f : ℝ → ℝ} (hf : SPer f) :
    ∑' m : ℤ, ‖fc (_root_.deriv f) m‖ = 2 * ∑' n : ℕ, freq n * ‖fc f ((n : ℤ) + 1)‖ := by
  set a : ℤ → ℝ := fun m => ‖fc (_root_.deriv f) m‖ with ha
  have hsum : Summable a := summable_norm_fc hf.deriv
  have hs1 : Summable fun n : ℕ => a n := hsum.comp_injective Nat.cast_injective
  have hs2 : Summable fun n : ℕ => a (-((n : ℤ) + 1)) :=
    hsum.comp_injective (i := fun n : ℕ => -((n : ℤ) + 1)) (fun x y h => by simp at h; omega)
  have hs3 : Summable fun n : ℕ => a ((n : ℤ) + 1) :=
    hsum.comp_injective (i := fun n : ℕ => (n : ℤ) + 1) (fun x y h => by simp at h; omega)
  have a0 : a ((0 : ℕ) : ℤ) = 0 := by
    simp [ha, fc_deriv hf]
  have hp : ∀ n : ℕ, a (((n + 1 : ℕ) : ℤ)) = freq n * ‖fc f ((n : ℤ) + 1)‖ := fun n => by
    have e : (((n + 1 : ℕ) : ℤ)) = (n : ℤ) + 1 := by push_cast; ring
    simp only [ha]; rw [e]; exact norm_fc_deriv_succ hf n
  have hn : ∀ n : ℕ, a (-((n : ℤ) + 1)) = freq n * ‖fc f ((n : ℤ) + 1)‖ := fun n => by
    simp only [ha]
    rw [fc_neg, RCLike.norm_conj]; exact norm_fc_deriv_succ hf n
  rw [tsum_of_nat_of_neg_add_one hs1 hs2, Summable.tsum_eq_zero_add hs1, a0, zero_add]
  simp_rw [hp, hn]
  ring

/-- `|f'(θ)| ≤ ∑_{m∈ℤ} |(f')^_m|`, by Fourier inversion for the smooth function `f'`. -/
lemma abs_deriv_le_tsum {f : ℝ → ℝ} (hf : SPer f) (θ : ℝ) :
    |_root_.deriv f θ| ≤ 2 * ∑' n : ℕ, freq n * ‖fc f ((n : ℤ) + 1)‖ := by
  have hg : SPer (_root_.deriv f) := hf.deriv
  have hsum : Summable (fourierCoeff (circC hg)) := by
    have : fourierCoeff (circC hg) = fun m => fc (_root_.deriv f) m :=
      funext (fourierCoeff_circC hg)
    rw [this]
    exact (summable_norm_fc hg).of_norm
  have key := has_pointwise_sum_fourier_series_of_summable hsum (θ : Circ)
  have hb : HasSum (fun m : ℤ => ‖fc (_root_.deriv f) m‖) (∑' m : ℤ, ‖fc (_root_.deriv f) m‖) :=
    (summable_norm_fc hg).hasSum
  have hfn : ∀ (m : ℤ) (x : Circ), ‖fourier m x‖ = 1 := fun m x => by simp
  have := key.norm_le_of_bounded hb (fun m => by
    rw [norm_smul, hfn, mul_one, fourierCoeff_circC hg])
  rw [tsum_int_norm_deriv hf] at this
  have e : (circC hg) (θ : Circ) = ((_root_.deriv f θ : ℝ) : ℂ) := by
    simp [circC, circFun_coe]
  rw [e, Complex.norm_real, Real.norm_eq_abs] at this
  exact this

/-- The constant `∑ₙ (n+1)^{-1-2ε}` of the Sobolev embedding. -/
def sobC (ε : ℝ) : ℝ := ∑' n : ℕ, freq n ^ (2 * (-1 / 2 - ε))

lemma sobC_nonneg (ε : ℝ) : 0 ≤ sobC ε :=
  tsum_nonneg fun n => (Real.rpow_pos_of_pos (freq_pos n) _).le

lemma tsum_freq_mul_le {f : ℝ → ℝ} (hf : SPer f) {ε : ℝ} (hε : 0 < ε) {μ : ℝ} (hμ : 0 < μ) :
    ∑' n : ℕ, freq n * ‖fc f ((n : ℤ) + 1)‖ ≤
      (1 / 2) * (μ * sobC ε + ‖funL2 (3 / 2 + ε) hf‖ ^ 2 / μ) := by
  have hX : Summable fun n : ℕ => freq n ^ (2 * (-1 / 2 - ε)) :=
    summable_freq_rpow (by linarith)
  have hY := summable_norm_sq (funL2 (3 / 2 + ε) hf)
  have hterm : ∀ n : ℕ, freq n * ‖fc f ((n : ℤ) + 1)‖ ≤
      (1 / 2) * (μ * freq n ^ (2 * (-1 / 2 - ε)) + ‖funL2 (3 / 2 + ε) hf n‖ ^ 2 / μ) := by
    intro n
    have hfn := freq_pos n
    set X : ℝ := freq n ^ (-1 / 2 - ε) with hXdef
    set Y : ℝ := ‖funL2 (3 / 2 + ε) hf n‖ with hYdef
    have hXY : freq n * ‖fc f ((n : ℤ) + 1)‖ = X * Y := by
      have : funL2 (3 / 2 + ε) hf n = ((freq n ^ (3 / 2 + ε) : ℝ) : ℂ) * fc f ((n : ℤ) + 1) := rfl
      rw [hYdef, this, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_pos_of_pos hfn _).le, hXdef, ← mul_assoc, ← Real.rpow_add hfn]
      norm_num
    have hX2 : freq n ^ (2 * (-1 / 2 - ε)) = X ^ 2 := by
      rw [hXdef, ← Real.rpow_natCast, ← Real.rpow_mul hfn.le]; push_cast; ring_nf
    rw [hXY, hX2]
    have : 2 * (X * Y) ≤ μ * X ^ 2 + Y ^ 2 / μ := by
      have h2 : 2 * (X * Y) * μ ≤ μ * X ^ 2 * μ + Y ^ 2 := by
        nlinarith [sq_nonneg (μ * X - Y)]
      rw [← sub_nonneg]
      have : μ * X ^ 2 + Y ^ 2 / μ - 2 * (X * Y) = (μ * X ^ 2 * μ + Y ^ 2 - 2 * (X * Y) * μ) / μ := by
        field_simp
      rw [this]
      exact div_nonneg (by linarith) hμ.le
    linarith
  have hsm : Summable fun n : ℕ => freq n * ‖fc f ((n : ℤ) + 1)‖ :=
    Summable.of_nonneg_of_le (fun n => by have := freq_pos n; positivity) hterm
      (((hX.mul_left μ).add (hY.div_const μ)).mul_left (1 / 2))
  calc ∑' n : ℕ, freq n * ‖fc f ((n : ℤ) + 1)‖
      ≤ ∑' n : ℕ, (1 / 2) * (μ * freq n ^ (2 * (-1 / 2 - ε)) +
          ‖funL2 (3 / 2 + ε) hf n‖ ^ 2 / μ) :=
        hsm.tsum_le_tsum hterm (((hX.mul_left μ).add (hY.div_const μ)).mul_left (1 / 2))
    _ = (1 / 2) * (μ * sobC ε + ‖funL2 (3 / 2 + ε) hf‖ ^ 2 / μ) := by
        rw [tsum_mul_left, (hX.mul_left μ).tsum_add (hY.div_const μ), tsum_mul_left,
          tsum_div_const, ← norm_sq_eq_tsum]
        rfl

/-- **Sobolev embedding** `H^{3/2+ε} ⊂ C^1` on the circle: if `‖f‖_{3/2+ε} ≤ B` then
`sup |f'| ≤ (C_ε + 1) B`. -/
theorem sob_deriv_le {f : ℝ → ℝ} (hf : SPer f) {ε : ℝ} (hε : 0 < ε) {B : ℝ} (hB : 0 ≤ B)
    (hn : ‖funL2 (3 / 2 + ε) hf‖ ≤ B) (θ : ℝ) :
    |_root_.deriv f θ| ≤ (sobC ε + 1) * B := by
  have hc := sobC_nonneg ε
  have key : ∀ μ : ℝ, 0 < μ → |_root_.deriv f θ| ≤ μ * sobC ε + B ^ 2 / μ := by
    intro μ hμ
    have h1 := (abs_deriv_le_tsum hf θ).trans (mul_le_mul_of_nonneg_left
      (tsum_freq_mul_le hf hε hμ) (by norm_num : (0 : ℝ) ≤ 2))
    have h2 : ‖funL2 (3 / 2 + ε) hf‖ ^ 2 / μ ≤ B ^ 2 / μ := by
      gcongr
    linarith
  rcases hB.eq_or_lt with h0 | hpos
  · subst h0
    refine le_of_forall_pos_le_add fun e he => ?_
    have := key (e / (sobC ε + 1)) (by positivity)
    have h3 : e / (sobC ε + 1) * sobC ε ≤ e := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, add_zero] at this
    simp only [mul_zero, zero_add]
    linarith
  · have := key B hpos
    rw [show B ^ 2 / B = B by field_simp] at this
    linarith

end sobolev


/-! ## The sup bound for `∂_θ e^{τL*}h` from (B.11) -/

section adj

variable {P : Params} {δ r : ℝ} {hr : SelfCons P δ r} {V : V0Data P δ r}

lemma inclH_injective {s t : ℝ} (h : t ≤ s) : Function.Injective (inclH P s t h) := by
  intro x y hxy
  ext k n
  have := congrArg (fun u : Hd P => WithLp.ofLp u k n) hxy
  simp only [inclH, mapH_apply, incl, mult_apply] at this
  have hf := freq_pos n
  have hne : ((freq n ^ (t - s) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.rpow_pos_of_pos hf _).ne'
  exact mul_left_cancel₀ hne this

variable {I : LinearInputsFor P δ r hr V}

lemma AdjSmooth.smoothPer_adjFun (A : AdjSmooth I) {h : Idx P.d → ℝ → ℝ} (hh : SmoothPer P h)
    (t : ℝ) : SmoothPer P (A.adjFun h t) := fun k =>
  ⟨fun n => (A.contDiff h hh k n).comp (contDiff_const.prodMk contDiff_id),
    fun θ => A.periodic h hh t k θ⟩

lemma norm_funH_comp_le {u : Idx P.d → ℝ → ℝ} (hu : SmoothPer P u) (s : ℝ) (k : Idx P.d) :
    ‖funL2 s (hu k)‖ ≤ (Real.sqrt (P.lam k))⁻¹ * ‖funH P s u hu‖ := by
  have hl : 0 < Real.sqrt (P.lam k) := Real.sqrt_pos.mpr (P.lam_pos k)
  have h1 : ‖funH P s u hu k‖ ≤ ‖funH P s u hu‖ := PiLp.norm_apply_le _ k
  have h2 : funH P s u hu k = ((Real.sqrt (P.lam k) : ℝ) : ℂ) • funL2 s (hu k) := rfl
  rw [h2, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hl] at h1
  rw [inv_mul_eq_div, le_div_iff₀ hl, mul_comm]
  exact h1

/-- **Sup bound for `∂_θ e^{τL*}h`, derived from (B.11)** ([LP, proof of Lemma 4.3],
`|U^{2}(h)| ≤ C (1 + e^{-γτ} τ^{-1/4-ε/2}) ‖h‖_1`, `ε = 1/8`, `γ = 0`): the function `adjFun h τ`
has `funH` at level `13/8 = 3/2 + 1/8` bounded by the field `adj_reg` with `β = 5/16`
(`funH_eq` and injectivity of `inclH`), and the Sobolev embedding `sob_deriv_le` gives the sup
bound. -/
theorem AdjSmooth.sup_dθ_le (A : AdjSmooth I) : ∃ C : ℝ, 0 < C ∧ ∀ h : Idx P.d → ℝ → ℝ,
    ∀ hh : SmoothPer P h, ∀ τ : ℝ, 0 < τ → ∀ k θ,
      |Ito.dθ (fun t θ => A.adjFun h t k θ) τ θ| ≤
        C * (1 + τ ^ (-(5 / 16 : ℝ))) * ‖funH P 1 h hh‖ := by
  have hc := sobC_nonneg (1 / 8)
  have hS : 0 < ∑ k : Idx P.d, (Real.sqrt (P.lam k))⁻¹ := by
    refine Finset.sum_pos (fun k _ => ?_) ⟨⟨0, by simp⟩, Finset.mem_univ _⟩
    exact inv_pos.mpr (Real.sqrt_pos.mpr (P.lam_pos k))
  refine ⟨(sobC (1 / 8) + 1) * (∑ k : Idx P.d, (Real.sqrt (P.lam k))⁻¹) * I.Cadj (5 / 16) 0,
    by have := I.Cadj_pos (5 / 16) 0; positivity, fun h hh τ hτ k θ => ?_⟩
  obtain ⟨b, hb1, hb2⟩ := I.adj_reg (5 / 16) (by norm_num) (by norm_num) 0 le_rfl I.γadj_pos 0 τ
    (funH P 1 h hh) hτ
  have e1 := A.funH_eq h hh 1 le_rfl τ hτ.le
  have hu := A.smoothPer_adjFun hh τ
  have e2 := funH_incl hu (1 + 2 * (5 / 16)) 1 (by norm_num)
  have hbeq : b = funH P (1 + 2 * (5 / 16)) (A.adjFun h τ) hu :=
    inclH_injective (P := P) (by norm_num) (hb1.trans (e1.symm.trans e2.symm))
  rw [hbeq] at hb2
  simp only [neg_zero, zero_mul, Real.exp_zero, one_mul] at hb2
  have hs : (3 / 2 + 1 / 8 : ℝ) = 1 + 2 * (5 / 16) := by norm_num
  have hcomp := norm_funH_comp_le hu (3 / 2 + 1 / 8) k
  rw [hs] at hcomp
  have hB : ‖funL2 (3 / 2 + 1 / 8) (hu k)‖ ≤ (Real.sqrt (P.lam k))⁻¹ * ‖funH P (1 + 2 * (5 / 16)) (A.adjFun h τ) hu‖ := by
    rw [hs]; exact hcomp
  have hsk : (Real.sqrt (P.lam k))⁻¹ ≤ ∑ j : Idx P.d, (Real.sqrt (P.lam j))⁻¹ :=
    Finset.single_le_sum (f := fun j => (Real.sqrt (P.lam j))⁻¹)
      (fun j _ => (inv_pos.mpr (Real.sqrt_pos.mpr (P.lam_pos j))).le) (Finset.mem_univ k)
  have hnn : 0 ≤ ‖funH P (1 + 2 * (5 / 16)) (A.adjFun h τ) hu‖ := norm_nonneg _
  have := sob_deriv_le (hu k) (ε := 1 / 8) (by norm_num) (B := (∑ j : Idx P.d, (Real.sqrt (P.lam j))⁻¹) *
      ‖funH P (1 + 2 * (5 / 16)) (A.adjFun h τ) hu‖) (by positivity)
    (hB.trans (mul_le_mul_of_nonneg_right hsk hnn)) θ
  refine this.trans ?_
  have h3 : (sobC (1 / 8) + 1) * ((∑ j : Idx P.d, (Real.sqrt (P.lam j))⁻¹) *
      ‖funH P (1 + 2 * (5 / 16)) (A.adjFun h τ) hu‖) ≤ (sobC (1 / 8) + 1) *
      ((∑ j : Idx P.d, (Real.sqrt (P.lam j))⁻¹) * (I.Cadj (5 / 16) 0 *
        (1 + τ ^ (-(5 / 16 : ℝ))) * ‖funH P 1 h hh‖)) := by
    gcongr
  refine le_of_eq_of_le rfl (h3.trans_eq ?_)
  ring

/-- **Increment sup bound, derived** ([LP, proof of Lemma 4.3] with `ε = 1/8`):
`e^{(τ+ρ)L*}h - e^{τL*}h = (e^{ρL*} - 1) e^{τL*}h`. By (B.11) (`β = 7/16`) `e^{τL*}h` lives at
level `15/8`; by (B.10) its `P^{0,*}`-complement (computed with the commutation
`Tadj_comm_P0adj` and `P0adj_incl`) has norm `≤ C τ^{-7/16} ‖h‖_1`; (B.12) with `β = 1/8`,
`β' = 5/16` puts the increment in level `13/8` with a factor `ρ^{1/8}`; Sobolev embedding. -/
theorem AdjSmooth.sup_incr_aux (A : AdjSmooth I) : ∃ C : ℝ, 0 < C ∧ ∀ h : Idx P.d → ℝ → ℝ,
    ∀ hh : SmoothPer P h, ∀ τ ρ : ℝ, 0 < τ → 0 ≤ ρ → ∀ k θ,
      |Ito.dθ (fun t θ => A.adjFun h t k θ) (τ + ρ) θ -
          Ito.dθ (fun t θ => A.adjFun h t k θ) τ θ| ≤
        C * ρ ^ (1 / 8 : ℝ) * τ ^ (-(7 / 16 : ℝ)) * ‖funH P 1 h hh‖ := by
  have hc := sobC_nonneg (1 / 8)
  have hS : 0 < ∑ k : Idx P.d, (Real.sqrt (P.lam k))⁻¹ := by
    refine Finset.sum_pos (fun k _ => ?_) ⟨⟨0, by simp⟩, Finset.mem_univ _⟩
    exact inv_pos.mpr (Real.sqrt_pos.mpr (P.lam_pos k))
  have hc2 := I.Cadj2_pos (1 / 8) (5 / 16)
  have hc1 := I.Cadj_pos (7 / 16) 0
  refine ⟨(sobC (1 / 8) + 1) * (∑ k : Idx P.d, (Real.sqrt (P.lam k))⁻¹) *
      I.Cadj2 (1 / 8) (5 / 16) * I.Cadj (7 / 16) 0 * (1 + ‖I.prof.P0adj 1 0‖),
    by positivity, fun h hh τ ρ hτ hρ k θ => ?_⟩
  rcases hρ.eq_or_lt with h0 | hρ'
  · subst h0
    simp only [add_zero, sub_self, abs_zero]
    have : 0 ≤ ‖funH P 1 h hh‖ := norm_nonneg _
    positivity
  set H := funH P 1 h hh with hH
  obtain ⟨G, hG1, -⟩ := I.adj_reg (7 / 16) (by norm_num) (by norm_num) 0 le_rfl I.γadj_pos 0 τ H hτ
  obtain ⟨b, hb1, hb2⟩ := I.adj_reg_proj (7 / 16) (by norm_num) (by norm_num) 0 le_rfl
    I.γadj_pos 0 τ H hτ
  have hE : G - I.prof.P0adj (1 + 2 * (7 / 16)) 0 G = b := by
    refine inclH_injective (P := P) (s := 1 + 2 * (7 / 16)) (t := 1) (by norm_num) ?_
    rw [map_sub, I.prof.P0adj_incl (1 + 2 * (7 / 16)) 1 0 (by norm_num) G, hG1, hb1, map_sub]
    have := congrArg (fun F => F H) (I.Tadj_comm_P0adj 0 τ hτ.le)
    simp only [ContinuousLinearMap.comp_apply] at this
    rw [this]
  obtain ⟨b2, hb21, hb22⟩ := I.adj_incr (1 / 8) (5 / 16) (by norm_num) (by norm_num)
    (by norm_num) 0 ρ G hρ'
  have e : (1 + 2 * (1 / 8) + 2 * (5 / 16) : ℝ) = 1 + 2 * (7 / 16) := by norm_num
  simp only [e] at hb21 hb22
  rw [hE] at hb22
  rw [hG1] at hb21
  have hA1 := A.smoothPer_adjFun hh (τ + ρ)
  have hA2 := A.smoothPer_adjFun hh τ
  have hU : SmoothPer P (fun k θ => A.adjFun h (τ + ρ) k θ - A.adjFun h τ k θ) :=
    fun k => (hA1 k).sub (hA2 k)
  have hbeq : b2 = funH P (1 + 2 * (5 / 16))
      (fun k θ => A.adjFun h (τ + ρ) k θ - A.adjFun h τ k θ) hU := by
    refine inclH_injective (P := P) (s := 1 + 2 * (5 / 16)) (t := 1) (by norm_num) ?_
    rw [hb21, funH_incl hU, funH_sub hA1 hA2, A.funH_eq h hh 1 le_rfl (τ + ρ) (by positivity),
      A.funH_eq h hh 1 le_rfl τ hτ.le, add_comm τ ρ, I.Tadj_add 1 0 ρ τ hρ'.le hτ.le]
    rfl
  have hs : (3 / 2 + 1 / 8 : ℝ) = 1 + 2 * (5 / 16) := by norm_num
  have hcomp := norm_funH_comp_le hU (3 / 2 + 1 / 8) k
  rw [hs] at hcomp
  have hB : ‖funL2 (3 / 2 + 1 / 8) (hU k)‖ ≤ (Real.sqrt (P.lam k))⁻¹ * ‖b2‖ := by
    rw [hs, hbeq]; exact hcomp
  have hsk : (Real.sqrt (P.lam k))⁻¹ ≤ ∑ j : Idx P.d, (Real.sqrt (P.lam j))⁻¹ :=
    Finset.single_le_sum (f := fun j => (Real.sqrt (P.lam j))⁻¹)
      (fun j _ => (inv_pos.mpr (Real.sqrt_pos.mpr (P.lam_pos j))).le) (Finset.mem_univ k)
  have hnn : 0 ≤ ‖b2‖ := norm_nonneg _
  have hsob := sob_deriv_le (hU k) (ε := 1 / 8) (by norm_num)
    (B := (∑ j : Idx P.d, (Real.sqrt (P.lam j))⁻¹) * ‖b2‖) (by positivity)
    (hB.trans (mul_le_mul_of_nonneg_right hsk hnn)) θ
  have hd : _root_.deriv (fun θ => A.adjFun h (τ + ρ) k θ - A.adjFun h τ k θ) θ =
      Ito.dθ (fun t θ => A.adjFun h t k θ) (τ + ρ) θ -
        Ito.dθ (fun t θ => A.adjFun h t k θ) τ θ := by
    have d1 : DifferentiableAt ℝ (A.adjFun h (τ + ρ) k) θ :=
      ((hA1 k).cd 1).differentiable (by norm_num) θ
    have d2 : DifferentiableAt ℝ (A.adjFun h τ k) θ :=
      ((hA2 k).cd 1).differentiable (by norm_num) θ
    exact deriv_sub d1 d2
  rw [← hd]
  refine hsob.trans ?_
  simp only [neg_zero, zero_mul, Real.exp_zero, mul_one] at hb2
  have hP : ‖H - I.prof.P0adj 1 0 H‖ ≤ (1 + ‖I.prof.P0adj 1 0‖) * ‖H‖ := by
    calc _ ≤ ‖H‖ + ‖I.prof.P0adj 1 0 H‖ := norm_sub_le _ _
      _ ≤ ‖H‖ + ‖I.prof.P0adj 1 0‖ * ‖H‖ := by gcongr; exact (I.prof.P0adj 1 0).le_opNorm H
      _ = _ := by ring
  have hb' : ‖b‖ ≤ I.Cadj (7 / 16) 0 * τ ^ (-(7 / 16 : ℝ)) * ((1 + ‖I.prof.P0adj 1 0‖) * ‖H‖) :=
    hb2.trans (mul_le_mul_of_nonneg_left hP (by positivity))
  have hb2' : ‖b2‖ ≤ I.Cadj2 (1 / 8) (5 / 16) * ρ ^ (1 / 8 : ℝ) * ‖b‖ := hb22
  have h3 : (sobC (1 / 8) + 1) * ((∑ j : Idx P.d, (Real.sqrt (P.lam j))⁻¹) * ‖b2‖) ≤
      (sobC (1 / 8) + 1) * ((∑ j : Idx P.d, (Real.sqrt (P.lam j))⁻¹) *
        (I.Cadj2 (1 / 8) (5 / 16) * ρ ^ (1 / 8 : ℝ) * (I.Cadj (7 / 16) 0 *
          τ ^ (-(7 / 16 : ℝ)) * ((1 + ‖I.prof.P0adj 1 0‖) * ‖H‖)))) := by
    gcongr
    exact hb2'.trans (by gcongr)
  refine h3.trans_eq ?_
  ring

end adj


/-! ## Time-dependent bracket bounds -/

section bracket

variable {P : Params} {w : ℕ → Idx P.d} {N : ℕ}

lemma interval_sub_le (f G : ℝ → ℝ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hf0 : ∀ u, 0 ≤ f u) (hG0 : ∀ u ∈ Icc a b, 0 ≤ G u) (hG : IntervalIntegrable G volume a b)
    (hle : ∀ u ∈ Ioo (0 : ℝ) b, f u ≤ G u) :
    (∫ u in (0 : ℝ)..b, f u) - (∫ u in (0 : ℝ)..a, f u) ≤ ∫ u in a..b, G u := by
  by_cases hint : IntervalIntegrable f volume 0 b
  · have h0a : IntervalIntegrable f volume 0 a := hint.mono_set (by
      rw [uIcc_of_le ha, uIcc_of_le (ha.trans hab)]; exact Icc_subset_Icc le_rfl hab)
    have hab' : IntervalIntegrable f volume a b := hint.mono_set (by
      rw [uIcc_of_le hab, uIcc_of_le (ha.trans hab)]; exact Icc_subset_Icc ha le_rfl)
    rw [integral_interval_sub_left hint h0a]
    exact integral_mono_on_of_le_Ioo hab hab' hG (fun x hx => hle x ⟨ha.trans_lt hx.1, hx.2⟩)
  · rw [integral_undef hint, zero_sub]
    have h1 : 0 ≤ ∫ u in (0 : ℝ)..a, f u := integral_nonneg ha (fun u _ => hf0 u)
    have h2 : 0 ≤ ∫ u in a..b, G u := integral_nonneg hab (fun u hu => hG0 u hu)
    linarith

/-- **Bracket increment bound with a time-dependent sup bound** (item 2): if
`(∂_θ F^k_u)² ≤ G(u)` for `u ∈ (0,b)`, then
`A^F_b - A^F_a ≤ (∑_k (λ^k)²/N^k) ∫_a^b G`. No regularity of the path `x` is needed (if the
integrand is not integrable, the interval integral is `0`). -/
theorem brPath_sub_le (F : ℝ → Idx P.d → ℝ → ℝ) (x : ℝ≥0 → Fin N → ℝ) {a b : ℝ≥0} (hab : a ≤ b)
    {G : ℝ → ℝ} (hG0 : ∀ u ∈ Icc (a : ℝ) b, 0 ≤ G u) (hG : IntervalIntegrable G volume (a : ℝ) b)
    (hbd : ∀ u ∈ Ioo (0 : ℝ) b, ∀ k θ, (Ito.dθ (fun s θ => F s k θ) u θ) ^ 2 ≤ G u) :
    Ito.brPath P w N F x b - Ito.brPath P w N F x a ≤
      (∑ k : Idx P.d, P.lam k ^ 2 / classCount P w N k) * ∫ u in (a : ℝ)..b, G u := by
  unfold Ito.brPath
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  have hj : ∀ j ∈ Finset.univ.filter (fun j : Fin N => w j = k),
      (∫ u in (0 : ℝ)..b, (Ito.dθ (fun s θ => F s k θ) u (x u.toNNReal j)) ^ 2) -
        (∫ u in (0 : ℝ)..a, (Ito.dθ (fun s θ => F s k θ) u (x u.toNNReal j)) ^ 2) ≤
        ∫ u in (a : ℝ)..b, G u := fun j _ =>
    interval_sub_le _ G a.2 (by exact_mod_cast hab) (fun u => sq_nonneg _) hG0 hG
      (fun u hu => hbd u hu k _)
  have hsum := (Finset.sum_le_sum hj).trans_eq (by
    rw [Finset.sum_const, card_filter_fin_eq_classCount, nsmul_eq_mul])
  have hI : 0 ≤ ∫ u in (a : ℝ)..b, G u := integral_nonneg (by exact_mod_cast hab) (fun u hu => hG0 u hu)
  by_cases h0 : classCount P w N k = 0
  · have : (Finset.univ.filter (fun j : Fin N => w j = k)) = ∅ := by
      rw [← Finset.card_eq_zero, card_filter_fin_eq_classCount, h0]
    simp [this, h0]
  · have hpos : (0 : ℝ) < classCount P w N k := by exact_mod_cast Nat.pos_of_ne_zero h0
    calc (P.lam k / classCount P w N k) ^ 2 * _
        ≤ (P.lam k / classCount P w N k) ^ 2 *
          (classCount P w N k * ∫ u in (a : ℝ)..b, G u) := by gcongr
      _ = _ := by field_simp

lemma integral_sub_rpow {a b r : ℝ} (_hr0 : 0 < r) (hr1 : r < 1) (_hab : a ≤ b) :
    ∫ u in a..b, (b - u) ^ (-r) = (b - a) ^ (1 - r) / (1 - r) := by
  rw [intervalIntegral.integral_comp_sub_left (fun x => x ^ (-r)) b, sub_self,
    integral_rpow (Or.inl (by linarith)), Real.zero_rpow (by linarith), sub_zero,
    show -r + 1 = 1 - r by ring]

lemma intervalIntegrable_sub_rpow {a b r : ℝ} (hr1 : r < 1) :
    IntervalIntegrable (fun u => (b - u) ^ (-r)) volume a b := by
  have h := (intervalIntegral.intervalIntegrable_rpow' (r := -r) (by linarith) :
    IntervalIntegrable (fun x : ℝ => x ^ (-r)) volume 0 (b - a))
  have := h.comp_sub_left b
  simpa using this.symm

end bracket


/-! ## The structure `AdjSup` and the bracket bounds `v₁`, `v₂` -/

section sup

variable {P : Params} {δ r : ℝ} {hr : SelfCons P δ r} {V : V0Data P δ r} {w : ℕ → Idx P.d} {N : ℕ}

/-- **Sup-norm input (block C4)**: `AdjSmooth` together with the increment version of the sup bound
on `∂_θ e^{τL*}h`. The first sup bound (`|∂_θ e^{τL*}h| ≤ C τ^{-5/16} ‖h‖_1`) is *derived*
(`AdjSmooth.sup_dθ_le`). The increment field is the sup version of [LP, proof of Lemma 4.3],
`|U^1(h)| ≤ C (t-s)^{1/4-ε}(s-u)^{-1/2+ε/2} ‖h‖_1` with `ε = 1/8`, obtained there from (B.12)
with `β = 1/8`, `β' = 5/16`, `(B.10)` with `β = 7/16`, the Sobolev embedding at level
`13/8`, and the commutation `e^{τL*} P^{0,*} = P^{0,*}` (not derived here). -/
structure AdjSup (I : LinearInputsFor P δ r hr V) extends AdjSmooth I

variable {I : LinearInputsFor P δ r hr V}

/-- The constant of the derived increment bound. -/
def AdjSmooth.Cinc (A : AdjSmooth I) : ℝ := Classical.choose A.sup_incr_aux

lemma AdjSmooth.Cinc_pos (A : AdjSmooth I) : 0 < A.Cinc := (Classical.choose_spec A.sup_incr_aux).1

/-- `|∂_θ(e^{(τ+ρ)L*}h - e^{τL*}h)| ≤ C ρ^{1/8} τ^{-7/16} ‖h‖_1` (derived, `sup_incr_aux`). -/
lemma AdjSmooth.sup_incr (A : AdjSmooth I) (h : Idx P.d → ℝ → ℝ) (hh : SmoothPer P h) (τ ρ : ℝ)
    (hτ : 0 < τ) (hρ : 0 ≤ ρ) (k : Idx P.d) (θ : ℝ) :
    |Ito.dθ (fun t θ => A.adjFun h t k θ) (τ + ρ) θ - Ito.dθ (fun t θ => A.adjFun h t k θ) τ θ| ≤
      A.Cinc * ρ ^ (1 / 8 : ℝ) * τ ^ (-(7 / 16 : ℝ)) * ‖funH P 1 h hh‖ :=
  (Classical.choose_spec A.sup_incr_aux).2 h hh τ ρ hτ hρ k θ

/-- The constant of the derived sup bound. -/
def AdjSmooth.supC (A : AdjSmooth I) : ℝ := Classical.choose A.sup_dθ_le

lemma AdjSmooth.supC_pos (A : AdjSmooth I) : 0 < A.supC := (Classical.choose_spec A.sup_dθ_le).1

lemma AdjSmooth.supC_spec (A : AdjSmooth I) {h : Idx P.d → ℝ → ℝ} (hh : SmoothPer P h) {τ : ℝ}
    (hτ : 0 < τ) (k : Idx P.d) (θ : ℝ) :
    |Ito.dθ (fun t θ => A.adjFun h t k θ) τ θ| ≤
      A.supC * (1 + τ ^ (-(5 / 16 : ℝ))) * ‖funH P 1 h hh‖ :=
  (Classical.choose_spec A.sup_dθ_le).2 h hh τ hτ k θ

lemma rpow_le_mul {ρ T p q : ℝ} (hρ : 0 < ρ) (hρT : ρ ≤ T) (hqp : q ≤ p) :
    ρ ^ p ≤ T ^ (p - q) * ρ ^ q := by
  rw [show ρ ^ p = ρ ^ (p - q) * ρ ^ q by rw [← Real.rpow_add hρ]; ring_nf]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hρ.le hρT (sub_nonneg.2 hqp))
    (Real.rpow_nonneg hρ.le _)

lemma sq_le_two_mul {d C y : ℝ} (hy : 0 ≤ y) (hC : 0 ≤ C) (h : |d| ≤ C * (1 + y)) :
    d ^ 2 ≤ 2 * C ^ 2 * (1 + y ^ 2) := by
  have h1 : d ^ 2 ≤ (C * (1 + y)) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
  nlinarith [sq_nonneg (1 - y), sq_nonneg C, mul_nonneg (sq_nonneg C) (sq_nonneg (1 - y))]

/-- `∑ₖ (λᵏ)²/Nᵏ ≤ 1/(cN)` if every class has at least `cN` rotators. -/
lemma sum_lam_sq_le {c : ℝ} (hc : 0 < c) (hN : 0 < N) (hcls : ∀ k, c * N ≤ classCount P w N k) :
    ∑ k : Idx P.d, P.lam k ^ 2 / classCount P w N k ≤ 1 / (c * N) := by
  have hcN : 0 < c * (N : ℝ) := by positivity
  calc ∑ k : Idx P.d, P.lam k ^ 2 / classCount P w N k
      ≤ ∑ k : Idx P.d, P.lam k / (c * N) := by
        refine Finset.sum_le_sum fun k _ => ?_
        have h1 : P.lam k ≤ 1 := by
          calc P.lam k ≤ ∑ j, P.lam j :=
                Finset.single_le_sum (f := P.lam) (fun j _ => (P.lam_pos j).le) (Finset.mem_univ k)
            _ = 1 := P.sum_lam
        calc P.lam k ^ 2 / classCount P w N k ≤ P.lam k ^ 2 / (c * N) :=
              div_le_div_of_nonneg_left (sq_nonneg _) hcN (hcls k)
          _ ≤ P.lam k / (c * N) := by
              gcongr
              nlinarith [P.lam_pos k]
    _ = 1 / (c * N) := by rw [← Finset.sum_div, P.sum_lam]

variable (A : AdjSup I)

/-- **Bracket bound `v₂`**: `A^{F^t}_t - A^{F^t}_s ≤ S · 2C²η² ((t-s) + (8/3)(t-s)^{3/8})`,
`η = ‖h‖_1`, `S = ∑_k (λ^k)²/N^k` (the paper's `∫_{s'}^{t'} (1 + (t-u)^{-1/2-ε}) du`). -/
theorem brPath_Fadj_le {h : Idx P.d → ℝ → ℝ} (hh : SmoothPer P h) (x : ℝ≥0 → Fin N → ℝ)
    {s t : ℝ≥0} (hst : s ≤ t) :
    Ito.brPath P w N (A.toAdjSmooth.Fadj h t) x t - Ito.brPath P w N (A.toAdjSmooth.Fadj h t) x s ≤
      (∑ k : Idx P.d, P.lam k ^ 2 / classCount P w N k) *
        (2 * A.toAdjSmooth.supC ^ 2 * ‖funH P 1 h hh‖ ^ 2 *
          (((t : ℝ) - s) + ((t : ℝ) - s) ^ (3 / 8 : ℝ) / (3 / 8))) := by
  set G : ℝ → ℝ := fun u => 2 * A.toAdjSmooth.supC ^ 2 * ‖funH P 1 h hh‖ ^ 2 *
    (1 + ((t : ℝ) - u) ^ (-(5 / 8 : ℝ))) with hG
  have hGint : IntervalIntegrable G volume (s : ℝ) t := by
    refine IntervalIntegrable.const_mul (intervalIntegrable_const.add ?_) _
    exact intervalIntegrable_sub_rpow (r := 5 / 8) (by norm_num)
  have hG0 : ∀ u ∈ Icc (s : ℝ) t, 0 ≤ G u := fun u hu => by
    have := A.toAdjSmooth.supC_pos
    have h2 : 0 ≤ (t : ℝ) - u := by linarith [hu.2]
    simp only [hG]; positivity
  refine (brPath_sub_le (A.toAdjSmooth.Fadj h t) x hst hG0 hGint ?_).trans_eq ?_
  · intro u hu k θ
    have hτ : 0 < (t : ℝ) - u := by linarith [hu.2]
    have hb := A.toAdjSmooth.supC_spec hh hτ k θ
    have e : Ito.dθ (fun s θ => A.toAdjSmooth.Fadj h t s k θ) u θ =
        Ito.dθ (fun t θ => A.toAdjSmooth.adjFun h t k θ) ((t : ℝ) - u) θ := rfl
    rw [e]
    have hy : (((t : ℝ) - u) ^ (-(5 / 16 : ℝ))) ^ 2 = ((t : ℝ) - u) ^ (-(5 / 8 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hτ.le]; norm_num
    have hC : 0 ≤ A.toAdjSmooth.supC * ‖funH P 1 h hh‖ :=
      mul_nonneg A.toAdjSmooth.supC_pos.le (norm_nonneg _)
    have hb' : |Ito.dθ (fun t θ => A.toAdjSmooth.adjFun h t k θ) ((t : ℝ) - u) θ| ≤
        (A.toAdjSmooth.supC * ‖funH P 1 h hh‖) * (1 + ((t : ℝ) - u) ^ (-(5 / 16 : ℝ))) := by
      linarith [hb]
    have := sq_le_two_mul (Real.rpow_nonneg hτ.le (-(5 / 16 : ℝ))) hC hb'
    rw [hy] at this
    simp only [hG]
    nlinarith [this]
  · congr 1
    simp only [hG]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add intervalIntegrable_const
      (intervalIntegrable_sub_rpow (r := 5 / 8) (by norm_num)),
      integral_sub_rpow (by norm_num) (by norm_num) (by exact_mod_cast hst)]
    simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one]
    norm_num

/-- **Bracket bound `v₁`**: `A^{F^t - F^s}_s ≤ S · C²η² (t-s)^{1/4} · 8 s^{1/8}`
(the paper's `(t-s)^{1/2-2ε} ∫_0^s (s-u)^{-1+ε} du`, `ε = 1/8`). -/
theorem brPath_Gdiff_le {h : Idx P.d → ℝ → ℝ} (hh : SmoothPer P h) (x : ℝ≥0 → Fin N → ℝ)
    {s t : ℝ≥0} (hst : s ≤ t) :
    Ito.brPath P w N (Gdiff A.toAdjSmooth h t s) x s ≤
      (∑ k : Idx P.d, P.lam k ^ 2 / classCount P w N k) *
        (A.Cinc ^ 2 * ‖funH P 1 h hh‖ ^ 2 * ((t : ℝ) - s) ^ (1 / 4 : ℝ) *
          ((s : ℝ) ^ (1 / 8 : ℝ) / (1 / 8))) := by
  set ρ : ℝ := (t : ℝ) - s with hρ
  have hρ0 : 0 ≤ ρ := by have : (s : ℝ) ≤ t := by exact_mod_cast hst
                         linarith
  set G : ℝ → ℝ := fun u => A.Cinc ^ 2 * ‖funH P 1 h hh‖ ^ 2 * ρ ^ (1 / 4 : ℝ) *
    ((s : ℝ) - u) ^ (-(7 / 8 : ℝ)) with hG
  have hGint : IntervalIntegrable G volume ((0 : ℝ≥0) : ℝ) s := by
    refine IntervalIntegrable.const_mul ?_ _
    exact intervalIntegrable_sub_rpow (r := 7 / 8) (by norm_num)
  have hG0 : ∀ u ∈ Icc (((0 : ℝ≥0)) : ℝ) s, 0 ≤ G u := fun u hu => by
    have := A.Cinc_pos
    have h2 : 0 ≤ (s : ℝ) - u := by linarith [hu.2]
    simp only [hG]; positivity
  have h0 := Ito.brPath_zero (P := P) (w := w) (N := N) (Gdiff A.toAdjSmooth h t s) x
  have key := brPath_sub_le (w := w) (Gdiff A.toAdjSmooth h t s) x (zero_le : (0 : ℝ≥0) ≤ s) hG0 hGint ?_
  · rw [h0, sub_zero] at key
    refine key.trans_eq ?_
    congr 1
    simp only [hG]
    rw [intervalIntegral.integral_const_mul,
      show ((0 : ℝ≥0) : ℝ) = 0 from rfl,
      integral_sub_rpow (a := 0) (b := (s : ℝ)) (r := 7 / 8) (by norm_num) (by norm_num) s.2]
    norm_num
  · intro u hu k θ
    have hτ : 0 < (s : ℝ) - u := by linarith [hu.2]
    have hd : Ito.dθ (fun u θ => Gdiff A.toAdjSmooth h t s u k θ) u θ =
        Ito.dθ (fun t θ => A.adjFun h t k θ) (((s : ℝ) - u) + ρ) θ -
          Ito.dθ (fun t θ => A.adjFun h t k θ) ((s : ℝ) - u) θ := by
      have := Ito.dθ_comb (A.toAdjSmooth.isTestVec_Fadj hh t k).1
        (A.toAdjSmooth.isTestVec_Fadj hh s k).1 1 (-1) u θ
      have e : Ito.dθ (fun u θ => Gdiff A.toAdjSmooth h t s u k θ) u θ =
          Ito.dθ (Ito.comb 1 (-1) (fun u θ => A.toAdjSmooth.Fadj h t u k θ)
            (fun u θ => A.toAdjSmooth.Fadj h s u k θ)) u θ := rfl
      rw [e, this]
      have e1 : Ito.dθ (fun u θ => A.toAdjSmooth.Fadj h t u k θ) u θ =
          Ito.dθ (fun t θ => A.adjFun h t k θ) (((s : ℝ) - u) + ρ) θ := by
        show Ito.dθ (fun t θ => A.adjFun h t k θ) ((t : ℝ) - u) θ = _
        congr 1; rw [hρ]; ring
      have e2 : Ito.dθ (fun u θ => A.toAdjSmooth.Fadj h s u k θ) u θ =
          Ito.dθ (fun t θ => A.adjFun h t k θ) ((s : ℝ) - u) θ := rfl
      rw [e1, e2]; ring
    rw [hd]
    have hb := A.sup_incr h hh _ ρ hτ hρ0 k θ
    have hsq : (Ito.dθ (fun t θ => A.adjFun h t k θ) (((s : ℝ) - u) + ρ) θ -
          Ito.dθ (fun t θ => A.adjFun h t k θ) ((s : ℝ) - u) θ) ^ 2 ≤
        (A.Cinc * ρ ^ (1 / 8 : ℝ) * ((s : ℝ) - u) ^ (-(7 / 16 : ℝ)) * ‖funH P 1 h hh‖) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hb 2
    refine hsq.trans_eq ?_
    simp only [hG]
    have e3 : (ρ ^ (1 / 8 : ℝ)) ^ 2 = ρ ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hρ0]; norm_num
    have e4 : (((s : ℝ) - u) ^ (-(7 / 16 : ℝ))) ^ 2 = ((s : ℝ) - u) ^ (-(7 / 8 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hτ.le]; norm_num
    rw [mul_pow, mul_pow, mul_pow, e3, e4]
    ring


/-! ## The moment bound for one test function -/

/-- The constant of the bracket bounds (depends only on `A`, `T`). -/
def momK (A : AdjSup I) (T : ℝ) : ℝ :=
  2 * A.toAdjSmooth.supC ^ 2 * (T ^ ((1 : ℝ) - 1 / 4) + T ^ ((3 / 8 : ℝ) - 1 / 4) / (3 / 8)) +
    A.Cinc ^ 2 * (T ^ (1 / 8 : ℝ) / (1 / 8))

lemma momK_pos (A : AdjSup I) {T : ℝ} (hT : 0 < T) : 0 < momK A T := by
  have := A.toAdjSmooth.supC_pos
  have := A.Cinc_pos
  unfold momK; positivity

/-- **Moments of `Z_t(h) - Z_s(h)` for one test function `h`** (item 2 of block D5;
[LP, eq. `eq:Znttss` with `ε = 1/8`, `s' = s`, `t' = t`]): if `T ≥ t`, every class has at least
`cN` rotators and `V = κ/(cN) · ‖h‖_1² (t-s)^{1/4}`, then
`E|Z_t(h) - Z_s(h)|^{2n} ≤ 2^{2n} · 2 e^{1/2} (2n)! · 2 V^n`. -/
theorem moment_Zh {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : ParticleSystem P δ w N μ} (I' : Ito.ItoInterface S) {T : ℝ} (hT : 0 < T) {c : ℝ}
    (hc : 0 < c) (hN : 0 < N) (hcls : ∀ k, c * N ≤ classCount P w N k)
    {h : Idx P.d → ℝ → ℝ} (hh : SmoothPer P h) (hη : 0 < ‖funH P 1 h hh‖) {s t : ℝ≥0} (hst : s < t)
    (htT : (t : ℝ) ≤ T) (n : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (|Zproc A.toAdjSmooth S h t ω - Zproc A.toAdjSmooth S h s ω| ^ (2 * n)) ∂μ ≤
      ENNReal.ofReal (2 ^ (2 * n) * (2 * Real.exp (1 / 2) * (2 * n).factorial *
        (2 * (momK A T / (c * N) * ‖funH P 1 h hh‖ ^ 2 * ((t : ℝ) - s) ^ (1 / 4 : ℝ)) ^ n))) := by
  set η := ‖funH P 1 h hh‖ with hηdef
  set ρ : ℝ := (t : ℝ) - s with hρ
  have hst' : (s : ℝ) < t := by exact_mod_cast hst
  have hρ0 : 0 < ρ := by rw [hρ]; linarith
  have hρT : ρ ≤ T := by rw [hρ]; linarith [NNReal.coe_nonneg s]
  have hsT : (s : ℝ) ≤ T := by linarith
  have hcN : 0 < c * (N : ℝ) := by positivity
  have hK := momK_pos A hT
  set V : ℝ := momK A T / (c * N) * η ^ 2 * ρ ^ (1 / 4 : ℝ) with hV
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
  have hη2 : 0 ≤ η ^ 2 := sq_nonneg _
  -- bounds on the brackets
  have hb2 : ∀ x : ℝ≥0 → Fin N → ℝ, Ito.brPath P w N (A.toAdjSmooth.Fadj h t) x t -
      Ito.brPath P w N (A.toAdjSmooth.Fadj h t) x s ≤ V := by
    intro x
    refine (brPath_Fadj_le A hh x hst.le).trans ?_
    have hX : 2 * A.toAdjSmooth.supC ^ 2 * η ^ 2 * (ρ + ρ ^ (3 / 8 : ℝ) / (3 / 8)) ≤
        2 * A.toAdjSmooth.supC ^ 2 * (T ^ ((1 : ℝ) - 1 / 4) + T ^ ((3 / 8 : ℝ) - 1 / 4) / (3 / 8)) *
          η ^ 2 * ρ ^ (1 / 4 : ℝ) := by
      have : ρ + ρ ^ (3 / 8 : ℝ) / (3 / 8) ≤ (T ^ ((1 : ℝ) - 1 / 4) +
          T ^ ((3 / 8 : ℝ) - 1 / 4) / (3 / 8)) * ρ ^ (1 / 4 : ℝ) := by
        rw [add_mul, div_mul_eq_mul_div]; gcongr
      calc _ ≤ 2 * A.toAdjSmooth.supC ^ 2 * η ^ 2 * ((T ^ ((1 : ℝ) - 1 / 4) +
          T ^ ((3 / 8 : ℝ) - 1 / 4) / (3 / 8)) * ρ ^ (1 / 4 : ℝ)) := by gcongr
        _ = _ := by ring
    have hX0 : 0 ≤ 2 * A.toAdjSmooth.supC ^ 2 * η ^ 2 * (ρ + ρ ^ (3 / 8 : ℝ) / (3 / 8)) := by
      positivity
    have hY : 2 * A.toAdjSmooth.supC ^ 2 * (T ^ ((1 : ℝ) - 1 / 4) +
        T ^ ((3 / 8 : ℝ) - 1 / 4) / (3 / 8)) * η ^ 2 * ρ ^ (1 / 4 : ℝ) ≤ momK A T * η ^ 2 * ρ ^ (1 / 4 : ℝ) := by
      unfold momK
      have : 0 ≤ A.Cinc ^ 2 * (T ^ (1 / 8 : ℝ) / (1 / 8)) := by positivity
      gcongr
      linarith
    calc _ ≤ 1 / (c * N) * (momK A T * η ^ 2 * ρ ^ (1 / 4 : ℝ)) := by
          refine mul_le_mul hSle ?_ hX0 (by positivity)
          exact hX.trans (by linarith [hY])
      _ = V := by rw [hV]; field_simp
  have hb1 : ∀ x : ℝ≥0 → Fin N → ℝ, Ito.brPath P w N (Gdiff A.toAdjSmooth h t s) x s ≤ V := by
    intro x
    refine (brPath_Gdiff_le A hh x hst.le).trans ?_
    have hX0 : 0 ≤ A.Cinc ^ 2 * η ^ 2 * ρ ^ (1 / 4 : ℝ) * ((s : ℝ) ^ (1 / 8 : ℝ) / (1 / 8)) := by
      positivity
    have hX : A.Cinc ^ 2 * η ^ 2 * ρ ^ (1 / 4 : ℝ) * ((s : ℝ) ^ (1 / 8 : ℝ) / (1 / 8)) ≤
        A.Cinc ^ 2 * (T ^ (1 / 8 : ℝ) / (1 / 8)) * η ^ 2 * ρ ^ (1 / 4 : ℝ) := by
      calc _ ≤ A.Cinc ^ 2 * η ^ 2 * ρ ^ (1 / 4 : ℝ) * (T ^ (1 / 8 : ℝ) / (1 / 8)) := by gcongr
        _ = _ := by ring
    have hY : A.Cinc ^ 2 * (T ^ (1 / 8 : ℝ) / (1 / 8)) * η ^ 2 * ρ ^ (1 / 4 : ℝ) ≤
        momK A T * η ^ 2 * ρ ^ (1 / 4 : ℝ) := by
      unfold momK
      have : 0 ≤ 2 * A.toAdjSmooth.supC ^ 2 * (T ^ ((1 : ℝ) - 1 / 4) +
          T ^ ((3 / 8 : ℝ) - 1 / 4) / (3 / 8)) := by positivity
      gcongr
      linarith
    calc _ ≤ 1 / (c * N) * (momK A T * η ^ 2 * ρ ^ (1 / 4 : ℝ)) := by
          refine mul_le_mul hSle ?_ hX0 (by positivity)
          exact hX.trans hY
      _ = V := by rw [hV]; field_simp
  have := moment_Zdiff A.toAdjSmooth I' hh hst.le hV0 hV0
    (fun ω => hb1 _) (fun ω => hb2 _) n
  refine this.trans_eq ?_
  congr 2
  ring

end sup

end Moments
end Kuramoto
