module

public import KuramotoLean.T3.MildWeak
public import KuramotoLean.MainTheorem

/-!
# T3-4: assembly of `PDETheory` from T1 (Luçon–Poquet §7 step 1)

* the a priori coefficient bound `IsMildFP.bd` of the PDE path (variation of constants);
* `pdeTheory`: the `PDETheory` structure for any `LinearAt`.
-/

@[expose] public section

noncomputable section

namespace Kuramoto
namespace T3
namespace Asm

open Set MeasureTheory Filter Topology intervalIntegral
open Kuramoto.T3.MF
open scoped NNReal

variable {P : Params}

/-- Constant in the a priori bound `|pA u k m| ≤ 1 + c m ‖u‖`. -/
def cPA (P : Params) : ℝ := 2 * Real.pi * ∑ k : Idx P.d, (Real.sqrt (P.lam k))⁻¹

lemma cPA_nonneg (P : Params) : 0 ≤ cPA P := by
  unfold cPA
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => by positivity)

lemma norm_pA_le (u : Hd P) (k : Idx P.d) (m : ℕ) : ‖pA P u k m‖ ≤ 1 + cPA P * m * ‖u‖ := by
  have h0 := cPA_nonneg P
  cases m with
  | zero => simp [pA_zero]
  | succ n =>
    rw [pA_succ, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    have h1 : ‖Hd.coeff P (-1) u k n‖ ≤ (Real.sqrt (P.lam k))⁻¹ * (n + 1) * ‖u‖ := by
      unfold Hd.coeff Kuramoto.coeff
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_pos (inv_pos.2 (Real.sqrt_pos.2 (P.lam_pos k))),
        abs_of_pos (Real.rpow_pos_of_pos (freq_pos n) _)]
      have hf : freq n ^ (-(-1 : ℝ)) = n + 1 := by
        rw [neg_neg, Real.rpow_one]; rfl
      rw [hf]
      have h2 : ‖(WithLp.ofLp u k : L2) n‖ ≤ ‖u‖ :=
        (lp.norm_apply_le_norm (by norm_num) _ n).trans (PiLp.norm_apply_le u k)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by positivity)) (by positivity)
    have h3 : (Real.sqrt (P.lam k))⁻¹ ≤ ∑ k : Idx P.d, (Real.sqrt (P.lam k))⁻¹ :=
      Finset.single_le_sum (f := fun k : Idx P.d => (Real.sqrt (P.lam k))⁻¹)
        (fun k _ => by positivity) (Finset.mem_univ k)
    have h4 : 2 * Real.pi * ‖Hd.coeff P (-1) u k n‖ ≤ cPA P * ((n + 1 : ℕ) : ℝ) * ‖u‖ := by
      calc _ ≤ 2 * Real.pi * ((Real.sqrt (P.lam k))⁻¹ * (n + 1) * ‖u‖) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ 2 * Real.pi * ((∑ k : Idx P.d, (Real.sqrt (P.lam k))⁻¹) * (n + 1) * ‖u‖) := by gcongr
        _ = _ := by unfold cPA; push_cast; ring
    linarith

lemma continuousOn_pA' {p : ℝ → Hd P} {S : Set ℝ} (hp : ContinuousOn p S) (k : Idx P.d) (m : ℕ) :
    ContinuousOn (fun t => pA P (p t) k m) S := by
  cases m with
  | zero => simp [pA_zero]; exact continuousOn_const
  | succ n =>
    simp only [pA_succ]
    exact continuousOn_const.mul ((continuous_coeff (-1) k n).comp_continuousOn hp)

/-- Converse of `ode_of_mild`: a continuous solution of the integral equation is given by the
variation-of-constants formula. -/
lemma mild_of_int {g q : ℝ → ℂ} {T : ℝ} (hT : 0 ≤ T) (hg : ContinuousOn g (Icc 0 T))
    (hq : ContinuousOn q (Icc 0 T)) (a : ℝ) (q0 : ℂ)
    (h : ∀ t ∈ Icc 0 T, q t = q0 + ∫ s in (0 : ℝ)..t, (-(a : ℂ) * q s + g s)) :
    ∀ t ∈ Icc 0 T, q t = Real.exp (-(a * t)) • q0 +
      ∫ s in (0 : ℝ)..t, Real.exp (-(a * (t - s))) • g s := by
  set f : ℝ → ℂ := fun s => -(a : ℂ) * q s + g s with hf
  have hfc : ContinuousOn f (Icc 0 T) := (continuousOn_const.mul hq).add hg
  have hq0 : q 0 = q0 := by simpa using h 0 ⟨le_rfl, hT⟩
  have hqd : ∀ x ∈ Ico 0 T, HasDerivWithinAt q (f x) (Ici x) x := by
    intro x hx
    have h1 := hasDerivWithinAt_integral hfc hx q0
    exact h1.congr_of_eventuallyEq
      (by filter_upwards [Icc_mem_nhdsGE_of_mem hx] with u hu using h u hu)
      (h x ⟨hx.1, hx.2.le⟩)
  set Q : ℝ → ℂ := fun t => Real.exp (a * t) • q t with hQ
  have hgc : ContinuousOn (fun s => Real.exp (a * s) • g s) (Icc 0 T) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.smul hg
  have hQc : ContinuousOn Q (Icc 0 T) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.smul hq
  have hQd : ∀ x ∈ Ico 0 T, HasDerivWithinAt Q (Real.exp (a * x) • g x) (Ici x) x := by
    intro x hx
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (a * t)) (Real.exp (a * x) * a) x := by
      have := ((hasDerivAt_id x).const_mul a).exp
      simpa using this
    have h3 := h2.hasDerivWithinAt.smul (hqd x hx)
    refine h3.congr_deriv ?_
    simp only [hf, Complex.real_smul, Complex.ofReal_mul]
    ring
  intro t ht
  have hint : IntervalIntegrable (fun s => Real.exp (a * s) • g s) volume 0 t :=
    (hgc.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1
    (hQc.mono (Icc_subset_Icc_right ht.2))
    (fun x hx => (hQd x ⟨hx.1.le, hx.2.trans_le ht.2⟩).mono Ioi_subset_Ici_self) hint
  have hQ0 : Q 0 = q0 := by simp [hQ, hq0]
  have hqt : q t = Real.exp (-(a * t)) • Q t := by
    simp only [hQ, smul_smul, ← Real.exp_add]; simp
  have e : (∫ s in (0 : ℝ)..t, Real.exp (-(a * (t - s))) • g s) =
      Real.exp (-(a * t)) • ∫ s in (0 : ℝ)..t, Real.exp (a * s) • g s := by
    rw [← intervalIntegral.integral_smul]
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [smul_smul, ← Real.exp_add]
    congr 2; ring
  rw [e, hFTC, hqt, hQ0, smul_sub]
  abel

/-- A priori bound on the nonlinearity: if `‖A k j‖ ≤ B (j+1)` for all `j`, then `‖nl A k m‖ ≤ Anl m²`
for `m ≥ 1`. -/
lemma norm_nl_le (δ : ℝ) {B : ℝ} (hB : 0 ≤ B) {A : Coef P} (hA : ∀ k (j : ℕ), ‖A k j‖ ≤ B * (j + 1))
    (k : Idx P.d) {m : ℕ} (hm : 1 ≤ m) :
    ‖nl P δ P.lam A k m‖ ≤ (3 * B * (∑ k : Idx P.d, |δ * P.ω k| + 2 * (|P.K| * (2 * B)))) * (m : ℝ) ^ 2 := by
  have hl0 : ∀ i, 0 ≤ P.lam i := fun i => (P.lam_pos i).le
  have hA1 : ∀ i (j : ℕ), ‖(fun (i : Idx P.d) (_ : ℕ) => A i 1) i j‖ ≤ 2 * B := fun i j => by
    have := hA i 1; simp only [Nat.cast_one] at this; simpa [mul_comm] using (this.trans (by linarith))
  have hcm : ‖cMin P P.lam A‖ ≤ |P.K| * (2 * B) :=
    norm_cMin_le (A := fun i _ => A i 1) hl0 P.sum_lam hA1
  have hcp : ‖cPlu P P.lam A‖ ≤ |P.K| * (2 * B) :=
    norm_cPlu_le (A := fun i _ => A i 1) hl0 P.sum_lam hA1
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  set κ := |P.K| * (2 * B) with hκ
  have hκ0 : 0 ≤ κ := by positivity
  set Om := ∑ k : Idx P.d, |δ * P.ω k| with hOm
  have hOk : |δ * P.ω k| ≤ Om :=
    Finset.single_le_sum (f := fun k : Idx P.d => |δ * P.ω k|) (fun k _ => abs_nonneg _)
      (Finset.mem_univ k)
  have hOm0 : 0 ≤ Om := (abs_nonneg _).trans hOk
  have a0 : ‖A k m‖ ≤ B * (m + 1) := hA k m
  have a1 : ‖A k (m - 1)‖ ≤ B * (m + 1) := by
    refine (hA k (m - 1)).trans ?_
    have : ((m - 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.sub_le m 1
    nlinarith
  have a2 : ‖A k (m + 1)‖ ≤ B * (m + 2) := by
    have := hA k (m + 1); push_cast at this; linarith
  have hfl : ‖flux P δ P.lam A k m‖ ≤ B * (m + 2) * (Om + 2 * κ) := by
    unfold flux
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add_left (norm_add_le _ _) _).trans ?_
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have t1 : |δ * P.ω k| * ‖A k m‖ ≤ Om * (B * (m + 2)) :=
      mul_le_mul hOk (a0.trans (by nlinarith)) (norm_nonneg _) hOm0
    have t2 : ‖cMin P P.lam A‖ * ‖A k (m - 1)‖ ≤ κ * (B * (m + 2)) :=
      mul_le_mul hcm (a1.trans (by nlinarith)) (norm_nonneg _) hκ0
    have t3 : ‖cPlu P P.lam A‖ * ‖A k (m + 1)‖ ≤ κ * (B * (m + 2)) :=
      mul_le_mul hcp a2 (norm_nonneg _) hκ0
    nlinarith
  unfold nl
  rw [norm_mul, norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_natCast]
  calc (m : ℝ) * ‖flux P δ P.lam A k m‖ ≤ m * (B * (m + 2) * (Om + 2 * κ)) :=
        mul_le_mul_of_nonneg_left hfl (by positivity)
    _ ≤ m * (B * (3 * m) * (Om + 2 * κ)) := by
        gcongr
        linarith
    _ = _ := by ring

/-- **Uniform coefficient bound** (variation of constants). A continuous path in `Hd` satisfying the
weak coefficient ODE, whose initial coefficients are `≤ 1`, has uniformly bounded coefficients. -/
theorem bd_of_weak {δ s : ℝ} (hs : 0 ≤ s) {p : ℝ → Hd P} (hc : ContinuousOn p (Icc 0 s))
    (h0 : ∀ k m, ‖pA P (p 0) k m‖ ≤ 1)
    (hw : ∀ (k : Idx P.d) (m : ℕ), 1 ≤ m → ∀ t ∈ Icc 0 s,
      pA P (p t) k m = pA P (p 0) k m + ∫ u in (0 : ℝ)..t,
        (-(((m : ℝ) ^ 2 / 2 : ℝ) : ℂ) * pA P (p u) k m + nl P δ P.lam (pA P (p u)) k m)) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ t ∈ Icc 0 s, ∀ k m, ‖pA P (p t) k m‖ ≤ M := by
  obtain ⟨R0, hR0⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  set R := max R0 0 with hR
  have hRp : ∀ t ∈ Icc 0 s, ‖p t‖ ≤ R := fun t ht => (hR0 t ht).trans (le_max_left _ _)
  have hc0 := cPA_nonneg P
  set B := 1 + cPA P * R with hB
  have hB0 : 0 ≤ B := by positivity
  have hA : ∀ t ∈ Icc 0 s, ∀ k (j : ℕ), ‖pA P (p t) k j‖ ≤ B * (j + 1) := by
    intro t ht k j
    refine (norm_pA_le _ k j).trans ?_
    have h1 : cPA P * j * ‖p t‖ ≤ cPA P * j * R :=
      mul_le_mul_of_nonneg_left (hRp t ht) (by positivity)
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have h2 : 0 ≤ cPA P * R := by positivity
    rw [hB]; nlinarith
  set Anl := 3 * B * (∑ k : Idx P.d, |δ * P.ω k| + 2 * (|P.K| * (2 * B))) with hAnl
  have hAnl0 : 0 ≤ Anl := by
    rw [hAnl]
    have : 0 ≤ ∑ k : Idx P.d, |δ * P.ω k| := Finset.sum_nonneg fun k _ => abs_nonneg _
    positivity
  refine ⟨1 + 2 * Anl, by linarith, fun t ht k m => ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [pA_zero]; positivity
  have hm1 : 1 ≤ m := hm
  set a : ℝ := (m : ℝ) ^ 2 / 2 with ha
  have ha0 : 0 ≤ a := by positivity
  set g : ℝ → ℂ := fun u => nl P δ P.lam (pA P (p u)) k m with hg
  have hgc : ContinuousOn g (Icc 0 s) :=
    continuousOn_nl δ P.lam (fun i j => continuousOn_pA' hc i j) k m
  have hqc : ContinuousOn (fun u => pA P (p u) k m) (Icc 0 s) := continuousOn_pA' hc k m
  have hmild := mild_of_int hs hgc hqc a (pA P (p 0) k m) (hw k m hm1) t ht
  have hgb : ∀ u ∈ Icc 0 s, ‖g u‖ ≤ Anl * (m : ℝ) ^ 2 := fun u hu =>
    norm_nl_le δ hB0 (hA u hu) k hm1
  rw [hmild]
  have h1 : ‖Real.exp (-(a * t)) • pA P (p 0) k m‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have : Real.exp (-(a * t)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [ht.1])
    calc _ ≤ 1 * 1 := mul_le_mul this (h0 k m) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have h2 : ‖∫ u in (0 : ℝ)..t, Real.exp (-(a * (t - u))) • g u‖ ≤ 2 * Anl := by
    have hle : ‖∫ u in (0 : ℝ)..t, Real.exp (-(a * (t - u))) • g u‖ ≤
        ∫ u in (0 : ℝ)..t, Anl * (m : ℝ) ^ 2 * Real.exp (-(a * (t - u))) := by
      refine intervalIntegral.norm_integral_le_of_norm_le ht.1
        (Eventually.of_forall fun u hu => ?_)
        ((by fun_prop : Continuous fun u : ℝ => Anl * (m : ℝ) ^ 2 * Real.exp (-(a * (t - u)))).intervalIntegrable 0 t)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_comm]
      exact mul_le_mul_of_nonneg_right (hgb u ⟨hu.1.le, hu.2.trans ht.2⟩) (Real.exp_pos _).le
    refine hle.trans ?_
    rw [intervalIntegral.integral_const_mul]
    have hk := integral_kernel a t
    have : (m : ℝ) ^ 2 * ∫ u in (0 : ℝ)..t, Real.exp (-(a * (t - u))) = 2 * (1 - Real.exp (-(a * t))) := by
      have : (m : ℝ) ^ 2 = 2 * a := by rw [ha]; ring
      rw [this, mul_assoc, hk]
    have hx : Real.exp (-(a * t)) > 0 := Real.exp_pos _
    calc Anl * (m : ℝ) ^ 2 * ∫ u in (0 : ℝ)..t, Real.exp (-(a * (t - u)))
        = Anl * (2 * (1 - Real.exp (-(a * t)))) := by rw [mul_assoc, this]
      _ ≤ 2 * Anl := by nlinarith
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ 1 + 2 * Anl := add_le_add h1 h2

lemma continuous_pA (k : Idx P.d) (m : ℕ) : Continuous fun u : Hd P => pA P u k m := by
  cases m with
  | zero => simp [pA_zero]; exact continuous_const
  | succ n =>
    simp only [pA_succ]
    exact continuous_const.mul (continuous_coeff (-1) k n)

section Init

variable {δ : ℝ} {w : ℕ → Idx P.d} {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ]

/-- The coefficients of the initial datum `p₀` are `≤ 1`: `p₀` is the limit in probability of
empirical measures, whose coefficients are `≤ 1`. -/
lemma init_bd (hw : Admissible P w) (S : ∀ N : ℕ, ParticleSystem P δ w N μ) (p0 : Hd P)
    (hconv : ∀ ε > 0, Tendsto (fun N : ℕ => μ.real {ω | ε ≤ ‖muN (S N) 0 ω - p0‖}) atTop (𝓝 0))
    (k : Idx P.d) (m : ℕ) : ‖pA P p0 k m‖ ≤ 1 := by
  by_contra hcon
  have hlt : 1 < ‖pA P p0 k m‖ := not_le.1 hcon
  have hopen : IsOpen {u : Hd P | 1 < ‖pA P u k m‖} :=
    isOpen_lt continuous_const (continuous_pA k m).norm
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen p0 hlt
  have h1 : ∀ᶠ N : ℕ in atTop, μ.real {ω | ε ≤ ‖muN (S N) 0 ω - p0‖} < 1 :=
    (hconv ε hε).eventually (gt_mem_nhds one_pos)
  obtain ⟨N, hN1, hN2⟩ := (h1.and (eventually_classCount_pos P w hw)).exists
  have : ∃ ω, ‖muN (S N) 0 ω - p0‖ < ε := by
    by_contra hno
    push_neg at hno
    have : {ω | ε ≤ ‖muN (S N) 0 ω - p0‖} = Set.univ := Set.eq_univ_of_forall hno
    rw [this] at hN1
    simp at hN1
  obtain ⟨ω, hω⟩ := this
  have hmem : muN (S N) 0 ω ∈ Metric.ball p0 ε := by
    rw [Metric.mem_ball, dist_eq_norm, ← norm_neg, neg_sub]
    simpa [norm_sub_rev] using hω
  have := hball hmem
  simp only [Set.mem_setOf_eq] at this
  unfold muN at this
  rw [dif_pos hN2] at this
  exact absurd (norm_pA_toHd _ k m) (not_le.2 this)

/-- `MF.muN` (indexed by `ℝ≥0`) is `muN` (indexed by `ℝ`). -/
lemma muN_MF (S : ParticleSystem P δ w N μ) (t : ℝ≥0) (ω : Ω) :
    MF.muN S t ω = muN S (t : ℝ) ω := by
  unfold MF.muN muN
  simp [Real.toNNReal_coe]

end Init

section Build

variable {δ r : ℝ} {hr : SelfCons P δ r} (LA : LinearAt P δ r hr)

/-- `det_step1` with the PDE-path structure retained. -/
theorem det_step1' : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ (sol : Hd P → ℝ → Hd P) (θ0 : Hd P → ℝ)
    (s1 : Hd P → ℝ → ℝ), (∀ p0 ε, 0 ≤ s1 p0 ε) ∧
    ∀ p0 : Hd P, (∃ ψ, ‖p0 - rotH P ψ LA.Q.q0‖ ≤ ε₀) →
      Continuous (sol p0) ∧ sol p0 0 = p0 ∧
      (∃ (ψ0 : ℝ) (ψs : ℕ → ℝ), Stab.IsPDEPath LA ψ0 p0 (sol p0) ψs) ∧
      ∀ ε, 0 < ε → ∀ t, s1 p0 ε ≤ t → ‖sol p0 t - rotH P (θ0 p0) LA.Q.q0‖ ≤ ε := by
  obtain ⟨ε₀, hε₀, C, γ, hC, hγ, H⟩ := T3.stability LA
  have : ∀ p0 : Hd P, ∃ (p : ℝ → Hd P) (θ : ℝ), (∃ ψ, ‖p0 - rotH P ψ LA.Q.q0‖ ≤ ε₀) →
      Continuous p ∧ p 0 = p0 ∧ (∃ (ψ0 : ℝ) (ψs : ℕ → ℝ), Stab.IsPDEPath LA ψ0 p0 p ψs) ∧
      ∀ t, 0 ≤ t → ‖p t - rotH P θ LA.Q.q0‖ ≤ C * Real.exp (-(γ * t)) * ε₀ := by
    intro p0
    by_cases h : ∃ ψ, ‖p0 - rotH P ψ LA.Q.q0‖ ≤ ε₀
    · obtain ⟨ψ, hψ⟩ := h
      obtain ⟨p, θ, ψs, hc, hp, hd, -, -⟩ := H ψ p0 hψ
      refine ⟨p, θ, fun _ => ⟨hc, hp.zero, ⟨ψ, ψs, hp⟩, fun t ht => (hd t ht).trans ?_⟩⟩
      have := mul_le_mul_of_nonneg_left hψ (mul_nonneg hC.le (Real.exp_pos (-(γ * t))).le)
      linarith
    · exact ⟨fun _ => p0, 0, fun h' => absurd h' h⟩
  choose sol θ0 Hs using this
  refine ⟨ε₀, hε₀, sol, θ0, fun _ ε => max 0 (Real.log (C * ε₀ / ε) / γ), fun _ _ => le_max_left _ _,
    fun p0 hp0 => ⟨(Hs p0 hp0).1, (Hs p0 hp0).2.1, (Hs p0 hp0).2.2.1, fun ε hε t ht => ?_⟩⟩
  have ht0 : 0 ≤ t := (le_max_left _ _).trans ht
  refine ((Hs p0 hp0).2.2.2 t ht0).trans ?_
  have hA : 0 < C * ε₀ / ε := by positivity
  have h1 : Real.log (C * ε₀ / ε) ≤ γ * t := by
    have : Real.log (C * ε₀ / ε) / γ ≤ t := (le_max_right _ _).trans ht
    rw [div_le_iff₀ hγ] at this; linarith
  have h2 : Real.exp (-(γ * t)) ≤ ε / (C * ε₀) := by
    have : Real.exp (-(γ * t)) ≤ Real.exp (-Real.log (C * ε₀ / ε)) :=
      Real.exp_le_exp.2 (by linarith)
    rw [Real.exp_neg (Real.log (C * ε₀ / ε)), Real.exp_log hA, inv_div] at this
    exact this
  calc C * Real.exp (-(γ * t)) * ε₀ ≤ C * (ε / (C * ε₀)) * ε₀ := by gcongr
    _ = ε := by field_simp

/-- **`PDETheory` from T1** (existence). -/
theorem pdeTheory_nonempty.{u} : Nonempty (PDETheory.{u} LA) := by
  obtain ⟨ε₀, hε₀, sol, θ0, s1, hs1nn, hs1⟩ := det_step1' LA
  refine ⟨{ ε₀ := ε₀
            ε₀_pos := hε₀
            θ0 := θ0
            s₁ := (fun p0 ε => s1 p0 (ε / 2))
            s₁_nonneg := (fun p0 ε => hs1nn p0 _)
            step1 := ?_ }⟩
  intro Ω _ μ _ w hw S p0 hnear hconv ε₁ hε₁
  obtain ⟨hc, h0, ⟨ψ0, ψs, hP⟩, hdec⟩ := hs1 p0 hnear
  set s := s1 p0 (ε₁ / 2) with hs
  have hs0 : 0 ≤ s := hs1nn p0 _
  have hweak : ∀ (k : Idx P.d) (m : ℕ), 1 ≤ m → ∀ t ∈ Icc 0 s,
      pA P (sol p0 t) k m = pA P (sol p0 0) k m + ∫ u in (0 : ℝ)..t,
        (-(((m : ℝ) ^ 2 / 2 : ℝ) : ℂ) * pA P (sol p0 u) k m +
          nl P δ P.lam (pA P (sol p0 u)) k m) :=
    fun k m hm t ht => pdePath_weak_coef LA hP hc k m hm t ht.1
  have hinit0 : ∀ k m, ‖pA P (sol p0 0) k m‖ ≤ 1 := by
    rw [h0]; exact init_bd hw S p0 hconv
  have hp : IsMildFP P δ s (sol p0) :=
    ⟨hc.continuousOn, bd_of_weak hs0 hc.continuousOn hinit0 hweak, hweak⟩
  have e0 : ∀ N ω, MF.muN (S N) 0 ω = muN (S N) 0 ω := fun N ω => by
    simpa using muN_MF (S N) 0 ω
  have hinit : ∀ ε > 0, Tendsto (fun N => μ {ω | ε < ‖MF.muN (S N) 0 ω - sol p0 0‖}) atTop (𝓝 0) := by
    intro ε hε
    rw [h0]
    simp only [e0]
    have h1 := ENNReal.tendsto_ofReal (hconv ε hε)
    rw [ENNReal.ofReal_zero] at h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => bot_le)
      (fun N => ?_)
    calc μ {ω | ε < ‖muN (S N) 0 ω - p0‖} ≤ μ {ω | ε ≤ ‖muN (S N) 0 ω - p0‖} :=
          measure_mono (fun ω (hω : ε < ‖muN (S N) 0 ω - p0‖) => (le_of_lt hω : ε ≤ ‖muN (S N) 0 ω - p0‖))
      _ = _ := (ofReal_measureReal (measure_ne_top _ _)).symm
  have hmf := MF.mean_field hw S hs0 hp hinit (half_pos hε₁)
  have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hmf
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using h2)
    (fun N => measureReal_nonneg) (fun N => ?_)
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_)
  intro ω hω
  have hq := hdec (ε₁ / 2) (half_pos hε₁) s le_rfl
  have hcoe : ((s.toNNReal : NNReal) : ℝ) = s := Real.coe_toNNReal s hs0
  refine ⟨s, ⟨hs0, le_rfl⟩, ?_⟩
  simp only [Set.mem_setOf_eq] at hω ⊢
  rw [muN_MF, hcoe]
  have := norm_sub_le_norm_sub_add_norm_sub (muN (S N) s ω) (sol p0 s) (rotH P (θ0 p0) LA.Q.q0)
  linarith

/-- **`PDETheory` from T1.** -/
def pdeTheory.{u} : PDETheory.{u} LA := Classical.choice (pdeTheory_nonempty LA)

end Build

end Asm
end T3
end Kuramoto
