module

public import KuramotoLean.T2.Corollaries
public import KuramotoLean.NoiseMoments
public import KuramotoLean.Doob
public import KuramotoLean.WeakForm
public import KuramotoLean.Empirical
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public section

noncomputable section

namespace Kuramoto.T3.MF

open Set MeasureTheory intervalIntegral Filter Topology
open scoped ComplexConjugate NNReal

/-- Right derivative of `u ↦ c + ∫₀ᵘ f` at points of `[0,T)`, for `f` continuous on `[0,T]`. -/
lemma hasDerivWithinAt_integral {f : ℝ → ℂ} {T : ℝ} (hf : ContinuousOn f (Icc 0 T)) {t : ℝ}
    (ht : t ∈ Ico 0 T) (c : ℂ) :
    HasDerivWithinAt (fun u => c + ∫ s in (0 : ℝ)..u, f s) (f t) (Ici t) t := by
  have hint : IntervalIntegrable f volume 0 t :=
    (hf.mono (Icc_subset_Icc_right ht.2.le)).intervalIntegrable_of_Icc ht.1
  have hI : Icc 0 T ∈ 𝓝[>] t := Icc_mem_nhdsGT_of_mem ht
  have hmeas : StronglyMeasurableAtFilter f (𝓝[>] t) volume := by
    have h1 := hf.stronglyMeasurableAtFilter_nhdsWithin (μ := volume) measurableSet_Icc t
    exact h1.filter_mono (nhdsWithin_le_of_mem hI)
  have hcont : ContinuousWithinAt f (Ioi t) t :=
    (hf.continuousWithinAt ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin hI
  have := intervalIntegral.integral_hasDerivWithinAt_right (a := 0) (b := t) (s := Ici t)
    (t := Ioi t) hint hmeas hcont
  exact this.const_add c

lemma contOn_primitive {f : ℝ → ℂ} {T : ℝ} (hT : 0 ≤ T) (hf : ContinuousOn f (Icc 0 T)) :
    ContinuousOn (fun t => ∫ s in (0 : ℝ)..t, f s) (Icc 0 T) := by
  have := intervalIntegral.continuousOn_primitive_interval (a := 0) (b := T) (μ := volume) (f := f)
    (by rw [uIcc_of_le hT]; exact hf.integrableOn_Icc)
  rwa [uIcc_of_le hT] at this

/-- Variation of constants: a function given by the mild formula solves the integral equation. -/
lemma ode_of_mild {g : ℝ → ℂ} {T : ℝ} (hT : 0 ≤ T) (hg : ContinuousOn g (Icc 0 T)) (a : ℝ)
    (q0 : ℂ) {q : ℝ → ℂ}
    (hq : ∀ t ∈ Icc 0 T, q t = Real.exp (-(a * t)) • q0 +
      ∫ s in (0 : ℝ)..t, Real.exp (-(a * (t - s))) • g s) :
    ∀ t ∈ Icc 0 T, q t = q0 + ∫ s in (0 : ℝ)..t, (-(a : ℂ) * q s + g s) := by
  set f : ℝ → ℂ := fun s => Real.exp (a * s) • g s with hf
  have hfc : ContinuousOn f (Icc 0 T) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.smul hg
  set H : ℝ → ℂ := fun t => q0 + ∫ s in (0 : ℝ)..t, f s with hH
  set Q : ℝ → ℂ := fun t => Real.exp (-(a * t)) • H t with hQ
  have hQq : ∀ t ∈ Icc 0 T, q t = Q t := by
    intro t ht
    rw [hq t ht, hQ, hH]
    simp only [smul_add]
    congr 1
    rw [← intervalIntegral.integral_smul]
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [hf, smul_smul, ← Real.exp_add]
    congr 2; ring
  have hHc : ContinuousOn H (Icc 0 T) := continuousOn_const.add (contOn_primitive hT hfc)
  have hQc : ContinuousOn Q (Icc 0 T) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn.smul hHc
  have hQd : ∀ x ∈ Ico 0 T, HasDerivWithinAt Q (-(a : ℂ) * Q x + g x) (Ici x) x := by
    intro x hx
    have h1 : HasDerivWithinAt H (f x) (Ici x) x := hasDerivWithinAt_integral hfc hx q0
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-(a * t))) (Real.exp (-(a * x)) * (-a)) x := by
      have := ((hasDerivAt_id x).const_mul a).neg.exp
      simpa using this
    have h3 := h2.hasDerivWithinAt.smul h1
    refine h3.congr_deriv ?_
    simp only [hf, hQ, Complex.real_smul]
    have e : (Real.exp (-(a * x)) : ℂ) * (Real.exp (a * x) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.exp_add]; simp
    simp only [Complex.ofReal_mul, Complex.ofReal_neg]
    linear_combination (g x) * e
  intro t ht
  have hQeq : Q t = Q 0 + ∫ s in (0 : ℝ)..t, (-(a : ℂ) * Q s + g s) := by
    have hint : IntervalIntegrable (fun s => -(a : ℂ) * Q s + g s) volume 0 t :=
      ((continuousOn_const.mul (hQc.mono (Icc_subset_Icc_right ht.2))).add
        (hg.mono (Icc_subset_Icc_right ht.2))).intervalIntegrable_of_Icc ht.1
    have := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1
      (hQc.mono (Icc_subset_Icc_right ht.2))
      (fun x hx => (hQd x ⟨hx.1.le, hx.2.trans_le ht.2⟩).mono Ioi_subset_Ici_self) hint
    rw [this]; ring
  have hQ0 : Q 0 = q0 := by simp [hQ, hH]
  rw [hQq t ht, hQeq, hQ0]
  congr 1
  refine intervalIntegral.integral_congr fun s hs => ?_
  have hs' : s ∈ Icc 0 T := by
    rw [uIcc_of_le ht.1] at hs; exact ⟨hs.1, hs.2.trans ht.2⟩
  simp only [hQq s hs']

/-- The convolution `∫₀ᵗ e^{-a(t-s)} g(s) ds` is continuous in `t ∈ [0,T]`. -/
lemma contOn_conv {g : ℝ → ℂ} {T : ℝ} (hT : 0 ≤ T) (hg : ContinuousOn g (Icc 0 T)) (a : ℝ) :
    ContinuousOn (fun t => ∫ s in (0 : ℝ)..t, Real.exp (-(a * (t - s))) • g s) (Icc 0 T) := by
  have hfc : ContinuousOn (fun s => Real.exp (a * s) • g s) (Icc 0 T) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.smul hg
  have e : ∀ t : ℝ, (∫ s in (0 : ℝ)..t, Real.exp (-(a * (t - s))) • g s) =
      Real.exp (-(a * t)) • ∫ s in (0 : ℝ)..t, Real.exp (a * s) • g s := by
    intro t
    rw [← intervalIntegral.integral_smul]
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [smul_smul, ← Real.exp_add]
    congr 2; ring
  simp only [e]
  exact (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn.smul
    (contOn_primitive hT hfc)

/-- `a ∫₀ᵗ e^{-a(t-s)} ds = 1 - e^{-at}`. -/
lemma integral_kernel (a t : ℝ) :
    a * ∫ s in (0 : ℝ)..t, Real.exp (-(a * (t - s))) = 1 - Real.exp (-(a * t)) := by
  have h : ∀ s ∈ uIcc (0 : ℝ) t, HasDerivAt (fun s : ℝ => Real.exp (-(a * (t - s))))
      (a * Real.exp (-(a * (t - s)))) s := by
    intro s _
    have := ((((hasDerivAt_id s).const_sub t).const_mul a).neg).exp
    simpa [mul_comm] using this
  have hc : Continuous fun s : ℝ => a * Real.exp (-(a * (t - s))) := by fun_prop
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt h (hc.intervalIntegrable 0 t)
  rw [intervalIntegral.integral_const_mul] at this
  rw [this]; simp

/-- The Ornstein–Uhlenbeck part `z_t = M_t - a ∫₀ᵗ e^{-a(t-s)} M_s ds` (`= ∫₀ᵗ e^{-a(t-s)} dM_s`
for a martingale `M`). -/
def ouPart (a : ℝ) (M : ℝ → ℂ) (t : ℝ) : ℂ :=
  M t - (a : ℂ) * ∫ s in (0 : ℝ)..t, Real.exp (-(a * (t - s))) • M s

lemma ouPart_zero (a : ℝ) (M : ℝ → ℂ) (hM : M 0 = 0) : ouPart a M 0 = 0 := by
  simp [ouPart, hM]

/-- `z` solves `z_t = M_t - a ∫₀ᵗ z_s ds`. -/
lemma ouPart_eq {M : ℝ → ℂ} {T : ℝ} (hT : 0 ≤ T) (hM : ContinuousOn M (Icc 0 T)) (a : ℝ) :
    ∀ t ∈ Icc 0 T, ouPart a M t = M t + ∫ s in (0 : ℝ)..t, (-(a : ℂ)) * ouPart a M s := by
  intro t ht
  set J : ℝ → ℂ := fun t => ∫ s in (0 : ℝ)..t, Real.exp (-(a * (t - s))) • M s with hJdef
  have hJ : J t = 0 + ∫ s in (0 : ℝ)..t, (-(a : ℂ) * J s + M s) :=
    ode_of_mild hT hM a 0 (q := J) (fun t _ => by simp [hJdef]) t ht
  have e : ∀ s, (-(a : ℂ)) * ouPart a M s = (-(a : ℂ)) * (-(a : ℂ) * J s + M s) := by
    intro s; simp only [ouPart, hJdef]; ring
  simp only [e]
  rw [intervalIntegral.integral_const_mul, ← zero_add (∫ s in (0 : ℝ)..t, (-(a : ℂ) * J s + M s)),
    ← hJ]
  simp only [ouPart, hJdef]; ring

/-- `‖z_t‖ ≤ 2 μ` if `‖M‖ ≤ μ` and `a ≥ 0`. -/
lemma norm_ouPart_le {M : ℝ → ℂ} {T μ : ℝ} (hT : 0 ≤ T) (hM : ∀ s ∈ Icc 0 T, ‖M s‖ ≤ μ)
    {a : ℝ} (ha : 0 ≤ a) {t : ℝ} (ht : t ∈ Icc 0 T) : ‖ouPart a M t‖ ≤ 2 * μ := by
  have hμ : 0 ≤ μ := (norm_nonneg _).trans (hM 0 ⟨le_rfl, hT⟩)
  have h1 : ‖∫ s in (0 : ℝ)..t, Real.exp (-(a * (t - s))) • M s‖ ≤
      ∫ s in (0 : ℝ)..t, μ * Real.exp (-(a * (t - s))) := by
    refine intervalIntegral.norm_integral_le_of_norm_le ht.1 (Eventually.of_forall fun s hs => ?_)
      ((by fun_prop : Continuous fun s : ℝ => μ * Real.exp (-(a * (t - s)))).intervalIntegrable 0 t)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_comm]
    exact mul_le_mul_of_nonneg_right (hM s ⟨hs.1.le, hs.2.trans ht.2⟩) (Real.exp_pos _).le
  have h2 : a * ∫ s in (0 : ℝ)..t, μ * Real.exp (-(a * (t - s))) ≤ μ := by
    rw [intervalIntegral.integral_const_mul, mul_left_comm, integral_kernel]
    have := Real.exp_pos (-(a * t))
    nlinarith
  calc ‖ouPart a M t‖ ≤ ‖M t‖ + ‖(a : ℂ) * ∫ s in (0 : ℝ)..t, Real.exp (-(a * (t - s))) • M s‖ :=
        norm_sub_le _ _
    _ ≤ μ + μ := by
        gcongr
        · exact hM t ht
        · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha]
          exact (mul_le_mul_of_nonneg_left h1 ha).trans h2
    _ = 2 * μ := by ring

/-- **One Fourier mode.** If `A` solves `A' = -aA + nlA + dM`, `p` solves `p' = -ap + nlp` (in mild
form) and `z` is the Ornstein–Uhlenbeck part of `M`, then `y = A - p - z` solves
`y' = -a y + (nlA - nlp)`, and `‖y‖²` has the right derivative `2⟨y, y'⟩`. -/
lemma step_mode {T : ℝ} (hT : 0 ≤ T) (a : ℝ) {A p Mc nlA nlp : ℝ → ℂ}
    (hAc : ContinuousOn A (Icc 0 T)) (hpc : ContinuousOn p (Icc 0 T))
    (hMc : ContinuousOn Mc (Icc 0 T)) (hnlA : ContinuousOn nlA (Icc 0 T))
    (hnlp : ContinuousOn nlp (Icc 0 T)) (hMc0 : Mc 0 = 0)
    (hAeq : ∀ t ∈ Icc 0 T, A t = A 0 + (∫ s in (0 : ℝ)..t, (-(a : ℂ) * A s + nlA s)) + Mc t)
    (hpeq : ∀ t ∈ Icc 0 T, p t = p 0 + ∫ s in (0 : ℝ)..t, (-(a : ℂ) * p s + nlp s)) :
    let y : ℝ → ℂ := fun t => A t - p t - ouPart a Mc t
    ContinuousOn y (Icc 0 T) ∧ y 0 = A 0 - p 0 ∧
    ∀ t ∈ Ico 0 T, HasDerivWithinAt (fun u => ‖y u‖ ^ 2)
      (2 * inner ℝ (y t) (-(a : ℂ) * y t + (nlA t - nlp t))) (Ici t) t := by
  intro y
  have hzc : ContinuousOn (ouPart a Mc) (Icc 0 T) :=
    hMc.sub (continuousOn_const.mul (contOn_conv hT hMc a))
  have hyc : ContinuousOn y (Icc 0 T) := (hAc.sub hpc).sub hzc
  have hp' := hpeq
  have hz' := ouPart_eq hT hMc a
  set f : ℝ → ℂ := fun s => -(a : ℂ) * y s + (nlA s - nlp s) with hf
  have hfc : ContinuousOn f (Icc 0 T) :=
    (continuousOn_const.mul hyc).add (hnlA.sub hnlp)
  have hint : ∀ {g : ℝ → ℂ}, ContinuousOn g (Icc 0 T) → ∀ t ∈ Icc 0 T,
      IntervalIntegrable g volume 0 t := fun hg t ht =>
    (hg.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
  have hyeq : ∀ t ∈ Icc 0 T, y t = y 0 + ∫ s in (0 : ℝ)..t, f s := by
    intro t ht
    have e1 := hAeq t ht
    have e2 := hp' t ht
    have e3 := hz' t ht
    have c1 : ContinuousOn (fun s => -(a : ℂ) * A s + nlA s) (Icc 0 T) :=
      (continuousOn_const.mul hAc).add hnlA
    have c2 : ContinuousOn (fun s => -(a : ℂ) * p s + nlp s) (Icc 0 T) :=
      (continuousOn_const.mul hpc).add hnlp
    have c3 : ContinuousOn (fun s => -(a : ℂ) * ouPart a Mc s) (Icc 0 T) :=
      continuousOn_const.mul hzc
    have hfe : ∀ s, f s = (-(a : ℂ) * A s + nlA s) - (-(a : ℂ) * p s + nlp s)
        - (-(a : ℂ) * ouPart a Mc s) := by
      intro s; simp only [hf, y]; ring
    simp only [hfe]
    rw [intervalIntegral.integral_sub ((hint c1 t ht).sub (hint c2 t ht)) (hint c3 t ht),
      intervalIntegral.integral_sub (hint c1 t ht) (hint c2 t ht)]
    have h0 : y 0 = A 0 - p 0 := by
      simp only [y, ouPart_zero a Mc hMc0, sub_zero]
    rw [h0]
    simp only [y]
    linear_combination e1 - e2 - e3
  refine ⟨hyc, by simp only [y, ouPart_zero a Mc hMc0, sub_zero], fun t ht => ?_⟩
  have hd : HasDerivWithinAt y (f t) (Ici t) t := by
    have h1 := hasDerivWithinAt_integral hfc ht (y 0)
    refine h1.congr_of_eventuallyEq ?_ (by simp [hyeq t ⟨ht.1, ht.2.le⟩])
    filter_upwards [Icc_mem_nhdsGE_of_mem ht] with u hu using hyeq u hu
  exact HasDerivWithinAt.norm_sq hd

/-! ## Weighted partial sums of squares -/

/-- `Σ_{i<F} e(i+1)²/(i+1)²`: the truncated `H^{-1}` energy of the modes `1..F`. -/
def psi (e : ℕ → ℝ) (F : ℕ) : ℝ := ∑ i ∈ Finset.range F, e (i + 1) ^ 2 / ((i : ℝ) + 1) ^ 2

lemma psi_nonneg (e : ℕ → ℝ) (F : ℕ) : 0 ≤ psi e F :=
  Finset.sum_nonneg fun i _ => by positivity

lemma psi_succ (e : ℕ → ℝ) (F : ℕ) :
    psi e (F + 1) = psi e F + e (F + 1) ^ 2 / ((F : ℝ) + 1) ^ 2 := by
  simp [psi, Finset.sum_range_succ]

lemma sum_inv_sq_le (F : ℕ) : ∑ i ∈ Finset.range F, 1 / ((i : ℝ) + 1) ^ 2 ≤ 2 := by
  have : ∀ F : ℕ, ∑ i ∈ Finset.range (F + 1), 1 / ((i : ℝ) + 1) ^ 2 ≤ 2 - 1 / ((F : ℝ) + 1) := by
    intro F
    induction F with
    | zero => norm_num
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have key : 1 / (((n + 1 : ℕ) : ℝ) + 1) ^ 2 ≤ 1 / ((n : ℝ) + 1) - 1 / (((n + 1 : ℕ) : ℝ) + 1) := by
        push_cast
        rw [div_sub_div _ _ h1.ne' (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [sq_nonneg (n : ℝ)]
      linarith
  rcases Nat.eq_zero_or_pos F with rfl | hF
  · norm_num
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hF.ne'
    have := this n
    have : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
    linarith

lemma sum_shift_down (e : ℕ → ℝ) (he0 : e 0 = 0) (F : ℕ) :
    ∑ i ∈ Finset.range F, e i ^ 2 / ((i : ℝ) + 1) ^ 2 ≤ psi e F := by
  cases F with
  | zero => simp [psi]
  | succ F =>
    rw [Finset.sum_range_succ']
    simp only [he0, Nat.cast_add, Nat.cast_one]
    have : ∑ i ∈ Finset.range F, e (i + 1) ^ 2 / (((i : ℝ) + 1) + 1) ^ 2 ≤ psi e F := by
      refine Finset.sum_le_sum fun i _ => ?_
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
        (by nlinarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)])
    have h2 := psi_succ e F
    have h3 : 0 ≤ e (F + 1) ^ 2 / ((F : ℝ) + 1) ^ 2 := by positivity
    simp only [zero_pow two_ne_zero, zero_div, add_zero, zero_add]
    linarith

lemma sum_shift_up (e : ℕ → ℝ) (b : ℝ) (heb : ∀ i, |e i| ≤ b) (F : ℕ) :
    ∑ i ∈ Finset.range F, e (i + 2) ^ 2 / ((i : ℝ) + 1) ^ 2 ≤
      4 * psi e F + 4 * b ^ 2 / ((F : ℝ) + 1) ^ 2 := by
  have h1 : ∀ i : ℕ, e (i + 2) ^ 2 / ((i : ℝ) + 1) ^ 2 ≤ 4 * (e (i + 2) ^ 2 / (((i : ℝ) + 1) + 1) ^ 2) := by
    intro i
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    have hx : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    have : (((i : ℝ) + 1) + 1) ^ 2 ≤ 4 * ((i : ℝ) + 1) ^ 2 := by nlinarith
    nlinarith [sq_nonneg (e (i + 2))]
  have h2 : ∑ i ∈ Finset.range F, e (i + 2) ^ 2 / ((i : ℝ) + 1) ^ 2 ≤
      4 * ∑ i ∈ Finset.range F, e (i + 2) ^ 2 / (((i : ℝ) + 1) + 1) ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => h1 i
  have h3 : psi e (F + 1) = ∑ i ∈ Finset.range F, e (i + 2) ^ 2 / (((i : ℝ) + 1) + 1) ^ 2
      + e 1 ^ 2 / 1 := by
    unfold psi
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_add]
    ring_nf
  have h4 := psi_succ e F
  have h5 : e (F + 1) ^ 2 / ((F : ℝ) + 1) ^ 2 ≤ b ^ 2 / ((F : ℝ) + 1) ^ 2 := by
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have := heb (F + 1)
    have h0 := abs_nonneg (e (F + 1))
    nlinarith [sq_abs (e (F + 1))]
  have h6 : 0 ≤ e 1 ^ 2 / 1 := by positivity
  have : 4 * b ^ 2 / ((F : ℝ) + 1) ^ 2 = 4 * (b ^ 2 / ((F : ℝ) + 1) ^ 2) := by ring
  linarith

lemma class_flux_bound (F : ℕ) (e h : ℕ → ℝ) (b : ℝ) (he0 : e 0 = 0) (heb : ∀ i, |e i| ≤ b)
    (D Kc d : ℝ)
    (hh : ∀ i, 1 ≤ i → |h i| ≤ D * |e i| + Kc * |e (i - 1)| + Kc * |e (i + 1)| + d) :
    ∑ i ∈ Finset.range F, h (i + 1) ^ 2 / ((i : ℝ) + 1) ^ 2 ≤
      4 * (D ^ 2 + 5 * Kc ^ 2) * psi e F + 16 * b ^ 2 * Kc ^ 2 / ((F : ℝ) + 1) ^ 2 + 8 * d ^ 2 := by
  have hterm : ∀ i : ℕ, h (i + 1) ^ 2 / ((i : ℝ) + 1) ^ 2 ≤
      4 * (D ^ 2 * (e (i + 1) ^ 2 / ((i : ℝ) + 1) ^ 2) + Kc ^ 2 * (e i ^ 2 / ((i : ℝ) + 1) ^ 2)
        + Kc ^ 2 * (e (i + 2) ^ 2 / ((i : ℝ) + 1) ^ 2) + d ^ 2 * (1 / ((i : ℝ) + 1) ^ 2)) := by
    intro i
    have h1 := hh (i + 1) (by omega)
    simp only [Nat.add_sub_cancel] at h1
    have h2 : h (i + 1) ^ 2 ≤ 4 * (D ^ 2 * e (i + 1) ^ 2 + Kc ^ 2 * e i ^ 2 + Kc ^ 2 * e (i + 2) ^ 2 + d ^ 2) := by
      have h0 := abs_nonneg (h (i + 1))
      have h3 : |h (i + 1)| ^ 2 ≤ (D * |e (i + 1)| + Kc * |e i| + Kc * |e (i + 1 + 1)| + d) ^ 2 :=
        pow_le_pow_left₀ h0 h1 2
      rw [sq_abs] at h3
      have h4 : ∀ a b c d' : ℝ, (a + b + c + d') ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d' ^ 2) := by
        intro a b c d'; nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d'),
          sq_nonneg (b - c), sq_nonneg (b - d'), sq_nonneg (c - d')]
      refine h3.trans ((h4 _ _ _ _).trans ?_)
      simp only [mul_pow, sq_abs]
      exact le_of_eq rfl
    have hpos : (0 : ℝ) < ((i : ℝ) + 1) ^ 2 := by positivity
    calc h (i + 1) ^ 2 / ((i : ℝ) + 1) ^ 2
        ≤ 4 * (D ^ 2 * e (i + 1) ^ 2 + Kc ^ 2 * e i ^ 2 + Kc ^ 2 * e (i + 2) ^ 2 + d ^ 2) /
          ((i : ℝ) + 1) ^ 2 := div_le_div_of_nonneg_right h2 hpos.le
      _ = _ := by ring
  refine (Finset.sum_le_sum fun i _ => hterm i).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  have hB := sum_shift_down e he0 F
  have hC := sum_shift_up e b heb F
  have hD' := sum_inv_sq_le F
  have hpsi : psi e F = ∑ i ∈ Finset.range F, e (i + 1) ^ 2 / ((i : ℝ) + 1) ^ 2 := rfl
  rw [← hpsi]
  have a1 : D ^ 2 * psi e F ≤ D ^ 2 * psi e F := le_rfl
  have a2 : Kc ^ 2 * ∑ i ∈ Finset.range F, e i ^ 2 / ((i : ℝ) + 1) ^ 2 ≤ Kc ^ 2 * psi e F :=
    mul_le_mul_of_nonneg_left hB (sq_nonneg _)
  have a3 : Kc ^ 2 * ∑ i ∈ Finset.range F, e (i + 2) ^ 2 / ((i : ℝ) + 1) ^ 2 ≤
      Kc ^ 2 * (4 * psi e F + 4 * b ^ 2 / ((F : ℝ) + 1) ^ 2) := mul_le_mul_of_nonneg_left hC (sq_nonneg _)
  have a4 : d ^ 2 * ∑ i ∈ Finset.range F, 1 / ((i : ℝ) + 1) ^ 2 ≤ d ^ 2 * 2 :=
    mul_le_mul_of_nonneg_left hD' (sq_nonneg _)
  have : 16 * b ^ 2 * Kc ^ 2 / ((F : ℝ) + 1) ^ 2 = 4 * (Kc ^ 2 * (4 * b ^ 2 / ((F : ℝ) + 1) ^ 2)) := by ring
  nlinarith [a2, a3, a4]

/-! ## The mean-field nonlinearity on Fourier coefficients -/

section Nonlinear

variable {P : Params}

/-- Unnormalised Fourier coefficients `∫ e^{-imθ} μᵏ(dθ)` of a vector of probability measures:
class `k`, mode `m : ℕ` (`m = 0` is the mass). -/
abbrev Coef (P : Params) := Idx P.d → ℕ → ℂ

/-- `∑ᵢ wᵢ ∫ cos θ dμⁱ`. -/
def cosMom (wt : Idx P.d → ℝ) (A : Coef P) : ℝ := ∑ i, wt i * (A i 1).re

/-- `∑ᵢ wᵢ ∫ sin θ dμⁱ`. -/
def sinMom (wt : Idx P.d → ℝ) (A : Coef P) : ℝ := -∑ i, wt i * (A i 1).im

/-- The drift of a rotator at angle `θ` is `δ ω + a cos θ + b sin θ`, with `a = K sinMom`. -/
def acoef (P : Params) (wt : Idx P.d → ℝ) (A : Coef P) : ℝ := P.K * sinMom wt A

/-- ... and `b = -K cosMom`. -/
def bcoef (P : Params) (wt : Idx P.d → ℝ) (A : Coef P) : ℝ := -P.K * cosMom wt A

/-- The coefficient `(a - i b)/2` of `e^{iθ}` in `a cos θ + b sin θ`. -/
def cMin (P : Params) (wt : Idx P.d → ℝ) (A : Coef P) : ℂ :=
  (((acoef P wt A : ℝ) : ℂ) - Complex.I * ((bcoef P wt A : ℝ) : ℂ)) / 2

/-- The coefficient `(a + i b)/2` of `e^{-iθ}`. -/
def cPlu (P : Params) (wt : Idx P.d → ℝ) (A : Coef P) : ℂ :=
  (((acoef P wt A : ℝ) : ℂ) + Complex.I * ((bcoef P wt A : ℝ) : ℂ)) / 2

/-- The `m`-th coefficient of the flux `μᵏ (δ ω_k + a cos θ + b sin θ)`. -/
def flux (P : Params) (δ : ℝ) (wt : Idx P.d → ℝ) (A : Coef P) (k : Idx P.d) (m : ℕ) : ℂ :=
  ((δ * P.ω k : ℝ) : ℂ) * A k m + cMin P wt A * A k (m - 1) + cPlu P wt A * A k (m + 1)

/-- The `m`-th coefficient of the McKean–Vlasov nonlinearity `-∂_θ(μᵏ (δ ω_k + J∗μ))`,
`J∗μ = a cos θ + b sin θ` with the class weights `wt`. -/
def nl (P : Params) (δ : ℝ) (wt : Idx P.d → ℝ) (A : Coef P) (k : Idx P.d) (m : ℕ) : ℂ :=
  -(Complex.I * (m : ℂ)) * flux P δ wt A k m

lemma abs_cosMom_le {wt : Idx P.d → ℝ} {M : ℝ} (h0 : ∀ i, 0 ≤ wt i) (h1 : ∑ i, wt i = 1)
    {A : Coef P} (hA : ∀ i m, ‖A i m‖ ≤ M) : |cosMom wt A| ≤ M := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i, |wt i * (A i 1).re| ≤ ∑ i, wt i * M := Finset.sum_le_sum fun i _ => by
        rw [abs_mul, abs_of_nonneg (h0 i)]
        exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans (hA i 1)) (h0 i)
    _ = M := by rw [← Finset.sum_mul, h1, one_mul]

lemma abs_sinMom_le {wt : Idx P.d → ℝ} {M : ℝ} (h0 : ∀ i, 0 ≤ wt i) (h1 : ∑ i, wt i = 1)
    {A : Coef P} (hA : ∀ i m, ‖A i m‖ ≤ M) : |sinMom wt A| ≤ M := by
  unfold sinMom
  rw [abs_neg]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i, |wt i * (A i 1).im| ≤ ∑ i, wt i * M := Finset.sum_le_sum fun i _ => by
        rw [abs_mul, abs_of_nonneg (h0 i)]
        exact mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm _).trans (hA i 1)) (h0 i)
    _ = M := by rw [← Finset.sum_mul, h1, one_mul]

lemma norm_two_coef_le (a b : ℝ) :
    ‖(((a : ℝ) : ℂ) - Complex.I * ((b : ℝ) : ℂ)) / 2‖ ≤ (|a| + |b|) / 2 ∧
    ‖(((a : ℝ) : ℂ) + Complex.I * ((b : ℝ) : ℂ)) / 2‖ ≤ (|a| + |b|) / 2 := by
  constructor
  · rw [norm_div]
    have : ‖((a : ℝ) : ℂ) - Complex.I * ((b : ℝ) : ℂ)‖ ≤ |a| + |b| := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs]
    simpa using div_le_div_of_nonneg_right this (by norm_num : (0 : ℝ) ≤ 2)
  · rw [norm_div]
    have : ‖((a : ℝ) : ℂ) + Complex.I * ((b : ℝ) : ℂ)‖ ≤ |a| + |b| := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs]
    simpa using div_le_div_of_nonneg_right this (by norm_num : (0 : ℝ) ≤ 2)

lemma norm_cMin_le {wt : Idx P.d → ℝ} {M : ℝ} (h0 : ∀ i, 0 ≤ wt i) (h1 : ∑ i, wt i = 1)
    {A : Coef P} (hA : ∀ i m, ‖A i m‖ ≤ M) : ‖cMin P wt A‖ ≤ |P.K| * M := by
  refine (norm_two_coef_le _ _).1.trans ?_
  have ha : |acoef P wt A| ≤ |P.K| * M := by
    unfold acoef; rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_sinMom_le h0 h1 hA) (abs_nonneg _)
  have hb : |bcoef P wt A| ≤ |P.K| * M := by
    unfold bcoef; rw [abs_mul, abs_neg]
    exact mul_le_mul_of_nonneg_left (abs_cosMom_le h0 h1 hA) (abs_nonneg _)
  linarith

lemma norm_cPlu_le {wt : Idx P.d → ℝ} {M : ℝ} (h0 : ∀ i, 0 ≤ wt i) (h1 : ∑ i, wt i = 1)
    {A : Coef P} (hA : ∀ i m, ‖A i m‖ ≤ M) : ‖cPlu P wt A‖ ≤ |P.K| * M := by
  refine (norm_two_coef_le _ _).2.trans ?_
  have ha : |acoef P wt A| ≤ |P.K| * M := by
    unfold acoef; rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_sinMom_le h0 h1 hA) (abs_nonneg _)
  have hb : |bcoef P wt A| ≤ |P.K| * M := by
    unfold bcoef; rw [abs_mul, abs_neg]
    exact mul_le_mul_of_nonneg_left (abs_cosMom_le h0 h1 hA) (abs_nonneg _)
  linarith

lemma flux_sub (δ : ℝ) (wt wt' : Idx P.d → ℝ) (A B : Coef P) (k : Idx P.d) (m : ℕ) :
    flux P δ wt A k m - flux P δ wt' B k m =
      ((δ * P.ω k : ℝ) : ℂ) * (A k m - B k m) + cMin P wt A * (A k (m - 1) - B k (m - 1))
      + cPlu P wt A * (A k (m + 1) - B k (m + 1))
      + (cMin P wt A - cMin P wt' B) * B k (m - 1)
      + (cPlu P wt A - cPlu P wt' B) * B k (m + 1) := by
  unfold flux; ring

lemma abs_cosMom_sub_le {wt wt' : Idx P.d → ℝ} (h0 : ∀ i, 0 ≤ wt i) {ε : ℝ}
    (hε : ∀ i, |wt i - wt' i| ≤ ε) {A B : Coef P} {M : ℝ} (hB : ∀ i m, ‖B i m‖ ≤ M) :
    |cosMom wt A - cosMom wt' B| ≤
      ∑ i, wt i * ‖A i 1 - B i 1‖ + (Fintype.card (Idx P.d) : ℝ) * (ε * M) := by
  have e : cosMom wt A - cosMom wt' B =
      ∑ i, (wt i * (A i 1 - B i 1).re + (wt i - wt' i) * (B i 1).re) := by
    unfold cosMom
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Complex.sub_re]; ring
  rw [e]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ i, |wt i * (A i 1 - B i 1).re + (wt i - wt' i) * (B i 1).re| ≤ wt i * ‖A i 1 - B i 1‖ + ε * M := by
    intro i
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg (h0 i)]
      exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (h0 i)
    · rw [abs_mul]
      exact mul_le_mul (hε i) ((Complex.abs_re_le_norm _).trans (hB i 1)) (abs_nonneg _)
              ((abs_nonneg _).trans (hε i))
  refine (Finset.sum_le_sum fun i _ => this i).trans ?_
  rw [Finset.sum_add_distrib]
  simp

lemma abs_sinMom_sub_le {wt wt' : Idx P.d → ℝ} (h0 : ∀ i, 0 ≤ wt i) {ε : ℝ}
    (hε : ∀ i, |wt i - wt' i| ≤ ε) {A B : Coef P} {M : ℝ} (hB : ∀ i m, ‖B i m‖ ≤ M) :
    |sinMom wt A - sinMom wt' B| ≤
      ∑ i, wt i * ‖A i 1 - B i 1‖ + (Fintype.card (Idx P.d) : ℝ) * (ε * M) := by
  have e : sinMom wt A - sinMom wt' B =
      -∑ i, (wt i * (A i 1 - B i 1).im + (wt i - wt' i) * (B i 1).im) := by
    have key : ∑ i, (wt i * (A i 1 - B i 1).im + (wt i - wt' i) * (B i 1).im) =
        ∑ i, wt i * (A i 1).im - ∑ i, wt' i * (B i 1).im := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Complex.sub_im]; ring
    rw [key]; unfold sinMom; ring
  rw [e, abs_neg]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ i, |wt i * (A i 1 - B i 1).im + (wt i - wt' i) * (B i 1).im| ≤ wt i * ‖A i 1 - B i 1‖ + ε * M := by
    intro i
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg (h0 i)]
      exact mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _) (h0 i)
    · rw [abs_mul]
      exact mul_le_mul (hε i) ((Complex.abs_im_le_norm _).trans (hB i 1)) (abs_nonneg _)
              ((abs_nonneg _).trans (hε i))
  refine (Finset.sum_le_sum fun i _ => this i).trans ?_
  rw [Finset.sum_add_distrib]
  simp

lemma norm_cMin_sub_le {wt wt' : Idx P.d → ℝ} (h0 : ∀ i, 0 ≤ wt i) {ε : ℝ}
    (hε : ∀ i, |wt i - wt' i| ≤ ε) {A B : Coef P} {M : ℝ} (hB : ∀ i m, ‖B i m‖ ≤ M) :
    ‖cMin P wt A - cMin P wt' B‖ ≤
      |P.K| * (∑ i, wt i * ‖A i 1 - B i 1‖ + (Fintype.card (Idx P.d) : ℝ) * (ε * M)) := by
  have e : cMin P wt A - cMin P wt' B =
      ((((acoef P wt A - acoef P wt' B : ℝ)) : ℂ) -
        Complex.I * (((bcoef P wt A - bcoef P wt' B : ℝ)) : ℂ)) / 2 := by
    unfold cMin; push_cast; ring
  rw [e]
  refine (norm_two_coef_le _ _).1.trans ?_
  have hS := abs_sinMom_sub_le h0 hε (A := A) hB
  have hC := abs_cosMom_sub_le h0 hε (A := A) hB
  have ha : |acoef P wt A - acoef P wt' B| ≤ |P.K| * (∑ i, wt i * ‖A i 1 - B i 1‖ +
      (Fintype.card (Idx P.d) : ℝ) * (ε * M)) := by
    unfold acoef; rw [← mul_sub, abs_mul]; exact mul_le_mul_of_nonneg_left hS (abs_nonneg _)
  have hb : |bcoef P wt A - bcoef P wt' B| ≤ |P.K| * (∑ i, wt i * ‖A i 1 - B i 1‖ +
      (Fintype.card (Idx P.d) : ℝ) * (ε * M)) := by
    unfold bcoef
    rw [show -P.K * cosMom wt A - -P.K * cosMom wt' B = -P.K * (cosMom wt A - cosMom wt' B) by ring,
      abs_mul, abs_neg]
    exact mul_le_mul_of_nonneg_left hC (abs_nonneg _)
  linarith

lemma norm_cPlu_sub_le {wt wt' : Idx P.d → ℝ} (h0 : ∀ i, 0 ≤ wt i) {ε : ℝ}
    (hε : ∀ i, |wt i - wt' i| ≤ ε) {A B : Coef P} {M : ℝ} (hB : ∀ i m, ‖B i m‖ ≤ M) :
    ‖cPlu P wt A - cPlu P wt' B‖ ≤
      |P.K| * (∑ i, wt i * ‖A i 1 - B i 1‖ + (Fintype.card (Idx P.d) : ℝ) * (ε * M)) := by
  have e : cPlu P wt A - cPlu P wt' B =
      ((((acoef P wt A - acoef P wt' B : ℝ)) : ℂ) +
        Complex.I * (((bcoef P wt A - bcoef P wt' B : ℝ)) : ℂ)) / 2 := by
    unfold cPlu; push_cast; ring
  rw [e]
  refine (norm_two_coef_le _ _).2.trans ?_
  have hS := abs_sinMom_sub_le h0 hε (A := A) hB
  have hC := abs_cosMom_sub_le h0 hε (A := A) hB
  have ha : |acoef P wt A - acoef P wt' B| ≤ |P.K| * (∑ i, wt i * ‖A i 1 - B i 1‖ +
      (Fintype.card (Idx P.d) : ℝ) * (ε * M)) := by
    unfold acoef; rw [← mul_sub, abs_mul]; exact mul_le_mul_of_nonneg_left hS (abs_nonneg _)
  have hb : |bcoef P wt A - bcoef P wt' B| ≤ |P.K| * (∑ i, wt i * ‖A i 1 - B i 1‖ +
      (Fintype.card (Idx P.d) : ℝ) * (ε * M)) := by
    unfold bcoef
    rw [show -P.K * cosMom wt A - -P.K * cosMom wt' B = -P.K * (cosMom wt A - cosMom wt' B) by ring,
      abs_mul, abs_neg]
    exact mul_le_mul_of_nonneg_left hC (abs_nonneg _)
  linarith

/-- The truncated `H^{-1}` energy of the modes `1..F` of a coefficient array. -/
def Psi (P : Params) (F : ℕ) (E : Coef P) : ℝ := ∑ k, P.lam k * psi (fun m => ‖E k m‖) F

lemma Psi_nonneg (P : Params) (F : ℕ) (E : Coef P) : 0 ≤ Psi P F E :=
  Finset.sum_nonneg fun k _ => mul_nonneg (P.lam_pos k).le (psi_nonneg _ _)

/-- `Σ_k |δ ω_k|`. -/
def Om (P : Params) (δ : ℝ) : ℝ := ∑ k, |δ * P.ω k|

/-- The size of the structure `Idx`. -/
def c0 (P : Params) : ℝ := (Fintype.card (Idx P.d) : ℝ)

/-- The constant of the flux energy bound. -/
def Bc (P : Params) (δ M : ℝ) : ℝ :=
  4 * Om P δ ^ 2 + 20 * (|P.K| * M) ^ 2 + 64 * (|P.K| * M) ^ 2 * c0 P

lemma Bc_nonneg (P : Params) (δ M : ℝ) : 0 ≤ Bc P δ M := by
  have : 0 ≤ Om P δ := Finset.sum_nonneg fun k _ => abs_nonneg _
  have h2 : 0 ≤ c0 P := Nat.cast_nonneg _
  unfold Bc; positivity

lemma lam_nonneg_aux (P : Params) (i : Idx P.d) : 0 ≤ P.lam i := (P.lam_pos i).le

/-- **The flux energy bound** at a fixed time. -/
lemma flux_energy (δ : ℝ) {M : ℝ} (hM : 1 ≤ M) {F : ℕ} (hF : 1 ≤ F) {wt : Idx P.d → ℝ} {ε : ℝ}
    (hε0 : 0 ≤ ε)
    (h0 : ∀ i, 0 ≤ wt i) (h1 : ∑ i, wt i = 1) (hε : ∀ i, |wt i - P.lam i| ≤ ε)
    {A B : Coef P} (hA : ∀ i m, ‖A i m‖ ≤ M) (hB : ∀ i m, ‖B i m‖ ≤ M)
    (hA0 : ∀ k, A k 0 = 1) (hB0 : ∀ k, B k 0 = 1) :
    ∑ k, P.lam k * ∑ i ∈ Finset.range F,
        ‖flux P δ wt A k (i + 1) - flux P δ P.lam B k (i + 1)‖ ^ 2 / ((i : ℝ) + 1) ^ 2 ≤
      Bc P δ M * Psi P F (fun k m => A k m - B k m) +
        64 * M ^ 2 * (|P.K| * M) ^ 2 / ((F : ℝ) + 1) ^ 2
        + 576 * (|P.K| * M) ^ 2 * c0 P ^ 2 * (ε ^ 2 * M ^ 2) := by
  have hM0 : 0 < M := by linarith
  set Kk : ℝ := |P.K| with hKk
  set K : ℝ := |P.K| * M with hK
  have hKk0 : 0 ≤ Kk := abs_nonneg _
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  set E : Coef P := fun k m => A k m - B k m with hE
  have hEb : ∀ k m, ‖E k m‖ ≤ 2 * M := fun k m =>
    (norm_sub_le _ _).trans (by linarith [hA k m, hB k m])
  have hE0 : ∀ k, E k 0 = 0 := fun k => by simp [hE, hA0, hB0]
  have hlam0 : ∀ i, 0 ≤ P.lam i := fun i => (P.lam_pos i).le
  have hlam1 : ∑ i, P.lam i = 1 := P.sum_lam
  have hlamle : ∀ i, P.lam i ≤ 1 := fun i => by
    rw [← hlam1]; exact Finset.single_le_sum (f := P.lam) (fun j _ => hlam0 j) (Finset.mem_univ i)
  set X : ℝ := ∑ i, P.lam i * ‖E i 1‖ with hX
  have hX0 : 0 ≤ X := Finset.sum_nonneg fun i _ => mul_nonneg (hlam0 i) (norm_nonneg _)
  set Δ0 : ℝ := ∑ i, wt i * ‖A i 1 - B i 1‖ + c0 P * (ε * M) with hΔ0
  have hc0 : 0 ≤ c0 P := Nat.cast_nonneg _
  have hΔ0le : Δ0 ≤ X + 3 * c0 P * (ε * M) := by
    have : ∑ i, wt i * ‖A i 1 - B i 1‖ ≤ X + 2 * c0 P * (ε * M) := by
      calc ∑ i, wt i * ‖A i 1 - B i 1‖ ≤ ∑ i, (P.lam i * ‖E i 1‖ + 2 * (ε * M)) :=
            Finset.sum_le_sum fun i _ => by
              have h1 := (abs_le.mp (hε i)).2
              have h2 : ‖E i 1‖ ≤ 2 * M := hEb i 1
              have h3 := norm_nonneg (E i 1)
              show wt i * ‖E i 1‖ ≤ _
              nlinarith [mul_nonneg (sub_nonneg.2 h1) h3, mul_nonneg hε0 (sub_nonneg.2 h2)]
        _ = X + 2 * c0 P * (ε * M) := by
            rw [Finset.sum_add_distrib]; simp [hX, c0]; ring
    rw [hΔ0]; linarith
  have hΔ0nn : 0 ≤ Δ0 := by
    rw [hΔ0]
    exact add_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (h0 i) (norm_nonneg _))
      (mul_nonneg hc0 (mul_nonneg hε0 hM0.le))
  -- the size of `X`
  have hpsi1 : ∀ k, ‖E k 1‖ ^ 2 ≤ psi (fun m => ‖E k m‖) F := by
    intro k
    have := Finset.single_le_sum (f := fun i : ℕ => ‖E k (i + 1)‖ ^ 2 / ((i : ℝ) + 1) ^ 2)
      (fun i _ => by positivity) (Finset.mem_range.2 (show 0 < F by omega))
    unfold psi
    simpa using this
  have hX2 : X ^ 2 ≤ c0 P * Psi P F E := by
    have h1 : X ^ 2 ≤ c0 P * ∑ i, (P.lam i * ‖E i 1‖) ^ 2 := by
      have := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Idx P.d))
        (fun _ => (1 : ℝ)) (fun i => P.lam i * ‖E i 1‖)
      simpa [c0, hX, mul_comm] using this
    have h2 : ∑ i, (P.lam i * ‖E i 1‖) ^ 2 ≤ ∑ i, P.lam i * ‖E i 1‖ ^ 2 :=
      Finset.sum_le_sum fun i _ => by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right (by nlinarith [hlam0 i, hlamle i]) (sq_nonneg _)
    have h3 : ∑ i, P.lam i * ‖E i 1‖ ^ 2 ≤ Psi P F E :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hpsi1 i) (hlam0 i)
    calc X ^ 2 ≤ c0 P * ∑ i, (P.lam i * ‖E i 1‖) ^ 2 := h1
      _ ≤ c0 P * Psi P F E :=
        mul_le_mul_of_nonneg_left (h2.trans h3) hc0
  have hcMin : ‖cMin P wt A‖ ≤ K := norm_cMin_le h0 h1 hA
  have hcPlu : ‖cPlu P wt A‖ ≤ K := norm_cPlu_le h0 h1 hA
  have hdMin : ‖cMin P wt A - cMin P P.lam B‖ ≤ Kk * Δ0 := norm_cMin_sub_le h0 hε hB
  have hdPlu : ‖cPlu P wt A - cPlu P P.lam B‖ ≤ Kk * Δ0 := norm_cPlu_sub_le h0 hε hB
  set d : ℝ := 2 * K * Δ0 with hd
  have hOm : ∀ k, |δ * P.ω k| ≤ Om P δ := fun k =>
    Finset.single_le_sum (f := fun k => |δ * P.ω k|) (fun j _ => abs_nonneg _) (Finset.mem_univ k)
  have hclass : ∀ k, ∑ i ∈ Finset.range F,
      ‖flux P δ wt A k (i + 1) - flux P δ P.lam B k (i + 1)‖ ^ 2 / ((i : ℝ) + 1) ^ 2 ≤
      4 * (Om P δ ^ 2 + 5 * K ^ 2) * psi (fun m => ‖E k m‖) F +
        16 * (2 * M) ^ 2 * K ^ 2 / ((F : ℝ) + 1) ^ 2 + 8 * d ^ 2 := by
    intro k
    refine class_flux_bound F (fun m => ‖E k m‖)
      (fun m => ‖flux P δ wt A k m - flux P δ P.lam B k m‖) (2 * M) (by simp [hE0 k])
      (fun i => by rw [abs_of_nonneg (norm_nonneg _)]; exact hEb k i) (Om P δ) K d ?_
    intro i hi
    simp only [abs_norm]
    rw [flux_sub]
    have hb1 : ‖B k (i - 1)‖ ≤ M := hB k _
    have hb2 : ‖B k (i + 1)‖ ≤ M := hB k _
    have t1 : ‖((δ * P.ω k : ℝ) : ℂ) * (A k i - B k i)‖ ≤ Om P δ * ‖E k i‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hOm k) (norm_nonneg _)
    have t2 : ‖cMin P wt A * (A k (i - 1) - B k (i - 1))‖ ≤ K * ‖E k (i - 1)‖ := by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right hcMin (norm_nonneg _)
    have t3 : ‖cPlu P wt A * (A k (i + 1) - B k (i + 1))‖ ≤ K * ‖E k (i + 1)‖ := by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right hcPlu (norm_nonneg _)
    have t4 : ‖(cMin P wt A - cMin P P.lam B) * B k (i - 1)‖ ≤ K * Δ0 := by
      rw [norm_mul]
      calc _ ≤ (Kk * Δ0) * M := mul_le_mul hdMin hb1 (norm_nonneg _) (mul_nonneg hKk0 hΔ0nn)
        _ = _ := by rw [hK]; ring
    have t5 : ‖(cPlu P wt A - cPlu P P.lam B) * B k (i + 1)‖ ≤ K * Δ0 := by
      rw [norm_mul]
      calc _ ≤ (Kk * Δ0) * M := mul_le_mul hdPlu hb2 (norm_nonneg _) (mul_nonneg hKk0 hΔ0nn)
        _ = _ := by rw [hK]; ring
    calc _ ≤ ‖((δ * P.ω k : ℝ) : ℂ) * (A k i - B k i)‖ + ‖cMin P wt A * (A k (i - 1) - B k (i - 1))‖
          + ‖cPlu P wt A * (A k (i + 1) - B k (i + 1))‖
          + ‖(cMin P wt A - cMin P P.lam B) * B k (i - 1)‖
          + ‖(cPlu P wt A - cPlu P P.lam B) * B k (i + 1)‖ := by
          refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
            (add_le_add ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)) le_rfl)
      _ ≤ Om P δ * ‖E k i‖ + K * ‖E k (i - 1)‖ + K * ‖E k (i + 1)‖ + K * Δ0 + K * Δ0 := by
          gcongr
      _ = _ := by simp only [hd]; ring
  have hsum : ∑ k, P.lam k * ∑ i ∈ Finset.range F,
      ‖flux P δ wt A k (i + 1) - flux P δ P.lam B k (i + 1)‖ ^ 2 / ((i : ℝ) + 1) ^ 2 ≤
      4 * (Om P δ ^ 2 + 5 * K ^ 2) * Psi P F E +
        (16 * (2 * M) ^ 2 * K ^ 2 / ((F : ℝ) + 1) ^ 2 + 8 * d ^ 2) := by
    calc _ ≤ ∑ k, P.lam k * (4 * (Om P δ ^ 2 + 5 * K ^ 2) * psi (fun m => ‖E k m‖) F
          + 16 * (2 * M) ^ 2 * K ^ 2 / ((F : ℝ) + 1) ^ 2 + 8 * d ^ 2) :=
          Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hclass k) (hlam0 k)
      _ = 4 * (Om P δ ^ 2 + 5 * K ^ 2) * Psi P F E
          + (16 * (2 * M) ^ 2 * K ^ 2 / ((F : ℝ) + 1) ^ 2 + 8 * d ^ 2) := by
          have : ∀ k, P.lam k * (4 * (Om P δ ^ 2 + 5 * K ^ 2) * psi (fun m => ‖E k m‖) F
              + 16 * (2 * M) ^ 2 * K ^ 2 / ((F : ℝ) + 1) ^ 2 + 8 * d ^ 2) =
              4 * (Om P δ ^ 2 + 5 * K ^ 2) * (P.lam k * psi (fun m => ‖E k m‖) F)
              + (16 * (2 * M) ^ 2 * K ^ 2 / ((F : ℝ) + 1) ^ 2 + 8 * d ^ 2) * P.lam k := fun k => by ring
          simp_rw [this]
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hlam1, mul_one]
          rfl
  -- the size of `d`
  have hΔ2 : Δ0 ^ 2 ≤ 2 * (c0 P * Psi P F E) + 18 * c0 P ^ 2 * (ε ^ 2 * M ^ 2) := by
    have h1 : Δ0 ^ 2 ≤ (X + 3 * c0 P * (ε * M)) ^ 2 := pow_le_pow_left₀ hΔ0nn hΔ0le 2
    have h2 : (X + 3 * c0 P * (ε * M)) ^ 2 ≤ 2 * X ^ 2 + 2 * (3 * c0 P * (ε * M)) ^ 2 := by
      nlinarith [sq_nonneg (X - 3 * c0 P * (ε * M))]
    nlinarith [hX2]
  have hd2 : 8 * d ^ 2 ≤ 64 * K ^ 2 * c0 P * Psi P F E +
      576 * K ^ 2 * c0 P ^ 2 * (ε ^ 2 * M ^ 2) := by
    have : d ^ 2 = 4 * K ^ 2 * Δ0 ^ 2 := by rw [hd]; ring
    rw [this]
    have h3 : 4 * K ^ 2 * Δ0 ^ 2 ≤
        4 * K ^ 2 * (2 * (c0 P * Psi P F E) + 18 * c0 P ^ 2 * (ε ^ 2 * M ^ 2)) :=
      mul_le_mul_of_nonneg_left hΔ2 (by positivity)
    nlinarith [h3]
  calc _ ≤ _ := hsum
    _ ≤ Bc P δ M * Psi P F (fun k m => A k m - B k m) +
        64 * M ^ 2 * (|P.K| * M) ^ 2 / ((F : ℝ) + 1) ^ 2
        + 576 * (|P.K| * M) ^ 2 * c0 P ^ 2 * (ε ^ 2 * M ^ 2) := by
        unfold Bc
        have e64 : 16 * (2 * M) ^ 2 * K ^ 2 / ((F : ℝ) + 1) ^ 2 =
            64 * M ^ 2 * K ^ 2 / ((F : ℝ) + 1) ^ 2 := by ring
        rw [e64]
        nlinarith [hd2]

lemma continuousOn_nl (δ : ℝ) (wt : Idx P.d → ℝ) {S : Set ℝ} {A : ℝ → Coef P}
    (hA : ∀ i m, ContinuousOn (fun s => A s i m) S) (k : Idx P.d) (m : ℕ) :
    ContinuousOn (fun s => nl P δ wt (A s) k m) S := by
  have hcos : ContinuousOn (fun s => cosMom wt (A s)) S :=
    continuousOn_finsetSum _ fun i _ =>
      continuousOn_const.mul (Complex.continuous_re.comp_continuousOn (hA i 1))
  have hsin : ContinuousOn (fun s => sinMom wt (A s)) S :=
    (continuousOn_finsetSum _ fun i _ =>
      continuousOn_const.mul (Complex.continuous_im.comp_continuousOn (hA i 1))).neg
  have ha : ContinuousOn (fun s => ((acoef P wt (A s) : ℝ) : ℂ)) S :=
    Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul hsin)
  have hb : ContinuousOn (fun s => ((bcoef P wt (A s) : ℝ) : ℂ)) S :=
    Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul hcos)
  have hmin : ContinuousOn (fun s => cMin P wt (A s)) S :=
    (ha.sub (continuousOn_const.mul hb)).div_const 2
  have hplu : ContinuousOn (fun s => cPlu P wt (A s)) S :=
    (ha.add (continuousOn_const.mul hb)).div_const 2
  have hflux : ContinuousOn (fun s => flux P δ wt (A s) k m) S :=
    ((continuousOn_const.mul (hA k m)).add (hmin.mul (hA k (m - 1)))).add (hplu.mul (hA k (m + 1)))
  exact continuousOn_const.mul hflux

end Nonlinear

lemma gronwallBound_le_exp {δ K ε x : ℝ} (hδ : 0 ≤ δ) (hK : 0 ≤ K) (hε : 0 ≤ ε) (hx : 0 ≤ x) :
    gronwallBound δ K ε x ≤ (δ + ε * x) * Real.exp (K * x) := by
  rcases hK.eq_or_lt with rfl | hK0
  · simp [gronwallBound_K0]
  · rw [gronwallBound_of_K_ne_0 hK0.ne']
    have h1 : Real.exp (K * x) - 1 ≤ K * x * Real.exp (K * x) := by
      have := Real.add_one_le_exp (-(K * x))
      have h2 : Real.exp (K * x) * Real.exp (-(K * x)) = 1 := by
        rw [← Real.exp_add]; simp
      nlinarith [Real.exp_pos (K * x)]
    have h3 : ε / K * (Real.exp (K * x) - 1) ≤ ε * x * Real.exp (K * x) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hK0]
      nlinarith [mul_le_mul_of_nonneg_left h1 hε]
    nlinarith [Real.exp_pos (K * x)]

section Stability

variable {P : Params}

/-- The pointwise energy inequality: `2⟨y, -a y + G⟩ ≤ ‖H‖²` when `a = m²/2`, `‖G‖ = m ‖H‖`. -/
lemma energy_pointwise (m : ℝ) (y G H : ℂ) (hG : ‖G‖ = |m| * ‖H‖) :
    2 * inner ℝ y (-((m ^ 2 / 2 : ℝ) : ℂ) * y + G) ≤ ‖H‖ ^ 2 := by
  have e1 : (-((m ^ 2 / 2 : ℝ) : ℂ)) * y = (-(m ^ 2 / 2) : ℝ) • y := by
    rw [Complex.real_smul]; push_cast; ring
  rw [e1, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have h2 : inner ℝ y G ≤ ‖y‖ * ‖G‖ := real_inner_le_norm y G
  rw [hG] at h2
  nlinarith [sq_nonneg (|m| * ‖y‖ - ‖H‖), sq_abs m, norm_nonneg y, norm_nonneg H, abs_nonneg m]

lemma nl_sub (δ : ℝ) (wt wt' : Idx P.d → ℝ) (A B : Coef P) (k : Idx P.d) (m : ℕ) :
    nl P δ wt A k m - nl P δ wt' B k m =
      -(Complex.I * (m : ℂ)) * (flux P δ wt A k m - flux P δ wt' B k m) := by
  unfold nl; ring

lemma norm_nl_sub (δ : ℝ) (wt wt' : Idx P.d → ℝ) (A B : Coef P) (k : Idx P.d) (m : ℕ) :
    ‖nl P δ wt A k m - nl P δ wt' B k m‖ =
      |(m : ℝ)| * ‖flux P δ wt A k m - flux P δ wt' B k m‖ := by
  rw [nl_sub, norm_mul, norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_natCast,
    abs_of_nonneg (Nat.cast_nonneg m)]

set_option maxHeartbeats 1600000 in
/-- **Stability estimate for the truncated energy** (the deterministic core of the mean-field
limit): a solution `A` of the particle equations with martingale part `Mc` and a mild solution `p`
of the McKean–Vlasov equation stay close on `[0,T]`, in the `H^{-1}` norm truncated to the modes
`1..F`, if they are close at time `0`, `Mc` is small on the first `F` modes and the class weights
are close. -/
theorem stability (P : Params) (δ T M : ℝ) (hM : 1 ≤ M) (hT : 0 ≤ T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : ℕ), 1 ≤ F → ∀ (μ ε : ℝ) (wt : Idx P.d → ℝ) (A p Mc : ℝ → Coef P),
      0 ≤ ε → (∀ i, 0 ≤ wt i) → ∑ i, wt i = 1 → (∀ i, |wt i - P.lam i| ≤ ε) →
      (∀ s ∈ Icc 0 T, ∀ k m, ‖A s k m‖ ≤ M) → (∀ s ∈ Icc 0 T, ∀ k m, ‖p s k m‖ ≤ M) →
      (∀ s ∈ Icc 0 T, ∀ k, A s k 0 = 1) → (∀ s ∈ Icc 0 T, ∀ k, p s k 0 = 1) →
      (∀ k m, ContinuousOn (fun s => A s k m) (Icc 0 T)) →
      (∀ k m, ContinuousOn (fun s => p s k m) (Icc 0 T)) →
      (∀ k m, ContinuousOn (fun s => Mc s k m) (Icc 0 T)) → (∀ k m, Mc 0 k m = 0) →
      (∀ k m, 1 ≤ m → ∀ t ∈ Icc 0 T, A t k m = A 0 k m +
        (∫ s in (0 : ℝ)..t, (-(((m : ℝ) ^ 2 / 2 : ℝ) : ℂ) * A s k m + nl P δ wt (A s) k m))
          + Mc t k m) →
      (∀ k m, 1 ≤ m → ∀ t ∈ Icc 0 T, p t k m = p 0 k m +
        ∫ s in (0 : ℝ)..t, (-(((m : ℝ) ^ 2 / 2 : ℝ) : ℂ) * p s k m + nl P δ P.lam (p s) k m)) →
      (∀ k m, 1 ≤ m → m ≤ F → ∀ s ∈ Icc 0 T, ‖Mc s k m‖ ≤ μ) →
      ∀ t ∈ Icc 0 T, Psi P F (fun k m => A t k m - p t k m) ≤
        C * (Psi P F (fun k m => A 0 k m - p 0 k m) + μ ^ 2 + 1 / (F : ℝ) ^ 2 + ε ^ 2) := by
  set K : ℝ := |P.K| * M with hK
  set K0 : ℝ := 2 * Bc P δ M with hK0
  set C0 : ℝ := 16 * Bc P δ M + 64 * M ^ 2 * K ^ 2 + 576 * K ^ 2 * c0 P ^ 2 * M ^ 2 with hC0
  have hM0 : 0 < M := by linarith
  have hBc := Bc_nonneg P δ M
  have hc0 : 0 ≤ c0 P := Nat.cast_nonneg _
  have hC0nn : 0 ≤ C0 := by rw [hC0]; positivity
  refine ⟨2 * Real.exp (K0 * T) * (1 + T * C0) + 16, by positivity, ?_⟩
  intro F hF μ ε wt A p Mc hε0 h0 h1 hε hA1 hp1 hA0 hp0 hAc hpc hMc hMc0 hAeq hpeq hMb t ht
  have hS0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  set y : Idx P.d → ℕ → ℝ → ℂ := fun k m s =>
    A s k m - p s k m - ouPart ((m : ℝ) ^ 2 / 2) (fun u => Mc u k m) s with hy
  have hmode : ∀ k m, 1 ≤ m → ContinuousOn (y k m) (Icc 0 T) ∧ y k m 0 = A 0 k m - p 0 k m ∧
      ∀ s ∈ Ico 0 T, HasDerivWithinAt (fun u => ‖y k m u‖ ^ 2)
        (2 * inner ℝ (y k m s) (-(((m : ℝ) ^ 2 / 2 : ℝ) : ℂ) * y k m s +
          (nl P δ wt (A s) k m - nl P δ P.lam (p s) k m))) (Ici s) s := by
    intro k m hm
    exact step_mode hT ((m : ℝ) ^ 2 / 2) (hAc k m) (hpc k m) (hMc k m)
      (continuousOn_nl δ wt hAc k m) (continuousOn_nl δ P.lam hpc k m) (hMc0 k m)
      (hAeq k m hm) (hpeq k m hm)
  -- the energy
  set Φ : ℝ → ℝ := fun s => ∑ k, P.lam k * ∑ i ∈ Finset.range F,
      ‖y k (i + 1) s‖ ^ 2 / ((i : ℝ) + 1) ^ 2 with hΦ
  set Φ' : ℝ → ℝ := fun s => ∑ k, P.lam k * ∑ i ∈ Finset.range F,
      2 * inner ℝ (y k (i + 1) s) (-((((i + 1 : ℕ) : ℝ) ^ 2 / 2 : ℝ) : ℂ) * y k (i + 1) s +
          (nl P δ wt (A s) k (i + 1) - nl P δ P.lam (p s) k (i + 1))) / ((i : ℝ) + 1) ^ 2
    with hΦ'
  have hΦc : ContinuousOn Φ (Icc 0 T) :=
    continuousOn_finsetSum _ fun k _ => continuousOn_const.mul
      (continuousOn_finsetSum _ fun i _ =>
        (((hmode k (i + 1) (by omega)).1.norm.pow 2).div_const _))
  have hΦd : ∀ s ∈ Ico 0 T, HasDerivWithinAt Φ (Φ' s) (Ici s) s := by
    intro s hs
    refine HasDerivWithinAt.fun_sum (fun k _ => ?_)
    refine HasDerivWithinAt.const_mul _ (HasDerivWithinAt.fun_sum (fun i _ => ?_))
    exact ((hmode k (i + 1) (by omega)).2.2 s hs).div_const _
  set r0 : ℝ := 64 * M ^ 2 * K ^ 2 / ((F : ℝ) + 1) ^ 2 + 576 * K ^ 2 * c0 P ^ 2 * (ε ^ 2 * M ^ 2)
    with hr0
  have hpt : ∀ s ∈ Icc 0 T, Φ' s ≤
      Bc P δ M * Psi P F (fun k m => A s k m - p s k m) + r0 := by
    intro s hs
    have := flux_energy δ hM hF hε0 h0 h1 hε (hA1 s hs) (hp1 s hs) (hA0 s hs) (hp0 s hs)
    calc Φ' s ≤ ∑ k, P.lam k * ∑ i ∈ Finset.range F,
          ‖flux P δ wt (A s) k (i + 1) - flux P δ P.lam (p s) k (i + 1)‖ ^ 2 / ((i : ℝ) + 1) ^ 2 := by
          refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun i _ => ?_) (P.lam_pos k).le
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          exact energy_pointwise (((i + 1 : ℕ) : ℝ)) _ _ _
            (norm_nl_sub δ wt P.lam (A s) (p s) k (i + 1))
      _ ≤ _ := by linarith [this, hr0]
  have hΨΦ : ∀ s ∈ Icc 0 T, Psi P F (fun k m => A s k m - p s k m) ≤ 2 * Φ s + 16 * μ ^ 2 := by
    intro s hs
    have hterm : ∀ k, ∀ i ∈ Finset.range F,
        ‖A s k (i + 1) - p s k (i + 1)‖ ^ 2 / ((i : ℝ) + 1) ^ 2 ≤
          2 * (‖y k (i + 1) s‖ ^ 2 / ((i : ℝ) + 1) ^ 2) + 8 * μ ^ 2 * (1 / ((i : ℝ) + 1) ^ 2) := by
      intro k i hi
      have hiF : i + 1 ≤ F := Finset.mem_range.mp hi
      have hz := norm_ouPart_le (M := fun u => Mc u k (i + 1)) hT (hMb k (i + 1) (by omega) hiF)
        (a := ((i + 1 : ℕ) : ℝ) ^ 2 / 2) (by positivity) hs
      have e : A s k (i + 1) - p s k (i + 1) = y k (i + 1) s +
          ouPart (((i + 1 : ℕ) : ℝ) ^ 2 / 2) (fun u => Mc u k (i + 1)) s := by
        simp only [hy]; ring
      have h1 : ‖A s k (i + 1) - p s k (i + 1)‖ ≤ ‖y k (i + 1) s‖ + 2 * μ := by
        rw [e]; exact (norm_add_le _ _).trans (by linarith)
      have h2 : ‖A s k (i + 1) - p s k (i + 1)‖ ^ 2 ≤ 2 * ‖y k (i + 1) s‖ ^ 2 + 8 * μ ^ 2 := by
        have h3 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        nlinarith [sq_nonneg (‖y k (i + 1) s‖ - 2 * μ)]
      have hpos : (0 : ℝ) < ((i : ℝ) + 1) ^ 2 := by positivity
      calc _ ≤ (2 * ‖y k (i + 1) s‖ ^ 2 + 8 * μ ^ 2) / ((i : ℝ) + 1) ^ 2 :=
            div_le_div_of_nonneg_right h2 hpos.le
        _ = _ := by ring
    calc Psi P F (fun k m => A s k m - p s k m)
        ≤ ∑ k, P.lam k * ∑ i ∈ Finset.range F, (2 * (‖y k (i + 1) s‖ ^ 2 / ((i : ℝ) + 1) ^ 2) +
            8 * μ ^ 2 * (1 / ((i : ℝ) + 1) ^ 2)) :=
          Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun i hi => hterm k i hi) (P.lam_pos k).le
      _ = 2 * Φ s + 8 * μ ^ 2 * ∑ k, P.lam k * ∑ i ∈ Finset.range F, 1 / ((i : ℝ) + 1) ^ 2 := by
          have e : ∀ k, P.lam k * ∑ i ∈ Finset.range F, (2 * (‖y k (i + 1) s‖ ^ 2 / ((i : ℝ) + 1) ^ 2)
              + 8 * μ ^ 2 * (1 / ((i : ℝ) + 1) ^ 2)) =
              2 * (P.lam k * ∑ i ∈ Finset.range F, ‖y k (i + 1) s‖ ^ 2 / ((i : ℝ) + 1) ^ 2)
              + 8 * μ ^ 2 * (P.lam k * ∑ i ∈ Finset.range F, 1 / ((i : ℝ) + 1) ^ 2) := by
            intro k
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
          simp_rw [e]
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ 2 * Φ s + 16 * μ ^ 2 := by
          have h2 : ∑ k, P.lam k * ∑ i ∈ Finset.range F, 1 / ((i : ℝ) + 1) ^ 2 ≤ 2 := by
            calc _ ≤ ∑ k, P.lam k * 2 := Finset.sum_le_sum fun k _ =>
                  mul_le_mul_of_nonneg_left (sum_inv_sq_le F) (P.lam_pos k).le
              _ = 2 := by rw [← Finset.sum_mul, P.sum_lam, one_mul]
          nlinarith [sq_nonneg μ]
  set e0 : ℝ := 16 * Bc P δ M * μ ^ 2 + r0 with he0
  have hr0nn : 0 ≤ r0 := by rw [hr0]; positivity
  have he0nn : 0 ≤ e0 := by rw [he0]; positivity
  have hbound : ∀ s ∈ Ico 0 T, Φ' s ≤ K0 * Φ s + e0 := by
    intro s hs
    have hs' : s ∈ Icc 0 T := ⟨hs.1, hs.2.le⟩
    have h1 := hpt s hs'
    have h2 := mul_le_mul_of_nonneg_left (hΨΦ s hs') hBc
    rw [hK0, he0]; nlinarith
  have hΦ0 : Φ 0 = Psi P F (fun k m => A 0 k m - p 0 k m) := by
    simp only [hΦ, Psi, psi]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(hmode k (i + 1) (by omega)).2.1]
  have hΦ0nn : 0 ≤ Φ 0 := by rw [hΦ0]; exact Psi_nonneg _ _ _
  have hG := le_gronwallBound_of_liminf_deriv_right_le (f := Φ) (f' := Φ') hΦc
    (fun s hs r hr => by
      have := (hΦd s hs).liminf_right_slope_le hr
      simpa [slope_def_field, div_eq_inv_mul] using this) le_rfl hbound t ht
  have hK0nn : 0 ≤ K0 := by rw [hK0]; positivity
  have ht0' : (0 : ℝ) ≤ t - 0 := by linarith [ht.1]
  have hG2 := gronwallBound_le_exp hΦ0nn hK0nn he0nn ht0'
  have hG3 : Φ t ≤ (Φ 0 + e0 * T) * Real.exp (K0 * T) := by
    refine hG.trans (hG2.trans ?_)
    have ht0 : t - 0 ≤ T := by linarith [ht.2]
    have h1 : e0 * (t - 0) ≤ e0 * T := mul_le_mul_of_nonneg_left ht0 he0nn
    have h2 : Real.exp (K0 * (t - 0)) ≤ Real.exp (K0 * T) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht0 hK0nn)
    exact mul_le_mul (by linarith) h2 (Real.exp_pos _).le (by positivity)
  -- conclusion
  have hr0le : r0 ≤ C0 * (1 / (F : ℝ) ^ 2 + ε ^ 2) := by
    have hF' : (0 : ℝ) < F := by exact_mod_cast hF
    have hKM : 0 ≤ M ^ 2 * K ^ 2 := by positivity
    have h1 : 64 * M ^ 2 * K ^ 2 / ((F : ℝ) + 1) ^ 2 ≤ 64 * M ^ 2 * K ^ 2 * (1 / (F : ℝ) ^ 2) := by
      rw [← mul_div_assoc, mul_one]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
    have h2 : 64 * M ^ 2 * K ^ 2 * (1 / (F : ℝ) ^ 2) ≤ C0 * (1 / (F : ℝ) ^ 2) := by
      have : (0 : ℝ) ≤ 1 / (F : ℝ) ^ 2 := by positivity
      refine mul_le_mul_of_nonneg_right ?_ this
      rw [hC0]; nlinarith [mul_nonneg (sq_nonneg K) (sq_nonneg (c0 P)), sq_nonneg M]
    have h3 : 576 * K ^ 2 * c0 P ^ 2 * (ε ^ 2 * M ^ 2) ≤ C0 * ε ^ 2 := by
      have : C0 * ε ^ 2 - 576 * K ^ 2 * c0 P ^ 2 * (ε ^ 2 * M ^ 2) =
          (16 * Bc P δ M + 64 * M ^ 2 * K ^ 2) * ε ^ 2 := by rw [hC0]; ring
      have : 0 ≤ (16 * Bc P δ M + 64 * M ^ 2 * K ^ 2) * ε ^ 2 := by positivity
      linarith
    rw [hr0]; nlinarith
  have he0le : e0 ≤ C0 * (μ ^ 2 + 1 / (F : ℝ) ^ 2 + ε ^ 2) := by
    have h3 : 16 * Bc P δ M * μ ^ 2 ≤ C0 * μ ^ 2 := by
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg μ)
      rw [hC0]; nlinarith [mul_nonneg (sq_nonneg K) (sq_nonneg (c0 P)), sq_nonneg M,
        mul_nonneg (sq_nonneg M) (sq_nonneg K), mul_nonneg (mul_nonneg (sq_nonneg K) (sq_nonneg (c0 P))) (sq_nonneg M)]
    rw [he0]; nlinarith
  have hΨ0 := Psi_nonneg P F (fun k m => A 0 k m - p 0 k m)
  have hQ : 0 ≤ μ ^ 2 + 1 / (F : ℝ) ^ 2 + ε ^ 2 := by positivity
  have hEx : 1 ≤ Real.exp (K0 * T) := Real.one_le_exp (by positivity)
  have hfin := hΨΦ t ht
  rw [hΦ0] at hG3
  have hexp0 := Real.exp_pos (K0 * T)
  set Ex := Real.exp (K0 * T) with hEx_def
  set Ψ0 := Psi P F (fun k m => A 0 k m - p 0 k m) with hΨ0def
  set Q := μ ^ 2 + 1 / (F : ℝ) ^ 2 + ε ^ 2 with hQdef
  calc Psi P F (fun k m => A t k m - p t k m) ≤ 2 * Φ t + 16 * μ ^ 2 := hfin
    _ ≤ 2 * ((Ψ0 + e0 * T) * Ex) + 16 * μ ^ 2 := by linarith
    _ ≤ 2 * ((Ψ0 + C0 * Q * T) * Ex) + 16 * Q := by
        have h1 : e0 * T ≤ C0 * Q * T := mul_le_mul_of_nonneg_right he0le hT
        have h2 : (Ψ0 + e0 * T) * Ex ≤ (Ψ0 + C0 * Q * T) * Ex :=
          mul_le_mul_of_nonneg_right (by linarith) hexp0.le
        have h3 : μ ^ 2 ≤ Q := by
          rw [hQdef]
          have : (0 : ℝ) ≤ 1 / (F : ℝ) ^ 2 := by positivity
          linarith [sq_nonneg ε]
        linarith
    _ ≤ (2 * Ex * (1 + T * C0) + 16) * (Ψ0 + Q) := by
        have hTC : 0 ≤ T * C0 := mul_nonneg hT hC0nn
        have key : (2 * Ex * (1 + T * C0) + 16) * (Ψ0 + Q) - (2 * ((Ψ0 + C0 * Q * T) * Ex) + 16 * Q)
            = 2 * Ex * Q + 2 * Ex * (T * C0) * Ψ0 + 16 * Ψ0 := by ring
        have h4 := mul_nonneg hexp0.le hQ
        have h5 := mul_nonneg (mul_nonneg hexp0.le hTC) hΨ0
        linarith
    _ = _ := by rw [hQdef]; ring

end Stability

/-! ## Fourier coefficients of the empirical measure along the particle system -/

section Particles

open Kuramoto.Weak

variable {P : Params} {δ : ℝ} {w : ℕ → Idx P.d} {N : ℕ}

/-- The Fourier mode `e^{-imθ}`. -/
def eN (m : ℕ) (θ : ℝ) : ℂ := Complex.exp (((-(m * θ) : ℝ) : ℂ) * Complex.I)

lemma eN_re (m : ℕ) (θ : ℝ) : (eN m θ).re = Real.cos (m * θ) := by
  rw [eN, Complex.exp_ofReal_mul_I_re, Real.cos_neg]

lemma eN_im (m : ℕ) (θ : ℝ) : (eN m θ).im = -Real.sin (m * θ) := by
  rw [eN, Complex.exp_ofReal_mul_I_im, Real.sin_neg]

lemma eN_zero (θ : ℝ) : eN 0 θ = 1 := by simp [eN]

lemma norm_eN (m : ℕ) (θ : ℝ) : ‖eN m θ‖ = 1 := by
  rw [eN, Complex.norm_exp_ofReal_mul_I]

/-- The empirical Fourier coefficients `(1/Nᵏ) ∑_{j ∈ class k} e^{-imx_j}`. -/
def Aemp (P : Params) (w : ℕ → Idx P.d) (N : ℕ) (y : Fin N → ℝ) : Coef P := fun k m =>
  (((classCount P w N k : ℝ)⁻¹ : ℝ) : ℂ) *
    ∑ j ∈ Finset.univ.filter (fun j : Fin N => w j = k), eN m (y j)

lemma re_Aemp (y : Fin N → ℝ) (k : Idx P.d) (m : ℕ) :
    (Aemp P w N y k m).re = (classCount P w N k : ℝ)⁻¹ *
      ∑ j ∈ Finset.univ.filter (fun j : Fin N => w j = k), Real.cos (m * y j) := by
  rw [Aemp, Complex.re_ofReal_mul, Complex.re_sum]
  simp only [eN_re]

lemma im_Aemp (y : Fin N → ℝ) (k : Idx P.d) (m : ℕ) :
    (Aemp P w N y k m).im = -((classCount P w N k : ℝ)⁻¹ *
      ∑ j ∈ Finset.univ.filter (fun j : Fin N => w j = k), Real.sin (m * y j)) := by
  rw [Aemp, Complex.im_ofReal_mul, Complex.im_sum]
  simp only [eN_im, Finset.sum_neg_distrib]; ring

lemma norm_Aemp_le (hpos : ∀ k, 0 < classCount P w N k) (y : Fin N → ℝ) (k : Idx P.d) (m : ℕ) :
    ‖Aemp P w N y k m‖ ≤ 1 := by
  rw [Aemp, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_inv, Nat.abs_cast]
  have hk : (0 : ℝ) < classCount P w N k := by exact_mod_cast hpos k
  calc (classCount P w N k : ℝ)⁻¹ * ‖∑ j ∈ Finset.univ.filter (fun j : Fin N => w j = k), eN m (y j)‖
      ≤ (classCount P w N k : ℝ)⁻¹ * (classCount P w N k : ℝ) := by
        gcongr
        calc _ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin N => w j = k), ‖eN m (y j)‖ :=
              norm_sum_le _ _
          _ = _ := by
              simp only [norm_eN, Finset.sum_const, card_filter_fin_eq_classCount, nsmul_eq_mul,
                mul_one]
    _ = 1 := inv_mul_cancel₀ hk.ne'

lemma Aemp_zero (hpos : ∀ k, 0 < classCount P w N k) (y : Fin N → ℝ) (k : Idx P.d) :
    Aemp P w N y k 0 = 1 := by
  have hk : (classCount P w N k : ℝ) ≠ 0 := by exact_mod_cast (hpos k).ne'
  simp only [Aemp, eN_zero, Finset.sum_const, card_filter_fin_eq_classCount, nsmul_eq_mul, mul_one]
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, inv_mul_cancel₀ hk]; simp

/-- Multiplication of `e^{-imθ}` by `a cos θ + b sin θ` shifts the mode by `±1`. -/
lemma trig_mode (a b θ : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    ((a * Real.cos θ + b * Real.sin θ : ℝ) : ℂ) * eN m θ =
      (((a : ℂ) - Complex.I * b) / 2) * eN (m - 1) θ +
        (((a : ℂ) + Complex.I * b) / 2) * eN (m + 1) θ := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  set q : ℂ := Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) with hq
  set p : ℂ := Complex.exp (((θ : ℝ) : ℂ) * Complex.I) with hp
  have hpq : p * q = 1 := by
    rw [hp, hq, ← Complex.exp_add]; simp
  have e1 : eN (n + 1) θ = eN n θ * q := by
    rw [eN, eN, hq, ← Complex.exp_add]; congr 1; push_cast; ring
  have e2 : eN (n + 1 + 1) θ = eN n θ * q ^ 2 := by
    rw [eN, eN, hq, ← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; push_cast; ring
  have hc : Complex.cos (θ : ℂ) = (p + q) / 2 := by
    rw [Complex.cos, hp, hq]; simp only [Complex.ofReal_neg, neg_mul]
  have hs : Complex.sin (θ : ℂ) = (q - p) * Complex.I / 2 := by
    rw [Complex.sin, hp, hq]; simp only [Complex.ofReal_neg, neg_mul]
  simp only [Nat.add_sub_cancel]
  rw [e1, e2]
  push_cast
  rw [hc, hs]
  linear_combination (eN n θ * ((a : ℂ) / 2 - Complex.I * b / 2) * 1) * hpq

/-- The drift of rotator `j` is `δ ω + a cos x_j + b sin x_j`, `a = K sinMom`, `b = -K cosMom`. -/
lemma drift_form (hpos : ∀ k, 0 < classCount P w N k) (y : Fin N → ℝ) (j : Fin N) :
    drift P δ w N y j = δ * P.ω (w j) +
      acoef P (propN P w N) (Aemp P w N y) * Real.cos (y j) +
      bcoef P (propN P w N) (Aemp P w N y) * Real.sin (y j) := by
  rw [drift_regroup P δ w N hpos]
  unfold acoef bcoef sinMom cosMom
  simp only [re_Aemp, im_Aemp, Nat.cast_one, one_mul]
  have : ∀ i : Idx P.d, propN P w N i * Jmu P w N y i (y j) =
      -P.K * Real.sin (y j) * (propN P w N i * ((classCount P w N i : ℝ)⁻¹ *
        ∑ l ∈ Finset.univ.filter (fun l : Fin N => w l = i), Real.cos (y l)))
      + P.K * Real.cos (y j) * (propN P w N i * ((classCount P w N i : ℝ)⁻¹ *
        ∑ l ∈ Finset.univ.filter (fun l : Fin N => w l = i), Real.sin (y l))) := by
    intro i
    unfold Jmu Jker cls
    simp only [Real.sin_sub, mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [neg_mul, Finset.sum_neg_distrib, mul_neg, mul_add]
  ring

/-- `(1/Nᵏ) ∑_{j ∈ class k} drift_j e^{-imx_j}` is the flux coefficient. -/
lemma drift_avg (hpos : ∀ k, 0 < classCount P w N k) (y : Fin N → ℝ) (k : Idx P.d) {m : ℕ}
    (hm : 1 ≤ m) :
    (((classCount P w N k : ℝ)⁻¹ : ℝ) : ℂ) * ∑ j ∈ Finset.univ.filter (fun j : Fin N => w j = k),
        ((drift P δ w N y j : ℝ) : ℂ) * eN m (y j) =
      flux P δ (propN P w N) (Aemp P w N y) k m := by
  have e : ∀ j ∈ Finset.univ.filter (fun j : Fin N => w j = k),
      ((drift P δ w N y j : ℝ) : ℂ) * eN m (y j) =
        ((δ * P.ω k : ℝ) : ℂ) * eN m (y j) +
        (cMin P (propN P w N) (Aemp P w N y) * eN (m - 1) (y j) +
          cPlu P (propN P w N) (Aemp P w N y) * eN (m + 1) (y j)) := by
    intro j hj
    have hjk : w j = k := (Finset.mem_filter.mp hj).2
    rw [drift_form hpos, hjk, add_assoc, Complex.ofReal_add, add_mul,
      trig_mode _ _ _ hm]
    rfl
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum]
  unfold flux Aemp
  ring

/-! ### The Itô identity for one Fourier mode -/

lemma dθθ_cos (n : ℕ) (s θ : ℝ) :
    Ito.dθθ (fun _ θ => Real.cos (n * θ)) s θ = -((n : ℝ) ^ 2 * Real.cos (n * θ)) := by
  have h1 : _root_.deriv (fun θ : ℝ => Real.cos (n * θ)) = fun θ => -(n * Real.sin (n * θ)) := by
    funext θ; exact Ito.dθ_cos n s θ
  have h2 : HasDerivAt (fun θ : ℝ => -((n : ℝ) * Real.sin (n * θ)))
      (-((n : ℝ) * (Real.cos (n * θ) * (n * 1)))) θ :=
    ((((hasDerivAt_id' θ).const_mul (n : ℝ)).sin).const_mul (n : ℝ)).neg
  unfold Ito.dθθ
  simp only [h1]
  rw [h2.deriv]; ring

lemma dθθ_sin (n : ℕ) (s θ : ℝ) :
    Ito.dθθ (fun _ θ => Real.sin (n * θ)) s θ = -((n : ℝ) ^ 2 * Real.sin (n * θ)) := by
  have h1 : _root_.deriv (fun θ : ℝ => Real.sin (n * θ)) = fun θ => (n * Real.cos (n * θ)) := by
    funext θ; exact Ito.dθ_sin n s θ
  have h2 : HasDerivAt (fun θ : ℝ => ((n : ℝ) * Real.cos (n * θ)))
      (((n : ℝ) * (-Real.sin (n * θ) * (n * 1)))) θ :=
    (((hasDerivAt_id' θ).const_mul (n : ℝ)).cos).const_mul (n : ℝ)
  unfold Ito.dθθ
  simp only [h1]
  rw [h2.deriv]; ring

lemma dt_const_fun (c : ℝ → ℝ) (s θ : ℝ) : Ito.dt (fun _ θ => c θ) s θ = 0 := by
  simp [Ito.dt]

lemma genInt_cos (n : ℕ) (x : ℝ≥0 → Fin N → ℝ) (j : Fin N) (s : ℝ) :
    Ito.genInt P δ w N (fun _ θ => Real.cos (n * θ)) x j s =
      -((n : ℝ) ^ 2 / 2) * Real.cos (n * x s.toNNReal j) -
        n * drift P δ w N (x s.toNNReal) j * Real.sin (n * x s.toNNReal j) := by
  unfold Ito.genInt
  rw [dt_const_fun, dθθ_cos, Ito.dθ_cos]; ring

lemma genInt_sin (n : ℕ) (x : ℝ≥0 → Fin N → ℝ) (j : Fin N) (s : ℝ) :
    Ito.genInt P δ w N (fun _ θ => Real.sin (n * θ)) x j s =
      -((n : ℝ) ^ 2 / 2) * Real.sin (n * x s.toNNReal j) +
        n * drift P δ w N (x s.toNNReal) j * Real.cos (n * x s.toNNReal j) := by
  unfold Ito.genInt
  rw [dt_const_fun, dθθ_sin, Ito.dθ_sin]; ring

/-- The per-particle complex martingale part `m^{cos}_j - i m^{sin}_j` (Itô formula for
`e^{-imx_j}`). -/
def partC (δ : ℝ) (w : ℕ → Idx P.d) (N : ℕ) (m : ℕ) (x : ℝ≥0 → Fin N → ℝ) (j : Fin N)
    (t : ℝ≥0) : ℂ :=
  ((Ito.partMart P δ w N (fun _ θ => Real.cos (m * θ)) x j t : ℝ) : ℂ) -
    Complex.I * ((Ito.partMart P δ w N (fun _ θ => Real.sin (m * θ)) x j t : ℝ) : ℂ)

lemma eN_eq (m : ℕ) (θ : ℝ) : eN m θ = (Real.cos (m * θ) : ℂ) - Complex.I * (Real.sin (m * θ) : ℂ) := by
  apply Complex.ext
  · rw [eN_re]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
      Complex.I_im]; ring
  · rw [eN_im]
    simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re]; ring

lemma partC_eq (m : ℕ) {x : ℝ≥0 → Fin N → ℝ} (hx : Continuous x) (j : Fin N) (t : ℝ≥0) :
    partC (P := P) δ w N m x j t = eN m (x t j) - eN m (x 0 j) -
      ∫ s in (0 : ℝ)..t, (-((m : ℝ) ^ 2 / 2 : ℝ) * eN m (x s.toNNReal j) -
        Complex.I * (m : ℂ) * ((drift P δ w N (x s.toNNReal) j : ℝ) : ℂ) * eN m (x s.toNNReal j)) := by
  have hxs : Continuous fun s : ℝ => x s.toNNReal := hx.comp continuous_real_toNNReal
  have hxj : Continuous fun s : ℝ => x s.toNNReal j := (continuous_apply j).comp hxs
  have hdr : Continuous fun s : ℝ => drift P δ w N (x s.toNNReal) j :=
    (continuous_apply j).comp ((drift_lipschitz P δ w N).continuous.comp hxs)
  have hc : Continuous fun s : ℝ => Ito.genInt P δ w N (fun _ θ => Real.cos (m * θ)) x j s := by
    simp only [genInt_cos]; fun_prop
  have hs : Continuous fun s : ℝ => Ito.genInt P δ w N (fun _ θ => Real.sin (m * θ)) x j s := by
    simp only [genInt_sin]; fun_prop
  unfold partC Ito.partMart
  simp only [Complex.ofReal_sub]
  rw [eN_eq, eN_eq]
  have e : ∀ s : ℝ, (-((m : ℝ) ^ 2 / 2 : ℝ) * eN m (x s.toNNReal j) -
        Complex.I * (m : ℂ) * ((drift P δ w N (x s.toNNReal) j : ℝ) : ℂ) * eN m (x s.toNNReal j)) =
      ((Ito.genInt P δ w N (fun _ θ => Real.cos (m * θ)) x j s : ℝ) : ℂ) -
        Complex.I * ((Ito.genInt P δ w N (fun _ θ => Real.sin (m * θ)) x j s : ℝ) : ℂ) := by
    intro s
    rw [genInt_cos, genInt_sin, eN_eq]
    simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_div,
      Complex.ofReal_pow, Complex.ofReal_natCast, Complex.ofReal_add, Complex.ofReal_ofNat]
    linear_combination (((m : ℂ) * (drift P δ w N (x s.toNNReal) j : ℂ) *
      (Real.sin (m * x s.toNNReal j) : ℂ))) * Complex.I_sq
  simp only [e]
  have hI1 : IntervalIntegrable (fun s : ℝ =>
      ((Ito.genInt P δ w N (fun _ θ => Real.cos (m * θ)) x j s : ℝ) : ℂ)) volume 0 t :=
    (Complex.continuous_ofReal.comp hc).intervalIntegrable _ _
  have hI2 : IntervalIntegrable (fun s : ℝ => Complex.I *
      ((Ito.genInt P δ w N (fun _ θ => Real.sin (m * θ)) x j s : ℝ) : ℂ)) volume 0 t :=
    (continuous_const.mul (Complex.continuous_ofReal.comp hs)).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub hI1 hI2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal]
  ring

/-- Averaged complex martingale of class `k`, mode `m`: `(1/Nᵏ) ∑_{j ∈ class k} partC`. -/
def McP (δ : ℝ) (w : ℕ → Idx P.d) (N : ℕ) (m : ℕ) (x : ℝ≥0 → Fin N → ℝ) (t : ℝ≥0)
    (k : Idx P.d) : ℂ :=
  (((classCount P w N k : ℝ)⁻¹ : ℝ) : ℂ) *
    ∑ j ∈ Finset.univ.filter (fun j : Fin N => w j = k), partC (P := P) δ w N m x j t

lemma avg_integrand (hpos : ∀ k, 0 < classCount P w N k) (y : Fin N → ℝ) (k : Idx P.d) {m : ℕ}
    (hm : 1 ≤ m) :
    (((classCount P w N k : ℝ)⁻¹ : ℝ) : ℂ) * ∑ j ∈ Finset.univ.filter (fun j : Fin N => w j = k),
      (-((m : ℝ) ^ 2 / 2 : ℝ) * eN m (y j) -
        Complex.I * (m : ℂ) * ((drift P δ w N y j : ℝ) : ℂ) * eN m (y j)) =
    -(((m : ℝ) ^ 2 / 2 : ℝ) : ℂ) * Aemp P w N y k m + nl P δ (propN P w N) (Aemp P w N y) k m := by
  have h := drift_avg (δ := δ) hpos y k hm
  have e : ∀ j ∈ Finset.univ.filter (fun j : Fin N => w j = k),
      (-((m : ℝ) ^ 2 / 2 : ℝ) * eN m (y j) -
        Complex.I * (m : ℂ) * ((drift P δ w N y j : ℝ) : ℂ) * eN m (y j)) =
      -(((m : ℝ) ^ 2 / 2 : ℝ) : ℂ) * eN m (y j) -
        Complex.I * (m : ℂ) * (((drift P δ w N y j : ℝ) : ℂ) * eN m (y j)) := by
    intro j _; ring
  rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, mul_sub,
    nl, ← h, Aemp]
  ring

lemma aemp_eq (hpos : ∀ k, 0 < classCount P w N k) {x : ℝ≥0 → Fin N → ℝ} (hx : Continuous x)
    {m : ℕ} (hm : 1 ≤ m) (k : Idx P.d) (t : ℝ≥0) :
    Aemp P w N (x t) k m = Aemp P w N (x 0) k m +
      (∫ s in (0 : ℝ)..t, (-(((m : ℝ) ^ 2 / 2 : ℝ) : ℂ) * Aemp P w N (x s.toNNReal) k m +
        nl P δ (propN P w N) (Aemp P w N (x s.toNNReal)) k m)) + McP (P := P) δ w N m x t k := by
  have hxs : Continuous fun s : ℝ => x s.toNNReal := hx.comp continuous_real_toNNReal
  have hxj : ∀ j, Continuous fun s : ℝ => x s.toNNReal j := fun j => (continuous_apply j).comp hxs
  have hdr : ∀ j, Continuous fun s : ℝ => drift P δ w N (x s.toNNReal) j := fun j =>
    (continuous_apply j).comp ((drift_lipschitz P δ w N).continuous.comp hxs)
  have hcont : ∀ j, Continuous fun s : ℝ => (-((m : ℝ) ^ 2 / 2 : ℝ) * eN m (x s.toNNReal j) -
        Complex.I * (m : ℂ) * ((drift P δ w N (x s.toNNReal) j : ℝ) : ℂ) * eN m (x s.toNNReal j)) := by
    intro j
    have : Continuous fun s : ℝ => eN m (x s.toNNReal j) := by
      unfold eN; fun_prop
    have h2 : Continuous fun s : ℝ => ((drift P δ w N (x s.toNNReal) j : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp (hdr j)
    fun_prop
  have hint : ∀ j ∈ Finset.univ.filter (fun j : Fin N => w j = k), IntervalIntegrable
      (fun s : ℝ => (-((m : ℝ) ^ 2 / 2 : ℝ) * eN m (x s.toNNReal j) -
        Complex.I * (m : ℂ) * ((drift P δ w N (x s.toNNReal) j : ℝ) : ℂ) * eN m (x s.toNNReal j)))
      volume 0 t := fun j _ => (hcont j).intervalIntegrable _ _
  have hI : (∫ s in (0 : ℝ)..t, (-(((m : ℝ) ^ 2 / 2 : ℝ) : ℂ) * Aemp P w N (x s.toNNReal) k m +
        nl P δ (propN P w N) (Aemp P w N (x s.toNNReal)) k m)) =
      (((classCount P w N k : ℝ)⁻¹ : ℝ) : ℂ) * ∑ j ∈ Finset.univ.filter (fun j : Fin N => w j = k),
        ∫ s in (0 : ℝ)..t, (-((m : ℝ) ^ 2 / 2 : ℝ) * eN m (x s.toNNReal j) -
          Complex.I * (m : ℂ) * ((drift P δ w N (x s.toNNReal) j : ℝ) : ℂ) *
            eN m (x s.toNNReal j)) := by
    rw [← intervalIntegral.integral_finsetSum hint, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ => ?_
    exact (avg_integrand (δ := δ) hpos _ k hm).symm
  rw [hI, McP]
  have hc : ∀ j ∈ Finset.univ.filter (fun j : Fin N => w j = k),
      partC (P := P) δ w N m x j t = eN m (x t j) - eN m (x 0 j) -
      ∫ s in (0 : ℝ)..t, (-((m : ℝ) ^ 2 / 2 : ℝ) * eN m (x s.toNNReal j) -
        Complex.I * (m : ℂ) * ((drift P δ w N (x s.toNNReal) j : ℝ) : ℂ) * eN m (x s.toNNReal j)) :=
    fun j _ => partC_eq m hx j t
  rw [Finset.sum_congr rfl hc, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Aemp, Aemp,
    Finset.mul_sum, Finset.mul_sum]
  simp only [mul_sub, Finset.mul_sum]
  abel

end Particles

section Noise

variable {P : Params} {δ : ℝ} {w : ℕ → Idx P.d} {N : ℕ}

/-- `σ_N = ∑_k (λᵏ)²/Nᵏ`, the noise variance factor. -/
def sigN (P : Params) (w : ℕ → Idx P.d) (N : ℕ) : ℝ :=
  ∑ k : Idx P.d, P.lam k ^ 2 / classCount P w N k

lemma brPath_sub_le (F : ℝ → Idx P.d → ℝ → ℝ) (hF : Ito.IsTestVec F) {x : ℝ≥0 → Fin N → ℝ}
    (hx : Continuous x) {C : ℝ} (hC : ∀ s k θ, |Ito.dθ (fun s θ => F s k θ) s θ| ≤ C)
    {s t : ℝ≥0} (hst : s ≤ t) :
    Ito.brPath P w N F x t - Ito.brPath P w N F x s ≤
      ((t : ℝ) - s) * sigN P w N * C ^ 2 := by
  have hxs : Continuous fun u : ℝ => x u.toNNReal := hx.comp continuous_real_toNNReal
  unfold Ito.brPath sigN
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ => ?_
  have hint : ∀ j ∈ Finset.univ.filter (fun j : Fin N => w j = k),
      (∫ u in (0 : ℝ)..t, (Ito.dθ (fun s θ => F s k θ) u (x u.toNNReal j)) ^ 2) -
        (∫ u in (0 : ℝ)..s, (Ito.dθ (fun s θ => F s k θ) u (x u.toNNReal j)) ^ 2) ≤
        C ^ 2 * ((t : ℝ) - s) := by
    intro j _
    have hc : Continuous fun u : ℝ => (Ito.dθ (fun s θ => F s k θ) u (x u.toNNReal j)) ^ 2 :=
      ((Ito.continuous_dθ (hF k).1).comp
        (continuous_id.prodMk ((continuous_apply j).comp hxs))).pow 2
    rw [intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (s : ℝ)) (b := t)
      (f := fun u => (Ito.dθ (fun s θ => F s k θ) u (x u.toNNReal j)) ^ 2) (C := C ^ 2)
      (fun u _ => by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hC _ _ _) 2)
    have hst' : (s : ℝ) ≤ t := NNReal.coe_le_coe.2 hst
    simpa [abs_of_nonneg (sub_nonneg.2 hst')] using (le_abs_self _).trans this
  have hsum := (Finset.sum_le_sum hint).trans_eq (by
    rw [Finset.sum_const, card_filter_fin_eq_classCount, nsmul_eq_mul])
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  by_cases h0 : classCount P w N k = 0
  · have : (Finset.univ.filter (fun j : Fin N => w j = k)) = ∅ := by
      rw [← Finset.card_eq_zero, card_filter_fin_eq_classCount, h0]
    simp [this, h0]
  · have hpos : (0 : ℝ) < classCount P w N k := by exact_mod_cast Nat.pos_of_ne_zero h0
    calc (P.lam k / classCount P w N k) ^ 2 *
          ∑ j ∈ Finset.univ.filter (fun j : Fin N => w j = k),
            ((∫ u in (0 : ℝ)..t, (Ito.dθ (fun s θ => F s k θ) u (x u.toNNReal j)) ^ 2) -
        (∫ u in (0 : ℝ)..s, (Ito.dθ (fun s θ => F s k θ) u (x u.toNNReal j)) ^ 2))
        ≤ (P.lam k / classCount P w N k) ^ 2 * (classCount P w N k * (C ^ 2 * ((t : ℝ) - s))) := by
          gcongr
      _ = ((t : ℝ) - s) * (P.lam k ^ 2 / classCount P w N k) * C ^ 2 := by
          field_simp

end Noise

section Grid

variable {P : Params} {δ : ℝ} {w : ℕ → Idx P.d} {N : ℕ} {Ω : Type*} [m : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {S : ParticleSystem P δ w N μ}

/-- Doob's maximal inequality for `M^F` on the grid `{k h}`, `k ≤ n`, `h = T/n`. -/
theorem grid_bound (I : Ito.ItoInterface S) {F : ℝ → Idx P.d → ℝ → ℝ} (hF : Ito.IsTestVec F)
    {C : ℝ} (hC : ∀ s k θ, |Ito.dθ (fun s θ => F s k θ) s θ| ≤ C) (hC0 : 0 < C)
    (hσ : 0 < sigN P w N) {T : ℝ≥0} (hT : 0 < T) {n : ℕ} (hn : 0 < n) {a : ℝ} (ha : 0 < a) :
    μ.real {ω | ∃ k ≤ n, a < |Ito.Mproc S F ((k : ℝ≥0) * (T / n)) ω|} ≤
      n * (2 * Real.exp (1 / 2) * 2 * (((T / n : ℝ≥0) : ℝ) * sigN P w N * C ^ 2)) / a ^ 2 := by
  set h : ℝ≥0 := T / n with hh
  have hnpos : (0 : ℝ≥0) < n := by exact_mod_cast hn
  have hhpos : 0 < h := div_pos hT hnpos
  set v : ℝ := (h : ℝ) * sigN P w N * C ^ 2 with hv
  have hvpos : 0 < v := by
    have : (0 : ℝ) < h := by exact_mod_cast hhpos
    positivity
  have hmono : ∀ i j : ℕ, i ≤ j → (i : ℝ≥0) * h ≤ (j : ℝ≥0) * h := fun i j hij => by
    gcongr
  set 𝒢 : MeasureTheory.Filtration ℕ m :=
    ⟨fun i => I.ℱ ((i : ℝ≥0) * h), fun i j hij => I.ℱ.mono (hmono i j hij),
      fun i => I.ℱ.le _⟩ with h𝒢
  set f : ℕ → Ω → ℝ := fun i ω => Ito.Mproc S F ((i : ℝ≥0) * h) ω with hf
  set z : ℕ → Ω → ℝ := fun i ω => f i ω - f (i - 1) ω with hz
  have hzs : ∀ i, z (i + 1) = fun ω => f (i + 1) ω - f i ω := fun i => by simp [hz]
  have hmart := I.mart hF
  have hzmeas : ∀ i, StronglyMeasurable[𝒢 (i + 1)] (z (i + 1)) := by
    intro i
    rw [hzs]
    refine (hmart.1 _).sub ?_
    exact (hmart.1 _).mono (I.ℱ.mono (hmono i (i + 1) (Nat.le_succ i)))
  have hinc : ∀ i, ∫⁻ ω, ENNReal.ofReal (|z (i + 1) ω| ^ (2 * 1)) ∂μ ≤
      ENNReal.ofReal (2 * Real.exp (1 / 2) * (2 * 1).factorial * v ^ 1) := by
    intro i
    rw [hzs]
    refine Moments.moment_increment I hF (s := (i : ℝ≥0) * h) (t := ((i + 1 : ℕ) : ℝ≥0) * h)
      (hmono i (i + 1) (Nat.le_succ i)) hvpos (fun ω => ?_) 1
    have := brPath_sub_le (P := P) (w := w) F hF (x := fun s => S.φ s ω) (S.continuous_φ ω) hC
      (s := (i : ℝ≥0) * h) (t := ((i + 1 : ℕ) : ℝ≥0) * h)
      (hmono i (i + 1) (Nat.le_succ i))
    simp only [Ito.Aproc]
    convert this using 2
    push_cast
    ring
  have hL2 : ∀ i, MemLp (z i) 2 μ := by
    intro i
    cases i with
    | zero => simp [hz]
    | succ i =>
      have hmeas : AEStronglyMeasurable (z (i + 1)) μ := (hzmeas i).mono (𝒢.le _) |>.aestronglyMeasurable
      refine (memLp_two_iff_integrable_sq hmeas).2 ⟨(hmeas.pow 2), ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => sq_nonneg _)]
      refine lt_of_le_of_lt (le_of_eq_of_le ?_ (hinc i)) ENNReal.ofReal_lt_top
      simp only [mul_one, sq_abs]
  have hvar : ∀ i, ∫ ω, z (i + 1) ω ^ 2 ∂μ ≤ 2 * Real.exp (1 / 2) * 2 * v := by
    intro i
    have hmeas : AEStronglyMeasurable (z (i + 1)) μ := (hzmeas i).mono (𝒢.le _) |>.aestronglyMeasurable
    have hsq : Integrable (fun ω => z (i + 1) ω ^ 2) μ := (memLp_two_iff_integrable_sq hmeas).1 (hL2 _)
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _)
      hsq.aestronglyMeasurable]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    have := hinc i
    simp only [mul_one, sq_abs] at this
    simpa using this
  have hcen : ∀ i, μ[z (i + 1) | 𝒢 i] =ᵐ[μ] 0 := by
    intro i
    rw [hzs]
    have h1 : μ[f (i + 1) | 𝒢 i] =ᵐ[μ] f i :=
      hmart.condExp_ae_eq (hmono i (i + 1) (Nat.le_succ i))
    have h2 : μ[f i | 𝒢 i] = f i :=
      condExp_of_stronglyMeasurable (𝒢.le i) (hmart.1 _) (hmart.integrable _)
    have h3 := condExp_sub (m := 𝒢 i) (hmart.integrable (((i + 1 : ℕ) : ℝ≥0) * h))
      (hmart.integrable (((i : ℕ) : ℝ≥0) * h))
    have e : (fun ω => f (i + 1) ω - f i ω) = f (i + 1) - f i := rfl
    rw [e]
    filter_upwards [h3, h1] with ω h4 h5
    rw [h4]
    show μ[f (i + 1) | 𝒢 i] ω - μ[f i | 𝒢 i] ω = (0 : Ω → ℝ) ω
    rw [h5, h2]; simp
  have hps : ∀ k ω, KuramotoLean.Doob.psum z k ω = f k ω := by
    intro k ω
    have := Finset.sum_range_sub (fun i => f i ω) k
    have h0 : f 0 ω = 0 := by simp [hf, Ito.martPath_zero, Ito.Mproc]
    unfold KuramotoLean.Doob.psum
    simp only [hzs] 
    rw [this, h0, sub_zero]
  have hb := KuramotoLean.Doob.measureReal_bad_le (𝒢 := 𝒢) (z := z) hzmeas hL2 hcen hvar ha n
  have hset : {ω | ∃ k ≤ n, a < |Ito.Mproc S F ((k : ℝ≥0) * h) ω|} =
      {ω | ∃ k ≤ n, a < |KuramotoLean.Doob.psum z k ω|} := by
    ext ω; simp only [Set.mem_setOf_eq, hps]; rfl
  rw [hset]
  exact hb

/-- Maximal inequality for `M^F` over continuous time, from dyadic grids and path continuity. -/
theorem sup_bound (I : Ito.ItoInterface S) {F : ℝ → Idx P.d → ℝ → ℝ} (hF : Ito.IsTestVec F)
    {C : ℝ} (hC : ∀ s k θ, |Ito.dθ (fun s θ => F s k θ) s θ| ≤ C) (hC0 : 0 < C)
    (hσ : 0 < sigN P w N) {T : ℝ≥0} (hT : 0 < T) {a : ℝ} (ha : 0 < a) :
    μ {ω | ∃ t ≤ T, a < |Ito.Mproc S F t ω|} ≤
      ENNReal.ofReal (4 * Real.exp (1 / 2) * T * sigN P w N * C ^ 2 / a ^ 2) := by
  set E : ℕ → Set Ω := fun L => {ω | ∃ k : ℕ, k ≤ 2 ^ L ∧ a < |Ito.Mproc S F
    ((k : ℝ≥0) * (T / ((2 ^ L : ℕ) : ℝ≥0))) ω|} with hE
  have hmono : Monotone E := by
    refine monotone_nat_of_le_succ fun L ω hω => ?_
    obtain ⟨k, hk, hka⟩ := hω
    refine ⟨2 * k, by rw [pow_succ]; omega, ?_⟩
    have : ((2 * k : ℕ) : ℝ≥0) * (T / ((2 ^ (L + 1) : ℕ) : ℝ≥0)) =
        (k : ℝ≥0) * (T / ((2 ^ L : ℕ) : ℝ≥0)) := by
      rw [pow_succ]; push_cast
      have : (2 : ℝ≥0) ^ L ≠ 0 := by positivity
      field_simp
    rw [this]; exact hka
  have hEb : ∀ L, μ (E L) ≤ ENNReal.ofReal (4 * Real.exp (1 / 2) * T * sigN P w N * C ^ 2 / a ^ 2) := by
    intro L
    have hn : 0 < 2 ^ L := by positivity
    have := grid_bound I hF hC hC0 hσ hT hn ha
    have hnr : (((2 ^ L : ℕ) : ℝ≥0) : ℝ) ≠ 0 := by positivity
    have e : (((2 ^ L : ℕ) : ℝ) * (2 * Real.exp (1 / 2) * 2 *
        ((((T / ((2 ^ L : ℕ) : ℝ≥0) : ℝ≥0)) : ℝ) * sigN P w N * C ^ 2)) / a ^ 2) =
        4 * Real.exp (1 / 2) * T * sigN P w N * C ^ 2 / a ^ 2 := by
      push_cast
      field_simp
      norm_num
    rw [e] at this
    calc μ (E L) = ENNReal.ofReal (μ.real (E L)) := (ofReal_measureReal (measure_ne_top _ _)).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal this
  have hsub : {ω | ∃ t ≤ T, a < |Ito.Mproc S F t ω|} ≤ᵐ[μ] ⋃ L, E L := by
    filter_upwards [Ito.ItoInterface.ae_continuous (S := S) hF] with ω hω ⟨t, htT, hta⟩
    have hg : ContinuousAt (fun s : ℝ≥0 => |Ito.Mproc S F s ω|) t := (continuous_abs.comp hω).continuousAt
    have hev := hg.eventually (lt_mem_nhds hta)
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
    obtain ⟨L, hL⟩ := pow_unbounded_of_one_lt ((T : ℝ) / ε) (by norm_num : (1 : ℝ) < 2)
    have hTp : (0 : ℝ) < T := by exact_mod_cast hT
    have hLp : (0 : ℝ) < 2 ^ L := by positivity
    set r : ℝ := (T : ℝ) / 2 ^ L with hr
    have hrp : 0 < r := by positivity
    have hrε : r < ε := by
      rw [hr, div_lt_iff₀ hLp]
      rw [div_lt_iff₀ hε] at hL
      linarith
    have ht0 : (0 : ℝ) ≤ (t : ℝ) / r := by positivity
    refine Set.mem_iUnion.2 ⟨L, ⌊(t : ℝ) / r⌋₊, ?_, ?_⟩
    · refine Nat.floor_le_of_le ?_
      rw [div_le_iff₀ hrp, hr]
      have : (t : ℝ) ≤ T := by exact_mod_cast htT
      rw [mul_div_assoc', le_div_iff₀ hLp] at *
      push_cast
      nlinarith
    · apply hball
      rw [NNReal.dist_eq]
      have e : (((⌊(t : ℝ) / r⌋₊ : ℕ) : ℝ≥0) * (T / ((2 ^ L : ℕ) : ℝ≥0)) : ℝ≥0) =
          ((⌊(t : ℝ) / r⌋₊ : ℕ) : ℝ) * r := by
        rw [hr]; push_cast; ring
      rw [e]
      have h1 := Nat.floor_le ht0
      have h2 := Nat.lt_floor_add_one ((t : ℝ) / r)
      rw [le_div_iff₀ hrp] at h1
      rw [div_lt_iff₀ hrp] at h2
      rw [abs_lt]
      constructor <;> nlinarith
  calc μ {ω | ∃ t ≤ T, a < |Ito.Mproc S F t ω|} ≤ μ (⋃ L, E L) := measure_mono_ae hsub
    _ = ⨆ L, μ (E L) := hmono.measure_iUnion
    _ ≤ _ := iSup_le hEb

end Grid

section Mart

variable {P : Params} {δ : ℝ} {w : ℕ → Idx P.d} {N : ℕ}

open Classical in
/-- Test vector `[i = k] cos(mθ)`. -/
def cosV (P : Params) (k : Idx P.d) (m : ℕ) : ℝ → Idx P.d → ℝ → ℝ :=
  fun _ i θ => if i = k then Real.cos (m * θ) else 0

open Classical in
/-- Test vector `[i = k] sin(mθ)`. -/
def sinV (P : Params) (k : Idx P.d) (m : ℕ) : ℝ → Idx P.d → ℝ → ℝ :=
  fun _ i θ => if i = k then Real.sin (m * θ) else 0

lemma isTest_zero : Ito.IsTest (fun _ _ : ℝ => (0 : ℝ)) :=
  ⟨contDiff_const, fun _ _ => rfl, ⟨0, fun t θ => by simp [Ito.dθ]⟩⟩

lemma isTestVec_cosV (k : Idx P.d) (m : ℕ) : Ito.IsTestVec (cosV P k m) := by
  intro i
  by_cases h : i = k
  · simp only [cosV, if_pos h]; exact Ito.isTestVec_fourierCos (P := P) m i
  · simp only [cosV, if_neg h]; exact isTest_zero

lemma isTestVec_sinV (k : Idx P.d) (m : ℕ) : Ito.IsTestVec (sinV P k m) := by
  intro i
  by_cases h : i = k
  · simp only [sinV, if_pos h]; exact Ito.isTestVec_fourierSin (P := P) m i
  · simp only [sinV, if_neg h]; exact isTest_zero

lemma dθ_cosV_le (k : Idx P.d) (m : ℕ) (s : ℝ) (i : Idx P.d) (θ : ℝ) :
    |Ito.dθ (fun s θ => cosV P k m s i θ) s θ| ≤ m := by
  by_cases h : i = k
  · simp only [cosV, if_pos h]; exact Ito.abs_dθ_fourierCos_le (P := P) m s i θ
  · simp [cosV, h, Ito.dθ]

lemma dθ_sinV_le (k : Idx P.d) (m : ℕ) (s : ℝ) (i : Idx P.d) (θ : ℝ) :
    |Ito.dθ (fun s θ => sinV P k m s i θ) s θ| ≤ m := by
  by_cases h : i = k
  · simp only [sinV, if_pos h]; exact Ito.abs_dθ_fourierSin_le (P := P) m s i θ
  · simp [sinV, h, Ito.dθ]

lemma partMart_zero_fn (x : ℝ≥0 → Fin N → ℝ) (j : Fin N) (t : ℝ≥0) :
    Ito.partMart P δ w N (fun _ _ => (0 : ℝ)) x j t = 0 := by
  simp [Ito.partMart, Ito.genInt, Ito.dt, Ito.dθθ, Ito.dθ]

lemma martPath_cosV (k : Idx P.d) (m : ℕ) (x : ℝ≥0 → Fin N → ℝ) (t : ℝ≥0) :
    Ito.martPath P δ w N (cosV P k m) x t = P.lam k / classCount P w N k *
      ∑ j ∈ Finset.univ.filter (fun j : Fin N => w j = k),
        Ito.partMart P δ w N (fun _ θ => Real.cos (m * θ)) x j t := by
  unfold Ito.martPath
  rw [Finset.sum_eq_single k]
  · simp [cosV]
  · intro i _ hi
    have : (fun s θ => cosV P k m s i θ) = fun _ _ => (0 : ℝ) := by
      funext s θ; simp [cosV, hi]
    simp [this, partMart_zero_fn]
  · simp

lemma martPath_sinV (k : Idx P.d) (m : ℕ) (x : ℝ≥0 → Fin N → ℝ) (t : ℝ≥0) :
    Ito.martPath P δ w N (sinV P k m) x t = P.lam k / classCount P w N k *
      ∑ j ∈ Finset.univ.filter (fun j : Fin N => w j = k),
        Ito.partMart P δ w N (fun _ θ => Real.sin (m * θ)) x j t := by
  unfold Ito.martPath
  rw [Finset.sum_eq_single k]
  · simp [sinV]
  · intro i _ hi
    have : (fun s θ => sinV P k m s i θ) = fun _ _ => (0 : ℝ) := by
      funext s θ; simp [sinV, hi]
    simp [this, partMart_zero_fn]
  · simp

lemma McP_eq (hpos : ∀ k, 0 < classCount P w N k) (k : Idx P.d) (m : ℕ)
    (x : ℝ≥0 → Fin N → ℝ) (t : ℝ≥0) :
    McP (P := P) δ w N m x t k = ((P.lam k)⁻¹ : ℝ) *
      (((Ito.martPath P δ w N (cosV P k m) x t : ℝ) : ℂ) -
        Complex.I * ((Ito.martPath P δ w N (sinV P k m) x t : ℝ) : ℂ)) := by
  have hc : (classCount P w N k : ℝ) ≠ 0 := by exact_mod_cast (hpos k).ne'
  have hl : P.lam k ≠ 0 := (P.lam_pos k).ne'
  rw [martPath_cosV, martPath_sinV, McP]
  simp only [partC, Finset.sum_sub_distrib, ← Finset.mul_sum, Complex.ofReal_mul, Complex.ofReal_sum,
    Complex.ofReal_div, Complex.ofReal_inv]
  push_cast
  have hc' : ((classCount P w N k : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (hpos k).ne'
  have hl' : ((P.lam k : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hl
  field_simp

lemma continuous_McP (hpos : ∀ k, 0 < classCount P w N k) (k : Idx P.d) (m : ℕ)
    {x : ℝ≥0 → Fin N → ℝ} (hx : Continuous x) :
    Continuous fun t => McP (P := P) δ w N m x t k := by
  have : (fun t => McP (P := P) δ w N m x t k) = fun t => ((P.lam k)⁻¹ : ℝ) *
      (((Ito.martPath P δ w N (cosV P k m) x t : ℝ) : ℂ) -
        Complex.I * ((Ito.martPath P δ w N (sinV P k m) x t : ℝ) : ℂ)) :=
    funext fun t => McP_eq hpos k m x t
  rw [this]
  have h1 := Ito.continuous_martPath (P := P) (δ := δ) (w := w) (N := N)
    (fun i => (isTestVec_cosV k m i).1) hx
  have h2 := Ito.continuous_martPath (P := P) (δ := δ) (w := w) (N := N)
    (fun i => (isTestVec_sinV k m i).1) hx
  fun_prop

lemma McP_zero (hpos : ∀ k, 0 < classCount P w N k) (k : Idx P.d) (m : ℕ)
    (x : ℝ≥0 → Fin N → ℝ) : McP (P := P) δ w N m x 0 k = 0 := by
  rw [McP_eq hpos, Ito.martPath_zero, Ito.martPath_zero]; simp

end Mart

section McSup

variable {P : Params} {δ : ℝ} {w : ℕ → Idx P.d} {N : ℕ} {Ω : Type*} [m : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {S : ParticleSystem P δ w N μ}

lemma sigN_pos (hpos : ∀ k, 0 < classCount P w N k) : 0 < sigN P w N := by
  have hne : (Finset.univ : Finset (Idx P.d)).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have := P.sum_lam
    rw [h] at this
    simp at this
  unfold sigN
  exact Finset.sum_pos (fun k _ => div_pos (pow_pos (P.lam_pos k) 2) (by exact_mod_cast hpos k)) hne

lemma norm_cx_le (c d : ℝ) : ‖((c : ℝ) : ℂ) - Complex.I * ((d : ℝ) : ℂ)‖ ≤ |c| + |d| := by
  refine (norm_sub_le _ _).trans ?_
  simp

theorem McP_sup (I : Ito.ItoInterface S) (hpos : ∀ k, 0 < classCount P w N k) (k : Idx P.d)
    {m : ℕ} (hm : 1 ≤ m) {T : ℝ≥0} (hT : 0 < T) {a : ℝ} (ha : 0 < a) :
    μ {ω | ∃ t ≤ T, a < ‖McP (P := P) δ w N m (fun s => S.φ s ω) t k‖} ≤
      ENNReal.ofReal (2 * (4 * Real.exp (1 / 2) * T * sigN P w N * (m : ℝ) ^ 2 /
        (a * P.lam k / 2) ^ 2)) := by
  have hσ := sigN_pos hpos
  have hlam := P.lam_pos k
  have hb : 0 < a * P.lam k / 2 := by positivity
  have hC0 : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 := sup_bound I (isTestVec_cosV k m) (dθ_cosV_le k m) hC0 hσ hT hb
  have h2 := sup_bound I (isTestVec_sinV k m) (dθ_sinV_le k m) hC0 hσ hT hb
  have hsub : {ω | ∃ t ≤ T, a < ‖McP (P := P) δ w N m (fun s => S.φ s ω) t k‖} ⊆
      {ω | ∃ t ≤ T, a * P.lam k / 2 < |Ito.Mproc S (cosV P k m) t ω|} ∪
      {ω | ∃ t ≤ T, a * P.lam k / 2 < |Ito.Mproc S (sinV P k m) t ω|} := by
    rintro ω ⟨t, htT, hta⟩
    by_contra hcon
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_exists, not_and, not_lt] at hcon
    have hA := hcon.1 t htT
    have hB := hcon.2 t htT
    rw [McP_eq hpos, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_inv,
      abs_of_pos hlam] at hta
    have := norm_cx_le (Ito.martPath P δ w N (cosV P k m) (fun s => S.φ s ω) t)
      (Ito.martPath P δ w N (sinV P k m) (fun s => S.φ s ω) t)
    have hle : ‖((Ito.martPath P δ w N (cosV P k m) (fun s => S.φ s ω) t : ℝ) : ℂ) -
        Complex.I * ((Ito.martPath P δ w N (sinV P k m) (fun s => S.φ s ω) t : ℝ) : ℂ)‖ ≤
        a * P.lam k := by
      refine this.trans ?_
      have hA' : |Ito.martPath P δ w N (cosV P k m) (fun s => S.φ s ω) t| ≤ a * P.lam k / 2 := hA
      have hB' : |Ito.martPath P δ w N (sinV P k m) (fun s => S.φ s ω) t| ≤ a * P.lam k / 2 := hB
      linarith
    have h3 : (P.lam k)⁻¹ * ‖((Ito.martPath P δ w N (cosV P k m) (fun s => S.φ s ω) t : ℝ) : ℂ) -
        Complex.I * ((Ito.martPath P δ w N (sinV P k m) (fun s => S.φ s ω) t : ℝ) : ℂ)‖ ≤ a := by
      calc _ ≤ (P.lam k)⁻¹ * (a * P.lam k) := by gcongr
        _ = a := by field_simp
    linarith
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  have e : (4 * Real.exp (1 / 2) * T * sigN P w N * (m : ℝ) ^ 2 / (a * P.lam k / 2) ^ 2) ≥ 0 := by
    positivity
  calc _ ≤ ENNReal.ofReal (4 * Real.exp (1 / 2) * T * sigN P w N * (m : ℝ) ^ 2 / (a * P.lam k / 2) ^ 2) +
      ENNReal.ofReal (4 * Real.exp (1 / 2) * T * sigN P w N * (m : ℝ) ^ 2 / (a * P.lam k / 2) ^ 2) :=
        add_le_add h1 h2
    _ = _ := by rw [← ENNReal.ofReal_add e e]; ring_nf

end McSup

section Final

variable {P : Params} {δ : ℝ} {w : ℕ → Idx P.d}

/-- Unnormalised Fourier coefficients of an element of `Hd`: mode `0` is the mass `1`, mode
`j ≥ 1` is `2π (u^k)^_j`. -/
def pA (P : Params) (u : Hd P) : Coef P := fun k j =>
  if j = 0 then 1 else ((2 * Real.pi : ℝ) : ℂ) * Hd.coeff P (-1) u k (j - 1)

lemma pA_zero (u : Hd P) (k : Idx P.d) : pA P u k 0 = 1 := by simp [pA]

lemma pA_succ (u : Hd P) (k : Idx P.d) (n : ℕ) :
    pA P u k (n + 1) = ((2 * Real.pi : ℝ) : ℂ) * Hd.coeff P (-1) u k n := by simp [pA]

lemma norm_pA_toHd (q : ProbVec P) (k : Idx P.d) (m : ℕ) :
    ‖pA P (q.toHd P neg_one_lt) k m‖ ≤ 1 := by
  cases m with
  | zero => simp [pA_zero]
  | succ n =>
    rw [pA_succ, ProbVec.coeff_toHd, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    calc 2 * Real.pi * ‖measCoeff (q.μ k) n‖ ≤ 2 * Real.pi * (2 * Real.pi)⁻¹ :=
          mul_le_mul_of_nonneg_left (norm_measCoeff_le _ _) (by positivity)
      _ = 1 := by field_simp

/-- A (weak) solution of the McKean–Vlasov equation on `[0, s]`, in Fourier-coefficient form:
`p` is continuous in `Hd`, its unnormalised Fourier coefficients are bounded by a constant `M ≥ 1`
(positivity of the solution is not needed), and every
unnormalised Fourier coefficient `c_{k,m}` satisfies
`c(t) = c(0) + ∫₀ᵗ (-(m²/2) c + (−i m)(flux)) du`. -/
structure IsMildFP (P : Params) (δ s : ℝ) (p : ℝ → Hd P) : Prop where
  cont : ContinuousOn p (Icc 0 s)
  bd : ∃ M : ℝ, 1 ≤ M ∧ ∀ t ∈ Icc 0 s, ∀ k m, ‖pA P (p t) k m‖ ≤ M
  weak : ∀ (k : Idx P.d) (m : ℕ), 1 ≤ m → ∀ t ∈ Icc 0 s,
    pA P (p t) k m = pA P (p 0) k m + ∫ u in (0 : ℝ)..t,
      (-(((m : ℝ) ^ 2 / 2 : ℝ) : ℂ) * pA P (p u) k m + nl P δ P.lam (pA P (p u)) k m)


lemma continuous_coeff (s : ℝ) (k : Idx P.d) (n : ℕ) :
    Continuous fun u : Hd P => Hd.coeff P s u k n := by
  unfold Hd.coeff Kuramoto.coeff
  refine continuous_const.mul (continuous_const.mul ?_)
  have h1 : Continuous fun u : Hd P => (WithLp.ofLp u k : L2) := (continuous_apply k).comp
    (PiLp.continuous_ofLp 2 _)
  exact (lp.evalCLM ℂ (fun _ : ℕ => ℂ) 2 n).continuous.comp h1

lemma IsMildFP.continuousOn_pA {p : ℝ → Hd P} {s : ℝ} (hp : IsMildFP P δ s p) (k : Idx P.d)
    (m : ℕ) : ContinuousOn (fun t => pA P (p t) k m) (Icc 0 s) := by
  cases m with
  | zero => simp [pA_zero]; exact continuousOn_const
  | succ n =>
    simp only [pA_succ]
    exact continuousOn_const.mul ((continuous_coeff (-1) k n).comp_continuousOn hp.cont)

end Final

section FinalB

variable {P : Params}

lemma tail_sum (F : ℕ) (hF : 1 ≤ F) :
    ∀ M, F ≤ M → ∑ n ∈ Finset.Ico F M, 1 / ((n : ℝ) + 1) ^ 2 ≤ 1 / (F : ℝ) - 1 / (M : ℝ) := by
  intro M hM
  induction M, hM using Nat.le_induction with
  | base => simp
  | succ M hM ih =>
    rw [Finset.sum_Ico_succ_top hM]
    have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hF.trans hM
    have : 1 / ((M : ℝ) + 1) ^ 2 ≤ 1 / (M : ℝ) - 1 / ((M + 1 : ℕ) : ℝ) := by
      push_cast
      rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
        (by positivity)]
      nlinarith
    linarith

lemma summable_g (e : ℕ → ℝ) {b : ℝ} (he : ∀ m, 0 ≤ e m ∧ e m ≤ b) :
    Summable fun n : ℕ => e (n + 1) ^ 2 / ((n : ℝ) + 1) ^ 2 := by
  have hs : Summable fun n : ℕ => b ^ 2 * (1 / ((n : ℝ) + 1) ^ 2) := by
    have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
    push_cast at this
    exact this.mul_left (b ^ 2)
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hs
  have h1 := he (n + 1)
  rw [mul_one_div]
  gcongr
  exacts [h1.1, h1.2]

lemma psi_le_tsum (e : ℕ → ℝ) {b : ℝ} (he : ∀ m, 0 ≤ e m ∧ e m ≤ b) (F : ℕ) :
    psi e F ≤ ∑' n : ℕ, e (n + 1) ^ 2 / ((n : ℝ) + 1) ^ 2 :=
  (summable_g e he).sum_le_tsum _ (fun n _ => by positivity)

lemma tsum_le_psi (e : ℕ → ℝ) {b : ℝ} (he : ∀ m, 0 ≤ e m ∧ e m ≤ b) {F : ℕ} (hF : 1 ≤ F) :
    ∑' n : ℕ, e (n + 1) ^ 2 / ((n : ℝ) + 1) ^ 2 ≤ psi e F + b ^ 2 / (F : ℝ) := by
  refine (summable_g e he).tsum_le_of_sum_range_le fun M => ?_
  have hpsi : psi e F = ∑ i ∈ Finset.range F, e (i + 1) ^ 2 / ((i : ℝ) + 1) ^ 2 := rfl
  have h4 : 0 ≤ b ^ 2 / (F : ℝ) := by positivity
  rcases le_total M F with hMF | hFM
  · have : ∑ i ∈ Finset.range M, e (i + 1) ^ 2 / ((i : ℝ) + 1) ^ 2 ≤
        ∑ i ∈ Finset.range F, e (i + 1) ^ 2 / ((i : ℝ) + 1) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hMF) (fun _ _ _ => by positivity)
    linarith
  · rw [← Finset.sum_range_add_sum_Ico _ hFM, ← hpsi]
    have h1 : ∑ i ∈ Finset.Ico F M, e (i + 1) ^ 2 / ((i : ℝ) + 1) ^ 2 ≤
        ∑ i ∈ Finset.Ico F M, b ^ 2 * (1 / ((i : ℝ) + 1) ^ 2) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have h1 := he (i + 1)
      rw [mul_one_div]
      gcongr
      exacts [h1.1, h1.2]
    rw [← Finset.mul_sum] at h1
    have h2 := tail_sum F hF M hFM
    have h3 : (0 : ℝ) ≤ 1 / (M : ℝ) := by positivity
    have : b ^ 2 / (F : ℝ) = b ^ 2 * (1 / (F : ℝ)) := by ring
    nlinarith

lemma ofLp_eq (u : Hd P) (k : Idx P.d) (n : ℕ) :
    (WithLp.ofLp u k : L2) n =
      ((Real.sqrt (P.lam k) * (freq n)⁻¹ : ℝ) : ℂ) * Hd.coeff P (-1) u k n := by
  have hl : Real.sqrt (P.lam k) ≠ 0 := (Real.sqrt_pos.mpr (P.lam_pos k)).ne'
  have hf : freq n ≠ 0 := (freq_pos n).ne'
  unfold Hd.coeff Kuramoto.coeff
  rw [neg_neg, Real.rpow_one]
  push_cast
  have hl' : ((Real.sqrt (P.lam k) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hl
  have hf' : ((freq n : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hf
  field_simp

lemma coeff_sub' (u v : Hd P) (k : Idx P.d) (n : ℕ) :
    Hd.coeff P (-1) (u - v) k n = Hd.coeff P (-1) u k n - Hd.coeff P (-1) v k n := by
  unfold Hd.coeff Kuramoto.coeff
  simp only [WithLp.ofLp_sub, Pi.sub_apply, lp.coeFn_sub]
  ring

lemma normsq_eq (q1 q2 : Hd P) :
    ‖q1 - q2‖ ^ 2 = ∑ k : Idx P.d, P.lam k * (2 * Real.pi)⁻¹ ^ 2 *
      ∑' n : ℕ, ‖pA P (q1) k (n + 1) - pA P (q2) k (n + 1)‖ ^ 2 /
        ((n : ℝ) + 1) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [norm_sq_eq_tsum, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have hE : pA P (q1) k (n + 1) - pA P (q2) k (n + 1) =
      ((2 * Real.pi : ℝ) : ℂ) * Hd.coeff P (-1) (q1 - q2) k n := by
    rw [pA_succ, pA_succ, coeff_sub']; ring
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [hE, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpi]
  have hu := ofLp_eq (q1 - q2) k n
  rw [show (WithLp.ofLp (q1 - q2) k : L2) n = _ from hu,
    norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by have := freq_pos n; positivity)]
  have hf : freq n = (n : ℝ) + 1 := rfl
  rw [hf, mul_pow, mul_pow, Real.sq_sqrt (P.lam_pos k).le, inv_pow]
  field_simp

lemma norm_sq_toHd_le (q1 q2 : Hd P) {M : ℝ} (h1 : ∀ k m, ‖pA P q1 k m‖ ≤ M)
    (h2 : ∀ k m, ‖pA P q2 k m‖ ≤ M) {F : ℕ} (hF : 1 ≤ F) :
    ‖q1 - q2‖ ^ 2 ≤ (2 * Real.pi)⁻¹ ^ 2 *
      (Psi P F (fun k m => pA P (q1) k m - pA P (q2) k m) +
        (2 * M) ^ 2 / (F : ℝ)) := by
  rw [normsq_eq]
  set E : Coef P := fun k m => pA P (q1) k m - pA P (q2) k m
    with hE
  have he : ∀ k m, 0 ≤ ‖E k m‖ ∧ ‖E k m‖ ≤ 2 * M := by
    intro k m
    refine ⟨norm_nonneg _, (norm_sub_le _ _).trans ?_⟩
    have := h1 k m
    have := h2 k m
    linarith
  have hsum : ∑ k : Idx P.d, P.lam k * (2 * Real.pi)⁻¹ ^ 2 *
      (psi (fun m => ‖E k m‖) F + (2 * M) ^ 2 / (F : ℝ)) = (2 * Real.pi)⁻¹ ^ 2 *
      (Psi P F E + (2 * M) ^ 2 / (F : ℝ)) := by
    have hk : ∀ k : Idx P.d, P.lam k * (2 * Real.pi)⁻¹ ^ 2 *
        (psi (fun m => ‖E k m‖) F + (2 * M) ^ 2 / (F : ℝ)) =
        (2 * Real.pi)⁻¹ ^ 2 * (P.lam k * psi (fun m => ‖E k m‖) F) +
          (2 * Real.pi)⁻¹ ^ 2 * ((2 * M) ^ 2 / (F : ℝ)) * P.lam k := fun k => by ring
    rw [Finset.sum_congr rfl fun k _ => hk k, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, P.sum_lam]
    unfold Psi
    ring
  rw [← hsum]
  refine Finset.sum_le_sum fun k _ => ?_
  have := tsum_le_psi (fun m => ‖E k m‖) (he k) hF
  exact mul_le_mul_of_nonneg_left this (by have := P.lam_pos k; positivity)

lemma Psi_le_norm_sq (q1 q2 : Hd P) {M : ℝ} (h1 : ∀ k m, ‖pA P q1 k m‖ ≤ M)
    (h2 : ∀ k m, ‖pA P q2 k m‖ ≤ M) (F : ℕ) :
    Psi P F (fun k m => pA P (q1) k m - pA P (q2) k m) ≤
      (2 * Real.pi) ^ 2 * ‖q1 - q2‖ ^ 2 := by
  rw [normsq_eq]
  set E : Coef P := fun k m => pA P (q1) k m - pA P (q2) k m
    with hE
  have he : ∀ k m, 0 ≤ ‖E k m‖ ∧ ‖E k m‖ ≤ 2 * M := by
    intro k m
    refine ⟨norm_nonneg _, (norm_sub_le _ _).trans ?_⟩
    have := h1 k m
    have := h2 k m
    linarith
  unfold Psi
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  have h := psi_le_tsum (fun m => ‖E k m‖) (he k) F
  have hpi : (2 * Real.pi) ^ 2 * (2 * Real.pi)⁻¹ ^ 2 = 1 := by field_simp
  calc P.lam k * psi (fun m => ‖E k m‖) F ≤ P.lam k * ∑' n : ℕ, ‖E k (n + 1)‖ ^ 2 / ((n : ℝ) + 1) ^ 2 :=
        mul_le_mul_of_nonneg_left h (P.lam_pos k).le
    _ = (2 * Real.pi) ^ 2 * (P.lam k * (2 * Real.pi)⁻¹ ^ 2 *
          ∑' n : ℕ, ‖E k (n + 1)‖ ^ 2 / ((n : ℝ) + 1) ^ 2) := by
        rw [← mul_assoc, ← mul_assoc, mul_comm ((2 * Real.pi) ^ 2), mul_assoc (P.lam k),
          hpi, mul_one]

end FinalB

section Arith

lemma arith_final (C ε Bq : ℝ) (hC : 0 ≤ C) (hBq : 0 ≤ Bq) (hε : 0 < ε) :
    ∃ F : ℕ, 1 ≤ F ∧ ∀ P0 m0 eN Pt : ℝ, 0 ≤ m0 → 0 ≤ eN → P0 ≤ (2 * Real.pi) ^ 2 * (ε / (4 * (C + 1))) ^ 2 →
      m0 ≤ ε / (4 * (C + 1)) → eN ≤ ε / (4 * (C + 1)) →
      Pt ≤ C * (P0 + m0 ^ 2 + 1 / (F : ℝ) ^ 2 + eN ^ 2) →
      (2 * Real.pi)⁻¹ ^ 2 * (Pt + Bq / (F : ℝ)) ≤ ε ^ 2 := by
  set K : ℝ := C + 1 with hK
  have hK1 : 1 ≤ K := by rw [hK]; linarith
  have hKp : 0 < K := by linarith
  set θ : ℝ := (2 * Real.pi) ^ 2 * ε ^ 2 / 2 with hθ
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have h4pi : (36 : ℝ) ≤ (2 * Real.pi) ^ 2 := by nlinarith
  have hθp : 0 < θ := by rw [hθ]; positivity
  have hεθ : ε ^ 2 ≤ θ := by rw [hθ]; nlinarith [sq_nonneg ε]
  refine ⟨⌈(4 * K + Bq) / θ⌉₊ + 1, by omega, ?_⟩
  intro P0 m0 eN Pt hm0 heN hP0 hm hen hPt
  set F : ℕ := ⌈(4 * K + Bq) / θ⌉₊ + 1 with hF
  have hFge : (4 * K + Bq) / θ ≤ (F : ℝ) := by
    have := Nat.le_ceil ((4 * K + Bq) / θ)
    rw [hF]; push_cast; linarith
  have hFge' : 4 * K / θ ≤ (F : ℝ) :=
    le_trans (div_le_div_of_nonneg_right (by linarith) hθp.le) hFge
  have hF1 : (1 : ℝ) ≤ F := by exact_mod_cast (by omega : 1 ≤ F)
  have hFp : (0 : ℝ) < F := by linarith
  set ρ : ℝ := ε / (4 * K) with hρ
  have hρp : 0 < ρ := by positivity
  have hCK : C ≤ K := by rw [hK]; linarith
  have hCρ : C * ρ ≤ ε / 4 := by
    rw [hρ]
    calc C * (ε / (4 * K)) = (C / K) * (ε / 4) := by field_simp
      _ ≤ 1 * (ε / 4) := by
        gcongr
        rw [div_le_one hKp]; exact hCK
      _ = ε / 4 := one_mul _
  have hρε : ρ ≤ ε / 4 := by
    rw [hρ]
    calc ε / (4 * K) ≤ ε / (4 * 1) := by gcongr
      _ = ε / 4 := by norm_num
  have hCρ2 : C * ρ ^ 2 ≤ ε ^ 2 / 16 := by
    calc C * ρ ^ 2 = (C * ρ) * ρ := by ring
      _ ≤ (ε / 4) * (ε / 4) := mul_le_mul hCρ hρε hρp.le (by positivity)
      _ = ε ^ 2 / 16 := by ring
  have t1 : C * P0 ≤ θ / 8 := by
    calc C * P0 ≤ C * ((2 * Real.pi) ^ 2 * ρ ^ 2) := by gcongr
      _ = (2 * Real.pi) ^ 2 * (C * ρ ^ 2) := by ring
      _ ≤ (2 * Real.pi) ^ 2 * (ε ^ 2 / 16) := by gcongr
      _ = θ / 8 := by rw [hθ]; ring
  have t2 : C * m0 ^ 2 ≤ ε ^ 2 / 16 := by
    calc C * m0 ^ 2 ≤ C * ρ ^ 2 := by gcongr
      _ ≤ _ := hCρ2
  have t3 : C * eN ^ 2 ≤ ε ^ 2 / 16 := by
    calc C * eN ^ 2 ≤ C * ρ ^ 2 := by gcongr
      _ ≤ _ := hCρ2
  have hinvF : 1 / (F : ℝ) ≤ θ / (4 * K) := by
    rw [div_le_div_iff₀ hFp (by positivity)]
    rw [div_le_iff₀ hθp] at hFge'
    nlinarith
  have t4 : C * (1 / (F : ℝ) ^ 2) ≤ θ / 4 := by
    have h1 : 1 / (F : ℝ) ^ 2 ≤ 1 / (F : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hFp]; nlinarith
    calc C * (1 / (F : ℝ) ^ 2) ≤ C * (θ / (4 * K)) := mul_le_mul_of_nonneg_left (h1.trans hinvF) hC
      _ = (C / K) * (θ / 4) := by field_simp
      _ ≤ 1 * (θ / 4) := by
        gcongr
        rw [div_le_one hKp]; exact hCK
      _ = θ / 4 := one_mul _
  have hPt2 : Pt ≤ θ := by
    have : Pt ≤ C * P0 + C * m0 ^ 2 + C * (1 / (F : ℝ) ^ 2) + C * eN ^ 2 := by
      calc Pt ≤ _ := hPt
        _ = _ := by ring
    nlinarith
  have h4F : Bq / (F : ℝ) ≤ θ := by
    rw [div_le_iff₀ hFp]
    rw [div_le_iff₀ hθp] at hFge
    nlinarith
  have hpp : (0 : ℝ) < (2 * Real.pi) := by positivity
  calc (2 * Real.pi)⁻¹ ^ 2 * (Pt + Bq / (F : ℝ)) ≤ (2 * Real.pi)⁻¹ ^ 2 * (θ + θ) := by gcongr
    _ = ε ^ 2 := by rw [hθ]; field_simp; norm_num

end Arith

section Det

variable {P : Params} {δ : ℝ} {w : ℕ → Idx P.d} {N : ℕ} {Ω : Type*} [m : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

lemma continuous_Aemp (k : Idx P.d) (m : ℕ) :
    Continuous fun y : Fin N → ℝ => Aemp P w N y k m := by
  unfold Aemp eN
  fun_prop

open Classical in
/-- The empirical measure vector `μ_{N,t}` of the particle system, as an element of `H^{-1}_d`
(zero when some class is empty). -/
def muN (S : ParticleSystem P δ w N μ) (t : ℝ≥0) (ω : Ω) : Hd P :=
  if h : ∀ k, 0 < classCount P w N k then (empiricalVec (S.φ t ω) h).toHd P neg_one_lt else 0

lemma muN_eq (S : ParticleSystem P δ w N μ) (hpos : ∀ k, 0 < classCount P w N k) (t : ℝ≥0)
    (ω : Ω) : muN S t ω = (empiricalVec (S.φ t ω) hpos).toHd P neg_one_lt := by
  simp [muN, hpos]

lemma pA_emp (hpos : ∀ k, 0 < classCount P w N k) (y : Fin N → ℝ) (k : Idx P.d) {m : ℕ}
    (hm : 1 ≤ m) : pA P ((empiricalVec (P := P) (w := w) y hpos).toHd P neg_one_lt) k m =
      Aemp P w N y k m := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  rw [pA_succ, ProbVec.coeff_toHd]
  change _ * measCoeff (empirical P w N y k) n = _
  rw [measCoeff_empirical, Aemp]
  have hpi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * Real.pi) ≠ 0)
  have hf : ∀ j : Fin N, Complex.exp (((-(freq n * y j) : ℝ) : ℂ) * Complex.I) = eN (n + 1) (y j) := by
    intro j; unfold eN freq; push_cast; ring_nf
  simp only [hf]
  push_cast
  field_simp

lemma Psi_congr (E1 E2 : Coef P) (F : ℕ) (h : ∀ k m, 1 ≤ m → E1 k m = E2 k m) :
    Psi P F E1 = Psi P F E2 := by
  unfold Psi psi
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [h k (i + 1) (by omega)]

/-- `ε_N = ∑ₖ |λ_Nᵏ - λᵏ|`. -/
def epsN (P : Params) (w : ℕ → Idx P.d) (N : ℕ) : ℝ := ∑ k, |propN P w N k - P.lam k|

lemma sum_propN' (hN : 0 < N) : ∑ k, propN P w N k = 1 := by
  unfold propN
  rw [← Finset.sum_div]
  have : (∑ k, (classCount P w N k : ℝ)) = N := by exact_mod_cast sum_classCount P w N
  rw [this]
  exact div_self (by exact_mod_cast hN.ne')

lemma abs_propN_sub_le (k : Idx P.d) : |propN P w N k - P.lam k| ≤ epsN P w N :=
  Finset.single_le_sum (f := fun k => |propN P w N k - P.lam k|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ k)

lemma epsN_nonneg : 0 ≤ epsN P w N := Finset.sum_nonneg fun _ _ => abs_nonneg _

end Det

section DetBound

variable {P : Params} {δ : ℝ} {w : ℕ → Idx P.d} {Ω : Type*} [m : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **Deterministic part of the mean-field limit**: on the event where the initial datum, the
disorder proportions and the finitely many noise modes `1 ≤ m ≤ F` are controlled by `ρ`,
`‖μ_{N,t} - p_t‖ ≤ ε` for all `t ∈ [0, s]`. -/
theorem det_bound {s : ℝ} (hs : 0 ≤ s) {p : ℝ → Hd P} (hp : IsMildFP P δ s p) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (F : ℕ) (ρ : ℝ), 1 ≤ F ∧ 0 < ρ ∧ ∀ (N : ℕ) (S : ParticleSystem P δ w N μ) (ω : Ω),
      (∀ k, 0 < classCount P w N k) → 0 < N → epsN P w N ≤ ρ →
      ‖muN S 0 ω - p 0‖ ≤ ρ →
      (∀ k : Idx P.d, ∀ m : ℕ, 1 ≤ m → m ≤ F → ∀ t : ℝ≥0, (t : ℝ) ≤ s →
        ‖McP (P := P) δ w N m (fun u => S.φ u ω) t k‖ ≤ ρ) →
      ∀ t ∈ Icc 0 s, ‖muN S t.toNNReal ω - p t‖ ≤ ε := by
  obtain ⟨M, hM1, hMb⟩ := hp.bd
  obtain ⟨C, hC0, hCst⟩ := stability P δ s M hM1 hs
  obtain ⟨F, hF1, hFar⟩ := arith_final C ε ((2 * M) ^ 2) hC0 (by positivity) hε
  refine ⟨F, ε / (4 * (C + 1)), hF1, by positivity, ?_⟩
  intro N S ω hpos hN hεN hu0 hMc t ht
  have hcont : Continuous fun u : ℝ≥0 => S.φ u ω := S.continuous_φ ω
  have hxs : Continuous fun u : ℝ => S.φ u.toNNReal ω := hcont.comp continuous_real_toNNReal
  set ρ := ε / (4 * (C + 1)) with hρ
  have hρp : 0 < ρ := by positivity
  have hs0 : (0 : ℝ) ∈ Icc 0 s := ⟨le_rfl, hs⟩
  have hA1 : ∀ u ∈ Icc 0 s, ∀ k m, ‖Aemp P w N (S.φ u.toNNReal ω) k m‖ ≤ M :=
    fun u _ k m => (norm_Aemp_le hpos _ k m).trans hM1
  have hp1 : ∀ u ∈ Icc 0 s, ∀ k m, ‖pA P (p u) k m‖ ≤ M := fun u hu k m => hMb u hu k m
  have hemp : ∀ (y : Fin N → ℝ) k m, ‖pA P ((empiricalVec (P := P) (w := w) y hpos).toHd P neg_one_lt) k m‖
      ≤ M := fun y k m => (norm_pA_toHd _ k m).trans hM1
  have hA0 : ∀ u ∈ Icc 0 s, ∀ k, Aemp P w N (S.φ u.toNNReal ω) k 0 = 1 :=
    fun u _ k => Aemp_zero hpos _ k
  have hp0 : ∀ u ∈ Icc 0 s, ∀ k, pA P (p u) k 0 = 1 := fun _ _ k => pA_zero _ k
  have hAc : ∀ k m, ContinuousOn (fun u : ℝ => Aemp P w N (S.φ u.toNNReal ω) k m) (Icc 0 s) :=
    fun k m => ((continuous_Aemp k m).comp hxs).continuousOn
  have hMcc : ∀ k m, ContinuousOn (fun u : ℝ =>
      McP (P := P) δ w N m (fun v => S.φ v ω) u.toNNReal k) (Icc 0 s) :=
    fun k m => ((continuous_McP hpos k m hcont).comp continuous_real_toNNReal).continuousOn
  have hMc0 : ∀ k m, McP (P := P) δ w N m (fun v => S.φ v ω) (0 : ℝ).toNNReal k = 0 := by
    intro k m; rw [Real.toNNReal_zero]; exact McP_zero hpos k m _
  have hAeq : ∀ k m, 1 ≤ m → ∀ u ∈ Icc 0 s, Aemp P w N (S.φ u.toNNReal ω) k m =
      Aemp P w N (S.φ (0 : ℝ).toNNReal ω) k m +
      (∫ v in (0 : ℝ)..u, (-(((m : ℝ) ^ 2 / 2 : ℝ) : ℂ) * Aemp P w N (S.φ v.toNNReal ω) k m +
        nl P δ (propN P w N) (Aemp P w N (S.φ v.toNNReal ω)) k m)) +
      McP (P := P) δ w N m (fun v => S.φ v ω) u.toNNReal k := by
    intro k m hm u hu
    have := aemp_eq (δ := δ) hpos hcont hm k u.toNNReal
    rw [Real.coe_toNNReal u hu.1] at this
    rw [Real.toNNReal_zero]
    exact this
  have hMb : ∀ k m, 1 ≤ m → m ≤ F → ∀ u ∈ Icc 0 s,
      ‖McP (P := P) δ w N m (fun v => S.φ v ω) u.toNNReal k‖ ≤ ρ := fun k m hm hmF u hu =>
    hMc k m hm hmF u.toNNReal (by rw [Real.coe_toNNReal u hu.1]; exact hu.2)
  have hst := hCst F hF1 ρ (epsN P w N) (propN P w N)
    (fun u => Aemp P w N (S.φ u.toNNReal ω)) (fun u => pA P (p u))
    (fun u => fun k m => McP (P := P) δ w N m (fun v => S.φ v ω) u.toNNReal k)
    epsN_nonneg (fun i => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (sum_propN' hN)
    (fun i => abs_propN_sub_le i) hA1 hp1 hA0 hp0 hAc hp.continuousOn_pA hMcc hMc0 hAeq
    hp.weak hMb t ht
  have hpsi0 : Psi P F (fun k m => Aemp P w N (S.φ (0 : ℝ).toNNReal ω) k m - pA P (p 0) k m) ≤
      (2 * Real.pi) ^ 2 * ρ ^ 2 := by
    rw [Real.toNNReal_zero]
    have hn : ‖(empiricalVec (S.φ 0 ω) hpos).toHd P neg_one_lt - p 0‖ ≤ ρ := by
      rw [← muN_eq S hpos]; exact hu0
    have h1 := Psi_le_norm_sq ((empiricalVec (S.φ 0 ω) hpos).toHd P neg_one_lt) (p 0)
      (hemp _) (hp1 0 hs0) F
    rw [Psi_congr (fun k m => Aemp P w N (S.φ 0 ω) k m - pA P (p 0) k m)
      (fun k m => pA P ((empiricalVec (S.φ 0 ω) hpos).toHd P neg_one_lt) k m -
        pA P (p 0) k m) F (fun k m hm => by
          rw [pA_emp hpos _ k hm])]
    refine h1.trans ?_
    gcongr
  have hfin := hFar _ ρ (epsN P w N) _ hρp.le epsN_nonneg hpsi0 le_rfl hεN hst
  have hnt := norm_sq_toHd_le ((empiricalVec (S.φ t.toNNReal ω) hpos).toHd P neg_one_lt) (p t)
    (hemp _) (hp1 t ht) hF1
  rw [muN_eq S hpos]
  have hcg := Psi_congr
    (fun k m => pA P ((empiricalVec (S.φ t.toNNReal ω) hpos).toHd P neg_one_lt) k m -
        pA P (p t) k m)
    (fun k m => Aemp P w N (S.φ t.toNNReal ω) k m - pA P (p t) k m) F (fun k m hm => by
      rw [pA_emp hpos _ k hm])
  rw [hcg] at hnt
  have hsq : ‖(empiricalVec (S.φ t.toNNReal ω) hpos).toHd P neg_one_lt - p t‖ ^ 2
      ≤ ε ^ 2 := hnt.trans hfin
  by_contra hcon
  push_neg at hcon
  nlinarith [norm_nonneg ((empiricalVec (S.φ t.toNNReal ω) hpos).toHd P neg_one_lt - p t)]

end DetBound

section Main

variable {P : Params} {δ : ℝ} {w : ℕ → Idx P.d} {Ω : Type*} [m : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

lemma tendsto_epsN (hw : Admissible P w) : Tendsto (epsN P w) atTop (𝓝 0) := by
  unfold epsN
  have : (0 : ℝ) = ∑ _k : Idx P.d, (0 : ℝ) := by simp
  rw [this]
  refine tendsto_finsetSum _ fun k _ => ?_
  have := ((hw.1 k).sub_const (P.lam k)).abs
  simpa using this

lemma tendsto_sigN (hw : Admissible P w) : Tendsto (sigN P w) atTop (𝓝 0) := by
  unfold sigN
  have : (0 : ℝ) = ∑ _k : Idx P.d, (0 : ℝ) := by simp
  rw [this]
  refine tendsto_finsetSum _ fun k _ => ?_
  have hl := (P.lam_pos k).ne'
  have h1 : Tendsto (fun N : ℕ => P.lam k ^ 2 / propN P w N k) atTop (𝓝 (P.lam k ^ 2 / P.lam k)) :=
    tendsto_const_nhds.div (hw.1 k) hl
  have h2 := h1.mul tendsto_one_div_atTop_nhds_zero_nat
  rw [mul_zero] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have : (classCount P w N k : ℝ) = propN P w N k * N := by
    unfold propN; field_simp
  rw [this, div_mul_div_comm, mul_one]

open Classical in
/-- **Mean-field limit on a finite time interval** ([LP, §7, first step]): if `p` is a weak
(mild) solution of the McKean–Vlasov equation on `[0, s]` and the initial empirical measures
converge in probability to `p 0`, then `sup_{t ≤ s} ‖μ_{N,t} - p_t‖_{H^{-1}_d} → 0` in
probability. -/
theorem mean_field (hw : Admissible P w) (S : ∀ N, ParticleSystem P δ w N μ) {s : ℝ} (hs : 0 ≤ s)
    {p : ℝ → Hd P} (hp : IsMildFP P δ s p)
    (hinit : ∀ ε > 0, Tendsto (fun N => μ {ω | ε < ‖muN (S N) 0 ω - p 0‖}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N => μ {ω | ∃ t ∈ Icc 0 s, ε < ‖muN (S N) t.toNNReal ω - p t‖}) atTop (𝓝 0) := by
  obtain ⟨F, ρ, hF1, hρ, hdet⟩ := det_bound (w := w) (μ := μ) hs hp hε
  set T : ℝ≥0 := s.toNNReal + 1 with hT
  have hTp : 0 < T := by rw [hT]; positivity
  set c : Idx P.d → ℕ → ℝ := fun k m =>
    2 * (4 * Real.exp (1 / 2) * T * (m : ℝ) ^ 2 / (ρ * P.lam k / 2) ^ 2) with hc
  set u : ℕ → ENNReal := fun N => μ {ω | ρ < ‖muN (S N) 0 ω - p 0‖} +
    ∑ k : Idx P.d, ∑ m ∈ Finset.Icc 1 F, ENNReal.ofReal (sigN P w N * c k m) with hu
  have hu0 : Tendsto u atTop (𝓝 0) := by
    have h1 := hinit ρ hρ
    have h2 : Tendsto (fun N => ∑ k : Idx P.d, ∑ m ∈ Finset.Icc 1 F,
        ENNReal.ofReal (sigN P w N * c k m)) atTop (𝓝 0) := by
      have : (0 : ENNReal) = ∑ k : Idx P.d, ∑ m ∈ Finset.Icc 1 F, (0 : ENNReal) := by simp
      rw [this]
      refine tendsto_finsetSum _ fun k _ => tendsto_finsetSum _ fun m _ => ?_
      have := ENNReal.tendsto_ofReal ((tendsto_sigN hw).mul_const (c k m))
      simpa using this
    simpa [hu] using h1.add h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu0
    (Eventually.of_forall fun _ => bot_le) ?_
  have hev1 := eventually_classCount_pos P w hw
  have hev2 := (tendsto_epsN hw).eventually (gt_mem_nhds hρ)
  filter_upwards [hev1, hev2, eventually_gt_atTop 0] with N hpos hεN hN
  set E : Idx P.d → ℕ → Set Ω := fun k m =>
    {ω | ∃ t ≤ T, ρ < ‖McP (P := P) δ w N m (fun v => (S N).φ v ω) t k‖} with hE
  have hsub : {ω | ∃ t ∈ Icc 0 s, ε < ‖muN (S N) t.toNNReal ω - p t‖} ⊆
      {ω | ρ < ‖muN (S N) 0 ω - p 0‖} ∪ ⋃ k : Idx P.d, ⋃ m ∈ Finset.Icc 1 F, E k m := by
    intro ω hω
    by_contra hcon
    have h1 : ¬ ρ < ‖muN (S N) 0 ω - p 0‖ := fun h => hcon (Or.inl h)
    have h2 : ∀ k m, m ∈ Finset.Icc 1 F → ω ∉ E k m := fun k m hm hE =>
      hcon (Or.inr (Set.mem_iUnion.2 ⟨k, Set.mem_iUnion₂.2 ⟨m, hm, hE⟩⟩))
    obtain ⟨t, ht, hlt⟩ := hω
    have := hdet N (S N) ω hpos hN hεN.le (not_lt.1 h1) (fun k m hm hmF t' ht' => by
      by_contra h
      have h' := not_le.1 h
      refine h2 k m (Finset.mem_Icc.2 ⟨hm, hmF⟩) ⟨t', ?_, h'⟩
      rw [hT]
      have : (t' : ℝ) ≤ ((s.toNNReal + 1 : ℝ≥0) : ℝ) := by
        push_cast
        rw [Real.coe_toNNReal']
        linarith [le_max_left s 0]
      exact_mod_cast this) t ht
    linarith
  have hEb : ∀ k m, m ∈ Finset.Icc 1 F → μ (E k m) ≤ ENNReal.ofReal (sigN P w N * c k m) := by
    intro k m hm
    have h1 : 1 ≤ m := (Finset.mem_Icc.1 hm).1
    have := McP_sup (Ito.aug (S N)) hpos k h1 hTp hρ
    refine this.trans (le_of_eq ?_)
    rw [hc]; congr 1; ring
  calc μ {ω | ∃ t ∈ Icc 0 s, ε < ‖muN (S N) t.toNNReal ω - p t‖}
      ≤ μ ({ω | ρ < ‖muN (S N) 0 ω - p 0‖} ∪ ⋃ k : Idx P.d, ⋃ m ∈ Finset.Icc 1 F, E k m) :=
        measure_mono hsub
    _ ≤ μ {ω | ρ < ‖muN (S N) 0 ω - p 0‖} + μ (⋃ k : Idx P.d, ⋃ m ∈ Finset.Icc 1 F, E k m) :=
        measure_union_le _ _
    _ ≤ μ {ω | ρ < ‖muN (S N) 0 ω - p 0‖} + ∑ k : Idx P.d, ∑ m ∈ Finset.Icc 1 F,
          ENNReal.ofReal (sigN P w N * c k m) := by
        gcongr
        refine (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
        exact (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun m hm => hEb k m hm)

end Main

end Kuramoto.T3.MF
