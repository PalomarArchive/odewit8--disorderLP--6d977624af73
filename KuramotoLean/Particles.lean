module

public import KuramotoLean.Measures
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Independence.Basic

/-!
# The finite particle system (block D1)

Luçon–Poquet, arXiv:1505.00497, §1.4, with `σ = 1`. There are `N` rotators `j : Fin N`, and
rotator `j` has frequency class `w j`. With real lifts `φ_j : ℝ≥0 → ℝ` of the angles, the system
is
`dφ_j = δ ω(w j) dt - (K/N) ∑_l sin(φ_j - φ_l) dt + dB_j`,
stated in integral form. As in the Lean project of Y. Lei on propagation of chaos (Apache-2.0),
the noise is a family of `IsBrownianReal` processes, solutions are strong solutions in integral
form, and since the noise is additive the equation is solved pathwise: for every continuous path
`b` with `b 0 = 0` and every initial condition there is a unique continuous solution
(`exists_unique_pathSolution`).

Also defined: the empirical measure of a class.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Kuramoto

variable (P : Params) (δ : ℝ) (w : ℕ → Idx P.d) (N : ℕ)

/-- The drift of rotator `j` in the configuration `x` of lifted angles:
`δ ω(w j) - (K/N) ∑_l sin(x_j - x_l)`. -/
def drift (x : Fin N → ℝ) (j : Fin N) : ℝ :=
  δ * P.ω (w j) - P.K / N * ∑ l, Real.sin (x j - x l)

/-- The largest absolute value of a frequency. -/
def omegaMax : ℝ := ⨆ k, |P.ω k|

lemma omegaMax_nonneg : 0 ≤ omegaMax P := Real.iSup_nonneg fun _ => abs_nonneg _

lemma abs_omega_le_omegaMax (k : Idx P.d) : |P.ω k| ≤ omegaMax P :=
  le_ciSup (f := fun k => |P.ω k|) (Set.finite_range _).bddAbove k

/-- The drift is globally Lipschitz in the sup norm, with constant `2 |K|`. -/
lemma drift_lipschitz : LipschitzWith (Real.toNNReal (2 * |P.K|)) (drift P δ w N) := by
  refine LipschitzWith.of_dist_le_mul fun x x' => ?_
  rw [Real.coe_toNNReal _ (by positivity)]
  refine (dist_pi_le_iff (by positivity)).mpr fun j => ?_
  have hN : (0 : ℝ) < N := by exact_mod_cast Fin.pos j
  have hl : ∀ l, |Real.sin (x j - x l) - Real.sin (x' j - x' l)| ≤ 2 * dist x x' := by
    intro l
    have h1 : |x j - x' j| ≤ dist x x' := by
      simpa [Real.dist_eq] using dist_le_pi_dist x x' j
    have h2 : |x l - x' l| ≤ dist x x' := by
      simpa [Real.dist_eq] using dist_le_pi_dist x x' l
    calc _ ≤ |(x j - x l) - (x' j - x' l)| := Real.abs_sin_sub_sin_le _ _
      _ = |(x j - x' j) - (x l - x' l)| := by ring_nf
      _ ≤ |x j - x' j| + |x l - x' l| := abs_sub _ _
      _ ≤ 2 * dist x x' := by linarith
  have hsum : |∑ l, (Real.sin (x j - x l) - Real.sin (x' j - x' l))| ≤ N * (2 * dist x x') := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun l _ => hl l).trans ?_
    simp
  rw [Real.dist_eq]
  have : drift P δ w N x j - drift P δ w N x' j =
      -(P.K / N) * ∑ l, (Real.sin (x j - x l) - Real.sin (x' j - x' l)) := by
    simp only [drift, Finset.sum_sub_distrib]; ring
  rw [this, abs_mul, abs_neg, abs_div, Nat.abs_cast]
  calc |P.K| / N * |∑ l, (Real.sin (x j - x l) - Real.sin (x' j - x' l))|
      ≤ |P.K| / N * (N * (2 * dist x x')) := by gcongr
    _ = 2 * |P.K| * dist x x' := by field_simp

/-- The drift is bounded by `|δ| max|ω| + |K|`, uniformly in `x`. -/
lemma abs_drift_le (x : Fin N → ℝ) (j : Fin N) :
    |drift P δ w N x j| ≤ |δ| * omegaMax P + |P.K| := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Fin.pos j
  have h1 : |δ * P.ω (w j)| ≤ |δ| * omegaMax P := by
    rw [abs_mul]; gcongr; exact abs_omega_le_omegaMax P _
  have hs : |∑ l, Real.sin (x j - x l)| ≤ N := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun l _ => Real.abs_sin_le_one _).trans ?_
    simp
  have h2 : |P.K / N * ∑ l, Real.sin (x j - x l)| ≤ |P.K| := by
    rw [abs_mul, abs_div, Nat.abs_cast]
    calc |P.K| / N * |∑ l, Real.sin (x j - x l)| ≤ |P.K| / N * N := by gcongr
      _ = |P.K| := by field_simp
  calc |drift P δ w N x j| ≤ |δ * P.ω (w j)| + |P.K / N * ∑ l, Real.sin (x j - x l)| :=
        abs_sub _ _
    _ ≤ _ := add_le_add h1 h2

/-- Sup-norm version of `abs_drift_le`. -/
lemma norm_drift_le (x : Fin N → ℝ) : ‖drift P δ w N x‖ ≤ |δ| * omegaMax P + |P.K| := by
  refine (pi_norm_le_iff_of_nonneg ?_).mpr fun j => ?_
  · have := abs_drift_le P δ w N x
    rcases isEmpty_or_nonempty (Fin N) with h | ⟨⟨j⟩⟩
    · positivity [omegaMax_nonneg P]
    · exact (abs_nonneg _).trans (this j)
  · simpa [Real.norm_eq_abs] using abs_drift_le P δ w N x j


/-! ## Pathwise solutions -/

/-- `φ` is a (continuous) solution of the particle system driven by the continuous paths `b j`
and started at `x0`: for all `t ≥ 0` and all rotators `j`,
`φ_j(t) = x0_j + ∫₀ᵗ drift_j(φ(s)) ds + b_j(t)`. -/
def IsPathSolution (b : Fin N → ℝ≥0 → ℝ) (x0 : Fin N → ℝ) (φ : ℝ≥0 → Fin N → ℝ) : Prop :=
  Continuous φ ∧ ∀ (t : ℝ≥0) (j : Fin N),
    φ t j = x0 j + (∫ s in (0 : ℝ)..t, drift P δ w N (φ s.toNNReal) j) + b j t

/-- A path solution with `b 0 = 0` starts at `x0`. -/
lemma IsPathSolution.initial {b : Fin N → ℝ≥0 → ℝ} {x0 : Fin N → ℝ} {φ : ℝ≥0 → Fin N → ℝ}
    (h : IsPathSolution P δ w N b x0 φ) (hb0 : ∀ j, b j 0 = 0) : φ 0 = x0 := by
  funext j
  simpa [hb0 j] using h.2 0 j

/-- The driving paths extended to all of `ℝ` (constant on `(-∞, 0]`). -/
def noise {N : ℕ} (b : Fin N → ℝ≥0 → ℝ) (t : ℝ) : Fin N → ℝ := fun j => b j t.toNNReal

/-- The vector field of the ODE satisfied by `y = φ - b`: `y' = drift(y + b(t))`. -/
def field (b : Fin N → ℝ≥0 → ℝ) (t : ℝ) (y : Fin N → ℝ) : Fin N → ℝ :=
  drift P δ w N (y + noise b t)

variable {P δ w N}

lemma continuous_noise {b : Fin N → ℝ≥0 → ℝ} (hb : ∀ j, Continuous (b j)) :
    Continuous (noise b) :=
  continuous_pi fun j => (hb j).comp continuous_real_toNNReal

lemma field_lipschitz (b : Fin N → ℝ≥0 → ℝ) (t : ℝ) :
    LipschitzWith (Real.toNNReal (2 * |P.K|)) (field P δ w N b t) :=
  LipschitzWith.of_dist_le_mul fun y y' => by
    simpa [field, dist_add_right] using
      (drift_lipschitz P δ w N).dist_le_mul (y + noise b t) (y' + noise b t)

lemma continuous_field_time {b : Fin N → ℝ≥0 → ℝ} (hb : ∀ j, Continuous (b j))
    (y : Fin N → ℝ) : Continuous fun t => field P δ w N b t y :=
  (drift_lipschitz P δ w N).continuous.comp (continuous_const.add (continuous_noise hb))

/-- The ODE solution gives the integral equation on `[0, n]`. -/
lemma eq_of_hasDerivWithinAt {b : Fin N → ℝ≥0 → ℝ} (hb : ∀ j, Continuous (b j))
    {x0 : Fin N → ℝ} {y : ℝ → Fin N → ℝ} {n : ℕ} (hy0 : y 0 = x0)
    (hy : ∀ t ∈ Icc (0 : ℝ) n, HasDerivWithinAt y (field P δ w N b t (y t)) (Icc 0 n) t) :
    ∀ t ∈ Icc (0 : ℝ) n, ∀ j, y t j = x0 j + ∫ s in (0 : ℝ)..t, field P δ w N b s (y s) j := by
  intro t ht j
  have hcont : ContinuousOn y (Icc 0 n) := fun t ht => (hy t ht).continuousWithinAt
  have hF : ContinuousOn (fun s => field P δ w N b s (y s)) (Icc 0 n) :=
    (drift_lipschitz P δ w N).continuous.comp_continuousOn
      (hcont.add (continuous_noise hb).continuousOn)
  have hsub : Icc (0 : ℝ) t ⊆ Icc 0 n := Icc_subset_Icc_right ht.2
  have hFj : ContinuousOn (fun s => field P δ w N b s (y s) j) (Icc 0 t) :=
    ((continuous_apply j).comp_continuousOn hF).mono hsub
  have hcj : ContinuousOn (fun s => y s j) (Icc 0 t) :=
    ((continuous_apply j).comp_continuousOn hcont).mono hsub
  have key := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1 hcj
    (f' := fun s => field P δ w N b s (y s) j) (fun s hs => by
      have hs' : s ∈ Icc (0 : ℝ) n := hsub ⟨hs.1.le, hs.2.le⟩
      have hnhds : Icc (0 : ℝ) n ∈ nhds s :=
        Icc_mem_nhds (hs.1) (lt_of_lt_of_le hs.2 ht.2)
      exact (hasDerivAt_pi.mp ((hy s hs').hasDerivAt hnhds) j).hasDerivWithinAt)
    (hFj.intervalIntegrable_of_Icc ht.1)
  rw [key, hy0]; ring

/-- The integral equation gives the ODE (right derivative). -/
lemma hasDerivWithinAt_of_eq {b : Fin N → ℝ≥0 → ℝ} (hb : ∀ j, Continuous (b j))
    {x0 : Fin N → ℝ} {y : ℝ → Fin N → ℝ} (hyc : Continuous y)
    (heq : ∀ t : ℝ, 0 ≤ t → ∀ j, y t j = x0 j + ∫ s in (0 : ℝ)..t, field P δ w N b s (y s) j) :
    ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt y (field P δ w N b t (y t)) (Ici t) t := by
  intro t ht
  rw [hasDerivWithinAt_pi]
  intro j
  have hcont : Continuous fun s => field P δ w N b s (y s) j :=
    (continuous_apply j).comp ((drift_lipschitz P δ w N).continuous.comp
      (hyc.add (continuous_noise hb)))
  have hD := (hcont.integral_hasStrictDerivAt 0 t).hasDerivAt
  exact ((hD.const_add (x0 j)).hasDerivWithinAt (s := Ici t)).congr
    (fun u hu => heq u (ht.trans hu) j) (heq t ht j)

lemma hasDerivWithinAt_Ici_of_Icc {y : ℝ → Fin N → ℝ} {y' : Fin N → ℝ} {n : ℕ} {t : ℝ}
    (ht : t ∈ Ico (0 : ℝ) n) (h : HasDerivWithinAt y y' (Icc 0 n) t) :
    HasDerivWithinAt y y' (Ici t) t :=
  h.mono_of_mem_nhdsWithin (Filter.mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1))

/-- Uniqueness of the pathwise solution. -/
theorem pathSolution_unique {b : Fin N → ℝ≥0 → ℝ} (hb : ∀ j, Continuous (b j))
    {x0 : Fin N → ℝ} {φ ψ : ℝ≥0 → Fin N → ℝ}
    (hφ : IsPathSolution P δ w N b x0 φ) (hψ : IsPathSolution P δ w N b x0 ψ) : φ = ψ := by
  -- `Y φ = φ - b` solves the ODE `y' = drift (y + b)`.
  have aux : ∀ χ : ℝ≥0 → Fin N → ℝ, IsPathSolution P δ w N b x0 χ →
      Continuous (fun s : ℝ => χ s.toNNReal - noise b s) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ j, χ t.toNNReal j - noise b t j =
        x0 j + ∫ s in (0 : ℝ)..t,
          field P δ w N b s (χ s.toNNReal - noise b s) j) := by
    intro χ hχ
    refine ⟨(hχ.1.comp continuous_real_toNNReal).sub (continuous_noise hb), fun t ht j => ?_⟩
    have h := hχ.2 t.toNNReal j
    rw [Real.coe_toNNReal t ht] at h
    simp only [field, sub_add_cancel, noise]
    linarith
  have h0 : ∀ χ : ℝ≥0 → Fin N → ℝ, IsPathSolution P δ w N b x0 χ →
      (fun s : ℝ => χ s.toNNReal - noise b s) 0 = x0 := fun χ hχ => by
    funext j
    simpa using (aux χ hχ).2 0 le_rfl j
  funext t
  have hEq := ODE_solution_unique (v := field P δ w N b) (K := Real.toNNReal (2 * |P.K|))
    (a := 0) (b := (⌈(t : ℝ)⌉₊ : ℝ)) (field_lipschitz b)
    (aux φ hφ).1.continuousOn
    (fun s hs => hasDerivWithinAt_of_eq hb (aux φ hφ).1 (aux φ hφ).2 s hs.1)
    (aux ψ hψ).1.continuousOn
    (fun s hs => hasDerivWithinAt_of_eq hb (aux ψ hψ).1 (aux ψ hψ).2 s hs.1)
    ((h0 φ hφ).trans (h0 ψ hψ).symm) (x := (t : ℝ)) ⟨t.2, Nat.le_ceil _⟩
  funext j
  have := congrFun hEq j
  simpa [noise] using this

/-- Existence of the ODE solution on a fixed horizon `[0, n]` (Picard–Lindelöf; the field is
globally Lipschitz and bounded). -/
lemma exists_solution_Icc {b : Fin N → ℝ≥0 → ℝ} (hb : ∀ j, Continuous (b j))
    (x0 : Fin N → ℝ) (n : ℕ) :
    ∃ y : ℝ → Fin N → ℝ, y 0 = x0 ∧
      ∀ t ∈ Icc (0 : ℝ) n, HasDerivWithinAt y (field P δ w N b t (y t)) (Icc 0 n) t := by
  set L : ℝ≥0 := Real.toNNReal (|δ| * omegaMax P + |P.K|) with hL
  have hPL : IsPicardLindelof (field P δ w N b) (tmin := 0) (tmax := (n : ℝ))
      (⟨0, by simp⟩ : Icc (0 : ℝ) n) x0 (L * n) 0 L (Real.toNNReal (2 * |P.K|)) :=
    { lipschitzOnWith := fun t _ => (field_lipschitz b t).lipschitzOnWith
      continuousOn := fun x _ => (continuous_field_time hb x).continuousOn
      norm_le := fun t _ x _ => by
        rw [hL, Real.coe_toNNReal _ (by
          have := omegaMax_nonneg P; positivity)]
        exact norm_drift_le P δ w N _
      mul_max_le := by simp }
  obtain ⟨y, hy0, hy⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt
    (x := x0) (Metric.mem_closedBall_self le_rfl)
  exact ⟨y, hy0, hy⟩

/-- Solutions on horizons `m ≤ n` agree on `[0, m]` (Gronwall uniqueness). -/
lemma solution_Icc_eq {b : Fin N → ℝ≥0 → ℝ} {x0 : Fin N → ℝ} {y z : ℝ → Fin N → ℝ} {m n : ℕ}
    (hmn : m ≤ n) (hy0 : y 0 = x0) (hz0 : z 0 = x0)
    (hy : ∀ t ∈ Icc (0 : ℝ) n, HasDerivWithinAt y (field P δ w N b t (y t)) (Icc 0 n) t)
    (hz : ∀ t ∈ Icc (0 : ℝ) m, HasDerivWithinAt z (field P δ w N b t (z t)) (Icc 0 m) t) :
    EqOn y z (Icc 0 m) := by
  have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
  exact ODE_solution_unique (v := field P δ w N b) (K := Real.toNNReal (2 * |P.K|))
    (field_lipschitz b)
    (fun t ht => (hy t ⟨ht.1, ht.2.trans hmn'⟩).continuousWithinAt.mono
      (Icc_subset_Icc_right hmn'))
    (fun t ht => hasDerivWithinAt_Ici_of_Icc (n := n) ⟨ht.1, lt_of_lt_of_le ht.2 hmn'⟩
      (hy t ⟨ht.1, ht.2.le.trans hmn'⟩))
    (fun t ht => (hz t ht).continuousWithinAt)
    (fun t ht => hasDerivWithinAt_Ici_of_Icc (n := m) ht (hz t ⟨ht.1, ht.2.le⟩))
    (hy0.trans hz0.symm)

/-- **Existence of pathwise solutions.** For every family of continuous paths `b j` and every
`x0` there is a continuous solution of the integral equation. The proof solves the ODE
`y' = drift(y + b(t))` on each horizon `[0, n]` by Picard–Lindelöf and glues the solutions using
uniqueness. -/
theorem exists_pathSolution {b : Fin N → ℝ≥0 → ℝ} (hb : ∀ j, Continuous (b j))
    (x0 : Fin N → ℝ) : ∃ φ : ℝ≥0 → Fin N → ℝ, IsPathSolution P δ w N b x0 φ := by
  choose α hα0 hαd using fun n : ℕ => exists_solution_Icc (P := P) (δ := δ) (w := w) hb x0 n
  obtain ⟨y, hy⟩ : ∃ y : ℝ → Fin N → ℝ, ∀ t, y t = α ⌈t⌉₊ t := ⟨_, fun _ => rfl⟩
  have hyn : ∀ n : ℕ, ∀ t ∈ Icc (0 : ℝ) n, y t = α n t := by
    intro n t ht
    have hc : ⌈t⌉₊ ≤ n := Nat.ceil_le.mpr ht.2
    rw [hy]
    exact (solution_Icc_eq hc (hα0 n) (hα0 _) (hαd n) (hαd _) ⟨ht.1, Nat.le_ceil t⟩).symm
  have hy0 : y 0 = x0 := by simp [hy, hα0]
  have hyd : ∀ n : ℕ, ∀ t ∈ Icc (0 : ℝ) n,
      HasDerivWithinAt y (field P δ w N b t (y t)) (Icc 0 n) t := fun n t ht => by
    rw [hyn n t ht]
    exact (hαd n t ht).congr (fun s hs => hyn n s hs) (hyn n t ht)
  have hyc : ContinuousOn y (Ici 0) := fun t ht => by
    have htn : t < ((⌈t⌉₊ + 1 : ℕ) : ℝ) := by
      push_cast; linarith [Nat.le_ceil t]
    refine ((hyd (⌈t⌉₊ + 1) t ⟨ht, htn.le⟩).continuousWithinAt).mono_of_mem_nhdsWithin ?_
    rw [← Ici_inter_Iic]
    exact Filter.inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds htn))
  refine ⟨fun τ => y τ + noise b τ, ?_, fun τ j => ?_⟩
  · exact (hyc.comp_continuous NNReal.continuous_coe (fun τ => τ.2)).add
      ((continuous_noise hb).comp NNReal.continuous_coe)
  · have ht : (τ : ℝ) ∈ Icc (0 : ℝ) ⌈(τ : ℝ)⌉₊ := ⟨τ.2, Nat.le_ceil _⟩
    have h1 := eq_of_hasDerivWithinAt hb hy0 (hyd ⌈(τ : ℝ)⌉₊) _ ht j
    have h2 : ∫ s in (0 : ℝ)..τ, drift P δ w N (y s.toNNReal + noise b s.toNNReal) j =
        ∫ s in (0 : ℝ)..τ, field P δ w N b s (y s) j := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      have hs0 : 0 ≤ s := by
        rcases Set.mem_uIcc.mp hs with h | h
        · exact h.1
        · exact τ.2.trans h.1
      simp only [field, Real.coe_toNNReal s hs0]
    simp only [Pi.add_apply, noise, Real.toNNReal_coe] at h1 ⊢
    rw [h2, h1]

/-- **Existence and uniqueness of pathwise solutions.** For every family of continuous paths `b j`
and every initial condition `x0` there is a unique continuous solution of the integral equation
`φ_j(t) = x0_j + ∫₀ᵗ drift_j(φ(s)) ds + b_j(t)`. (For `b 0 = 0`, as for Brownian paths, the
solution starts at `x0`, see `IsPathSolution.initial`; the existence statement does not need
`b 0 = 0`.) -/
theorem exists_unique_pathSolution {b : Fin N → ℝ≥0 → ℝ} (hb : ∀ j, Continuous (b j))
    (x0 : Fin N → ℝ) : ∃! φ : ℝ≥0 → Fin N → ℝ, IsPathSolution P δ w N b x0 φ := by
  obtain ⟨φ, hφ⟩ := exists_pathSolution (P := P) (δ := δ) (w := w) hb x0
  exact ⟨φ, hφ, fun ψ hψ => pathSolution_unique hb hψ hφ⟩

/-! ## The particle system on a probability space -/

variable (P δ w N)

/-- Source definition (strong solution; Karatzas–Shreve Def. 5.2.1): the particle system on the
probability space `(Ω, μ)`: independent real Brownian motions `B j`, one per rotator, independent
of the initial angles `φ 0`, and lifted angles `φ t` (all random variables) that are almost surely
continuous (indeed all paths are continuous) and solve, for almost every `ω`, the integral
equation `φ_j(t) = φ_j(0) + ∫₀ᵗ drift_j(φ(s)) ds + B_j(t)` (`IsPathSolution` with driving paths
`t ↦ B j t ω`). No filtration is mentioned: the noise is additive and the drift Lipschitz, so by
`exists_unique_pathSolution` the solution is a functional of `φ 0` and the Brownian paths. -/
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

/-! ## Empirical measures -/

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

end Kuramoto
