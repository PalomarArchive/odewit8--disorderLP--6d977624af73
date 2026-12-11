module

public import Mathlib.Probability.Martingale.OptionalStopping
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Block D6: Doob's bound for `Σ z_n` ([LP, (5.17)–(5.18)], event `Ω₂^N`)

`z_n = p_{ψ_{n-1}}(Z_{n,T})` are martingale increments for the filtration `ℱ_{T_n}` with
`E z_n² ≲ 1/N`. Doob's `L²` maximal inequality gives
`P(∃ m ≤ n_f, |Σ_{i<m} z_{i+1}| > a) ≤ n_f V / a²`.

Hypotheses (not derived here, see the labels in `doob_sum_bound`):
* `hz`: `z_{i+1}` is `𝒢_{i+1}`-measurable (with `𝒢_i = ℱ_{T_i}`; needs `ψ_i` to be `ℱ_{T_i}`-measurable);
* `hcen`: `E[z_{i+1} | 𝒢_i] = 0` (conditional centring of `Z_{i+1,T}(h)` with `h = R_{ψ_i} v₀`);
* `hL2`, `hvar`: `z_i ∈ L²` and `E z_{i+1}² ≤ V` (`V = C/N`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

noncomputable section

namespace KuramotoLean
namespace Doob

variable {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {𝒢 : Filtration ℕ m} {z : ℕ → Ω → ℝ}

/-- Partial sums `S_k = Σ_{i<k} z_{i+1}`. -/
def psum (z : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) : ℝ := ∑ i ∈ range k, z (i + 1) ω

lemma psum_succ (k : ℕ) : psum z (k + 1) = psum z k + z (k + 1) := by
  funext ω; simp [psum, sum_range_succ]

lemma memLp_psum (hL2 : ∀ i, MemLp (z i) 2 μ) (k : ℕ) : MemLp (psum z k) 2 μ := by
  have := memLp_finsetSum' (p := 2) (range k) (fun i _ => hL2 (i + 1)) (μ := μ)
  convert this using 1
  funext ω; simp [psum]

lemma stronglyMeasurable_psum (hz : ∀ i, StronglyMeasurable[𝒢 (i + 1)] (z (i + 1))) (k : ℕ) :
    StronglyMeasurable[𝒢 k] (psum z k) := by
  have : psum z k = ∑ i ∈ range k, z (i + 1) := by funext ω; simp [psum]
  rw [this]
  refine Finset.stronglyMeasurable_sum _ fun i hi => ?_
  exact (hz i).mono (𝒢.mono (Nat.succ_le_of_lt (Finset.mem_range.1 hi)))

/-- Orthogonality: `E[S_k z_{k+1} | 𝒢_k] = 0`. -/
lemma condExp_cross (hz : ∀ i, StronglyMeasurable[𝒢 (i + 1)] (z (i + 1)))
    (hL2 : ∀ i, MemLp (z i) 2 μ) (hcen : ∀ i, μ[z (i + 1) | 𝒢 i] =ᵐ[μ] 0) (k : ℕ) :
    μ[psum z k * z (k + 1) | 𝒢 k] =ᵐ[μ] 0 := by
  have hint : Integrable (psum z k * z (k + 1)) μ :=
    (memLp_psum hL2 k).integrable_mul (hL2 (k + 1))
  filter_upwards [condExp_mul_of_stronglyMeasurable_left (stronglyMeasurable_psum hz k) hint
    ((hL2 (k + 1)).integrable one_le_two), hcen k] with ω h1 h2
  simp [h1, h2]

lemma integral_cross (hz : ∀ i, StronglyMeasurable[𝒢 (i + 1)] (z (i + 1)))
    (hL2 : ∀ i, MemLp (z i) 2 μ) (hcen : ∀ i, μ[z (i + 1) | 𝒢 i] =ᵐ[μ] 0) (k : ℕ) :
    ∫ ω, psum z k ω * z (k + 1) ω ∂μ = 0 := by
  have := integral_condExp (μ := μ) (f := psum z k * z (k + 1)) (𝒢.le k)
  rw [integral_congr_ae (condExp_cross hz hL2 hcen k)] at this
  simpa using this.symm

/-- `S_k²` is a submartingale. -/
lemma submartingale_sq (hz : ∀ i, StronglyMeasurable[𝒢 (i + 1)] (z (i + 1)))
    (hL2 : ∀ i, MemLp (z i) 2 μ) (hcen : ∀ i, μ[z (i + 1) | 𝒢 i] =ᵐ[μ] 0) :
    Submartingale (fun k => psum z k ^ 2) 𝒢 μ := by
  refine submartingale_of_condExp_sub_nonneg_nat
    (fun k => (stronglyMeasurable_psum hz k).pow 2)
    (fun k => (memLp_psum hL2 k).integrable_sq) fun k => ?_
  have hc : Integrable (psum z k * z (k + 1)) μ :=
    (memLp_psum hL2 k).integrable_mul (hL2 (k + 1))
  have hq : Integrable (fun ω => z (k + 1) ω ^ 2) μ := (hL2 (k + 1)).integrable_sq
  have heq : (fun k' => psum z k' ^ 2) (k + 1) - (fun k' => psum z k' ^ 2) k =
      (2 : ℝ) • (psum z k * z (k + 1)) + fun ω => z (k + 1) ω ^ 2 := by
    funext ω; simp [psum_succ]; ring
  rw [heq]
  filter_upwards [condExp_add (hc.smul (2 : ℝ)) hq (𝒢 k), condExp_smul (2 : ℝ)
    (psum z k * z (k + 1)) (𝒢 k), condExp_cross hz hL2 hcen k,
    condExp_nonneg (m := 𝒢 k) (f := fun ω => z (k + 1) ω ^ 2)
      (Filter.Eventually.of_forall fun ω => sq_nonneg _)] with ω h1 h2 h3 h4
  simp only [Pi.zero_apply] at h3 h4 ⊢
  rw [h1]
  simp only [Pi.add_apply]
  rw [h2]
  simp [h3]
  exact h4

/-- `E S_k² ≤ k V`. -/
lemma integral_psum_sq_le (hz : ∀ i, StronglyMeasurable[𝒢 (i + 1)] (z (i + 1)))
    (hL2 : ∀ i, MemLp (z i) 2 μ) (hcen : ∀ i, μ[z (i + 1) | 𝒢 i] =ᵐ[μ] 0) {V : ℝ}
    (hvar : ∀ i, ∫ ω, z (i + 1) ω ^ 2 ∂μ ≤ V) (k : ℕ) :
    ∫ ω, psum z k ω ^ 2 ∂μ ≤ k * V := by
  induction k with
  | zero => simp [psum]
  | succ k ih =>
    have hc : Integrable (psum z k * z (k + 1)) μ :=
      (memLp_psum hL2 k).integrable_mul (hL2 (k + 1))
    have hq : Integrable (fun ω => z (k + 1) ω ^ 2) μ := (hL2 (k + 1)).integrable_sq
    have hs : Integrable (fun ω => psum z k ω ^ 2) μ := (memLp_psum hL2 k).integrable_sq
    have h : (fun ω => psum z (k + 1) ω ^ 2) =
        fun ω => psum z k ω ^ 2 + (2 * (psum z k ω * z (k + 1) ω) + z (k + 1) ω ^ 2) := by
      funext ω; simp [psum_succ]; ring
    have hrest : Integrable (fun ω => 2 * (psum z k ω * z (k + 1) ω) + z (k + 1) ω ^ 2) μ :=
      (hc.const_mul 2).add hq
    have hc2 : Integrable (fun ω => 2 * (psum z k ω * z (k + 1) ω)) μ := hc.const_mul 2
    rw [h, integral_add hs hrest, integral_add hc2 hq, integral_const_mul]
    have hx := integral_cross hz hL2 hcen k
    rw [hx]
    have := hvar k
    push_cast
    linarith

/-- **Doob `L²` maximal inequality for the sum** ([LP, (5.17)–(5.18)]):
`a² · P(∃ m ≤ n, |S_m| > a) ≤ n V`. -/
theorem doob_sum_bound (hz : ∀ i, StronglyMeasurable[𝒢 (i + 1)] (z (i + 1)))
    (hL2 : ∀ i, MemLp (z i) 2 μ) (hcen : ∀ i, μ[z (i + 1) | 𝒢 i] =ᵐ[μ] 0) {V : ℝ}
    (hvar : ∀ i, ∫ ω, z (i + 1) ω ^ 2 ∂μ ≤ V) (a : ℝ≥0) (ha : 0 < a) (n : ℕ) :
    (a : ℝ≥0∞) ^ 2 * μ {ω | ∃ k ≤ n, (a : ℝ) < |psum z k ω|} ≤ ENNReal.ofReal (n * V) := by
  set E : Set Ω := {ω | ((a ^ 2 : ℝ≥0) : ℝ) ≤ (range (n + 1)).sup' nonempty_range_add_one
        fun k => psum z k ω ^ 2} with hE
  have hmax : ((a ^ 2 : ℝ≥0) : ℝ≥0∞) * μ E ≤ ENNReal.ofReal (∫ ω in E, psum z n ω ^ 2 ∂μ) :=
    maximal_ineq (f := fun k ω => psum z k ω ^ 2) (submartingale_sq hz hL2 hcen)
      (fun k ω => sq_nonneg (psum z k ω)) (ε := a ^ 2) n
  have hsub : {ω | ∃ k ≤ n, (a : ℝ) < |psum z k ω|} ⊆ E := by
    rintro ω ⟨k, hk, hlt⟩
    rw [hE, Set.mem_ofPred_eq, NNReal.coe_pow]
    refine le_trans ?_ (Finset.le_sup' (fun k => psum z k ω ^ 2) (Finset.mem_range.2 (show k < n + 1 by omega)))
    rw [← sq_abs (psum z k ω)]
    exact pow_le_pow_left₀ a.2 hlt.le 2
  have h1 : (a : ℝ≥0∞) ^ 2 * μ {ω | ∃ k ≤ n, (a : ℝ) < |psum z k ω|} ≤
      ((a ^ 2 : ℝ≥0) : ℝ≥0∞) * μ E := by
    rw [ENNReal.coe_pow]; exact mul_le_mul_right (measure_mono hsub) _
  have h2 : ENNReal.ofReal (∫ ω in E, psum z n ω ^ 2 ∂μ) ≤ ENNReal.ofReal (n * V) :=
    ENNReal.ofReal_le_ofReal ((setIntegral_le_integral
      (memLp_psum hL2 n).integrable_sq (Filter.Eventually.of_forall fun ω => sq_nonneg _)).trans
      (integral_psum_sq_le hz hL2 hcen hvar n))
  exact h1.trans (hmax.trans h2)

/-- Real-valued form: with `μ(bad) ≤ n V / a²`. -/
theorem measureReal_bad_le (hz : ∀ i, StronglyMeasurable[𝒢 (i + 1)] (z (i + 1)))
    (hL2 : ∀ i, MemLp (z i) 2 μ) (hcen : ∀ i, μ[z (i + 1) | 𝒢 i] =ᵐ[μ] 0) {V : ℝ}
    (hvar : ∀ i, ∫ ω, z (i + 1) ω ^ 2 ∂μ ≤ V) {a : ℝ} (ha : 0 < a) (n : ℕ) :
    μ.real {ω | ∃ k ≤ n, a < |psum z k ω|} ≤ n * V / a ^ 2 := by
  have h := doob_sum_bound hz hL2 hcen hvar a.toNNReal (by simpa using ha) n
  have hne : μ {ω | ∃ k ≤ n, a < |psum z k ω|} ≠ ⊤ := measure_ne_top _ _
  have hea : ((a.toNNReal : ℝ≥0∞)) ^ 2 = ENNReal.ofReal (a ^ 2) := by
    rw [ENNReal.ofReal_pow ha.le, ENNReal.ofReal]
  rw [Real.coe_toNNReal _ ha.le] at h
  rw [hea] at h
  have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h2
  have hV : 0 ≤ V := le_trans (integral_nonneg fun ω => sq_nonneg _) (hvar 0)
  rw [ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg n) hV)] at h2
  rw [le_div_iff₀ (by positivity)]
  simpa [Measure.real, mul_comm] using h2

/-- **`hDoob` with the paper's parameters.** If `E z_{i+1}² ≤ C/N`, `n_f ≤ √N t_f/T` and
`a = N^{-1/4+2ζ}`, then the event
`Ω₂ = {∀ m ≤ n_f, |Σ_{i<m} z_{i+1}| ≤ N^{-1/4+2ζ}}` fails with probability at most
`(t_f C / T) N^{-4ζ}` (→ 0 for `ζ > 0`). -/
theorem measureReal_compl_Omega2_le (hz : ∀ i, StronglyMeasurable[𝒢 (i + 1)] (z (i + 1)))
    (hL2 : ∀ i, MemLp (z i) 2 μ) (hcen : ∀ i, μ[z (i + 1) | 𝒢 i] =ᵐ[μ] 0)
    {N : ℕ} (hN : 0 < N) {C ζ T tf : ℝ} (hC : 0 ≤ C) (hT : 0 < T) (htf : 0 ≤ tf)
    (hvar : ∀ i, ∫ ω, z (i + 1) ω ^ 2 ∂μ ≤ C / N) {nf : ℕ}
    (hnf : (nf : ℝ) * T ≤ Real.sqrt N * tf) :
    μ.real {ω | ¬ ∀ k ≤ nf, |psum z k ω| ≤ (N : ℝ) ^ (-1 / 4 + 2 * ζ)} ≤
      tf * C / T * (N : ℝ) ^ (-4 * ζ) := by
  have hNp : (0 : ℝ) < N := by exact_mod_cast hN
  set a : ℝ := (N : ℝ) ^ (-1 / 4 + 2 * ζ) with ha_def
  have ha : 0 < a := Real.rpow_pos_of_pos hNp _
  have hset : {ω | ¬ ∀ k ≤ nf, |psum z k ω| ≤ a} = {ω | ∃ k ≤ nf, a < |psum z k ω|} := by
    ext ω; simp
  rw [hset]
  refine (measureReal_bad_le hz hL2 hcen hvar ha nf).trans ?_
  have ha2 : a ^ 2 = (N : ℝ) ^ (-1 / 2 + 4 * ζ) := by
    rw [ha_def, ← Real.rpow_natCast, ← Real.rpow_mul hNp.le]; congr 1; push_cast; ring
  have hnf' : (nf : ℝ) ≤ Real.sqrt N * tf / T := by rw [le_div_iff₀ hT]; exact hnf
  have hsq : Real.sqrt N = (N : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow N
  have hN12 : (N : ℝ) ^ (-1 / 2 : ℝ) = (N : ℝ) ^ (1 / 2 : ℝ) / N := by
    rw [show (-1 / 2 : ℝ) = 1 / 2 - 1 by norm_num, Real.rpow_sub hNp, Real.rpow_one]
  have hDB : (N : ℝ) ^ (-4 * ζ) * (N : ℝ) ^ (-1 / 2 + 4 * ζ) = (N : ℝ) ^ (-1 / 2 : ℝ) := by
    rw [← Real.rpow_add hNp]; congr 1; ring
  have hkey : (N : ℝ) ^ (1 / 2 : ℝ) * (C / N) / (N : ℝ) ^ (-1 / 2 + 4 * ζ) =
      C * (N : ℝ) ^ (-4 * ζ) := by
    rw [div_eq_iff (Real.rpow_pos_of_pos hNp _).ne']
    calc (N : ℝ) ^ (1 / 2 : ℝ) * (C / N) = C * ((N : ℝ) ^ (1 / 2 : ℝ) / N) := by ring
      _ = C * ((N : ℝ) ^ (-4 * ζ) * (N : ℝ) ^ (-1 / 2 + 4 * ζ)) := by rw [hDB, hN12]
      _ = _ := by ring
  calc (nf : ℝ) * (C / N) / a ^ 2 ≤ (Real.sqrt N * tf / T) * (C / N) / a ^ 2 := by
        gcongr
    _ = tf / T * ((N : ℝ) ^ (1 / 2 : ℝ) * (C / N) / (N : ℝ) ^ (-1 / 2 + 4 * ζ)) := by
        rw [ha2, hsq]; ring
    _ = tf * C / T * (N : ℝ) ^ (-4 * ζ) := by rw [hkey]; ring

end Doob
end KuramotoLean
