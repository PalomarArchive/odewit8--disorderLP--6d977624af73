module

public import KuramotoLean.T1.HalfLineAtoms
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Basic.Denumerable

/-! # T1-6: absolutely summable Seeley moment coefficients

Correcting moment n with a finite interpolation block leaves the smaller
moments unchanged. Placing the correction sufficiently far out makes its
lower absolute moments at most a geometric tail.
-/

@[expose] public section

noncomputable section

open Filter

namespace Kuramoto.T1

private structure MomentRow (k : ℕ) where
  a : Fin (k+1) → ℝ
  b : Fin (k+1) → ℝ

private def moment {k : ℕ} (u : MomentRow k) (p : ℕ) : ℝ :=
  ∑ j, u.a j * (-u.b j)^p

private def blockRows (pick : ∀ n : ℕ, ℝ → MomentRow n) (n : ℕ) : MomentRow n :=
  pick n (1 - ∑ j : Fin n, moment (blockRows pick j.val) n)
termination_by n
decreasing_by exact j.isLt

/-- There are signed Seeley coefficients at dilation factors at least one with
every absolute moment finite and every signed reflected moment equal to one. -/
theorem exists_halfLine_moments :
    ∃ a b : ℕ → ℝ, (∀ i, 1 ≤ b i) ∧ ∀ n : ℕ,
      Summable (fun i => |a i| * b i ^ n) ∧ (∑' i, a i * (-b i)^n) = 1 := by
  classical
  choose aa bb hpos hann hdiag hsmall using exists_moment_block
  let pick (n : ℕ) (d : ℝ) : MomentRow n := ⟨aa n d, bb n d⟩
  let R := blockRows pick
  let d (n : ℕ) := 1 - ∑ j : Fin n, moment (R j) n
  have hR (n : ℕ) : R n = pick n (d n) := by
    change blockRows pick n = _
    rw [blockRows]
  let J := (k : ℕ) × Fin (k+1)
  let a (z : J) := (R z.1).a z.2
  let b (z : J) := (R z.1).b z.2
  have hb (z : J) : 1 ≤ b z := by dsimp only [b]; rw [hR]; exact hpos _ _ _
  have hab (p : ℕ) : Summable (fun z : J => |a z| * b z ^ p) := by
    apply (summable_sigma_of_nonneg (fun z : J => mul_nonneg (abs_nonneg _) (pow_nonneg (zero_le_one.trans (hb z)) p))).mpr
    refine ⟨fun _ => Summable.of_finite, ?_⟩
    apply Summable.of_norm_bounded_eventually_nat (summable_geometric_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
    filter_upwards [eventually_gt_atTop p] with k hk
    simp only [tsum_fintype, Real.norm_eq_abs]
    rw [abs_of_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (pow_nonneg (zero_le_one.trans (hb ⟨k,i⟩)) p))]
    change (∑ i, |(R k).a i| * (R k).b i ^ p) ≤ _
    rw [hR]
    exact hsmall _ _ p hk
  have hmoment (p : ℕ) : (∑' z : J, a z * (-b z)^p) = 1 := by
    have hs : Summable (fun z : J => a z * (-b z)^p) := by
      apply Summable.of_norm
      simpa only [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg,
        abs_of_nonneg (zero_le_one.trans (hb _))] using hab p
    rw [hs.tsum_sigma' (fun _ => Summable.of_finite)]
    simp only [tsum_fintype]
    change (∑' k : ℕ, moment (R k) p) = 1
    rw [tsum_eq_sum (s := Finset.range (p+1))]
    · rw [Finset.sum_range_succ, hR p]
      change _ + (∑ j, aa p (d p) j * (-bb p (d p) j)^p) = 1
      rw [hdiag]
      dsimp only [d]
      rw [Fin.sum_univ_eq_sum_range (fun j => moment (R j) p) p]
      ring
    · intro k hk
      rw [Finset.mem_range, not_lt] at hk
      rw [hR]
      exact hann _ _ p (by omega)
  let : Infinite J := Infinite.of_injective (fun k : ℕ => (⟨k,0⟩ : J))
    (fun _ _ h => congrArg Sigma.fst h)
  obtain ⟨e⟩ : Nonempty (ℕ ≃ J) := nonempty_equiv_of_countable
  refine ⟨a ∘ e, b ∘ e, fun i => hb _, fun p => ⟨e.summable_iff.mpr (hab p), ?_⟩⟩
  exact (e.tsum_eq (fun z : J => a z * (-b z)^p)).trans (hmoment p)

end Kuramoto.T1
