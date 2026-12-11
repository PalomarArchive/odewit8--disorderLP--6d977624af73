module

public import KuramotoLean.FunEmbed

/-! # T1-6: real Fourier reconstruction of the lifted kernel modes -/

@[expose] public section

noncomputable section

open scoped ComplexConjugate

namespace Kuramoto.T1

/-- Extend positive Fourier modes by reality and set the unused mean to zero.
Weighted absolute summability is preserved at every integer order. -/
theorem extend_kernel_modes (c : ℕ → ℂ)
    (hc : ∀ p : ℕ, Summable (fun n : ℕ => freq n ^ p * ‖c n‖)) :
    ∃ a : ℤ → ℂ, (∀ n : ℕ, a ((n : ℤ) + 1) = c n) ∧
      (∀ m : ℤ, a (-m) = conj (a m)) ∧
      ∀ p : ℕ, Summable (fun m : ℤ => |(m : ℝ)| ^ p * ‖a m‖) := by
  let a : ℤ → ℂ
    | .ofNat 0 => 0
    | .ofNat (n + 1) => c n
    | .negSucc n => conj (c n)
  have hp (n : ℕ) : a ((n : ℤ) + 1) = c n := rfl
  have hn (n : ℕ) : a (-((n : ℤ) + 1)) = conj (c n) := rfl
  refine ⟨a, hp, ?_, ?_⟩
  · rintro ((_ | n) | n)
    · change 0 = conj (0 : ℂ); simp
    · rfl
    · change c n = conj (conj (c n)); simp
  · intro p
    refine Summable.of_nat_of_neg_add_one ?_ ?_
    · rw [← summable_nat_add_iff 1]
      refine (hc p).congr fun n => ?_
      rw [Nat.cast_succ, hp]
      simp [freq, abs_of_nonneg (show 0 ≤ (n : ℝ) + 1 by positivity)]
    · refine (hc p).congr fun n => ?_
      rw [hn]
      simp [freq, abs_of_nonpos (show -1 + -(n : ℝ) ≤ 0 by linarith)]

end Kuramoto.T1
