module

public import KuramotoLean.T1.SemigroupHd
public import KuramotoLean.T1.SemigroupInterpolation

/-! # T1-6: Sobolev regularity of adjoint kernel vectors

In normalized Fourier coordinates the second derivative has order two and
the perturbation has order one. The kernel equation therefore supplies one
additional derivative at each step.
-/

@[expose] public section

noncomputable section

namespace Kuramoto.T1

variable {P : Params}

private lemma incl_one_step (s t : ℝ) :
    inclH P (s - 1) (s - 2) (by linarith) = inclH P (t + 1) t (by linarith) := by
  ext u k n
  rw [inclH_apply, inclH_apply, show (s - 2) - (s - 1) = t - (t + 1) by ring]

private lemma adjoint_kernel_lift_one (Q : Prof P) (δ s : ℝ) (u : Hd P)
    (hu : Q.Ladj_H δ s u = 0) :
    ∃ v : Hd P, inclH P (s + 1) s (by linarith) v = u ∧ Q.Ladj_H δ (s + 1) v = 0 := by
  let J := (inclH P (s + 1) s (by linarith)).restrictScalars ℝ
  have shape (a : ℝ) (x : Hd P) :
      Q.Ladj_H δ a x = (-(1/2 : ℝ)) • x + J (Q.Badj δ a x) := by
    simp only [Prof.Ladj_H, add_apply, smul_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars', J,
      incl_one_step a s]
  let v := (2 : ℝ) • Q.Badj δ s u
  have hj : J v = u := by
    rw [shape] at hu
    change J ((2 : ℝ) • Q.Badj δ s u) = _
    rw [map_smul]
    calc
      (2 : ℝ) • J (Q.Badj δ s u) = (2 : ℝ) • (-(1/2 : ℝ) • u + J (Q.Badj δ s u)) + u := by module
      _ = u := by rw [hu, smul_zero, zero_add]
  refine ⟨v, hj, ?_⟩
  rw [shape]
  have hB := Q.Badj_incl δ (s := s+1) (t := s) (by linarith) v
  change Q.Badj δ s (J v) = J (Q.Badj δ (s+1) v) at hB
  rw [hj] at hB
  rw [← hB]
  dsimp only [v]
  module

/-- A level-three adjoint kernel vector has a consistent representative at
every nonnegative integer gain in regularity. -/
theorem adjoint_kernel_lift_nat (δ r ψ : ℝ) (u : Hd P)
    (hu : (profRot δ r ψ).Ladj_H δ 3 u = 0) (n : ℕ) :
    ∃ v : Hd P, inclH P (3 + n) 3 (by linarith [Nat.cast_nonneg (α := ℝ) n]) v = u ∧
      (profRot δ r ψ).Ladj_H δ (3 + n) v = 0 := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero, add_zero]
    refine ⟨u, ?_, hu⟩
    ext k n
    simp [inclH_apply]
  | succ n ih =>
    obtain ⟨v, hv, hL⟩ := ih
    obtain ⟨w, hw, hL'⟩ := adjoint_kernel_lift_one _ _ _ v hL
    simp only [Nat.cast_succ, ← add_assoc]
    refine ⟨w, ?_, hL'⟩
    rw [← inclH_trans P (m := 3 + n) (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) n]), hw, hv]

end Kuramoto.T1
