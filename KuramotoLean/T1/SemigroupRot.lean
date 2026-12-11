module

public import KuramotoLean.T1.SemigroupFields

/-!
# Rotation covariance of `B`, `B*` and `T_rot` (T1-3)

`R_ψ B_{q} u = B_{q_ψ} R_ψ u` for the rotated profile `q_ψ = profRot δ r ψ`.
-/

@[expose] public section

noncomputable section

namespace Kuramoto
namespace T1

open Real Set Filter Topology MeasureTheory intervalIntegral
open scoped ComplexConjugate

variable {P : Params}

lemma eN_nat_add (m : ℤ) (ψ : ℝ) : eN (m + 1) ψ = eN m ψ * eN 1 ψ := by
  unfold eN; rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma eN_zero_ang (m : ℤ) : eN m 0 = 1 := by simp [eN]

lemma eN_conj_mul (ψ : ℝ) : eN 1 ψ * conj (eN 1 ψ) = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_eN]; simp

lemma ee_eq (ψ : ℝ) (n : ℕ) :
    Complex.exp (((-(freq n * ψ) : ℝ) : ℂ) * Complex.I) = eN ((n : ℤ) + 1) ψ := by
  unfold eN
  rw [cast_idx_c]
  congr 1; push_cast; ring

lemma coeff_rotH (τ ψ : ℝ) (u : Hd P) (k : Idx P.d) (n : ℕ) :
    Hd.coeff P τ (rotH P ψ u) k n = eN ((n : ℤ) + 1) ψ * Hd.coeff P τ u k n := by
  rw [coeff_eq, coeff_eq, rotH_apply', ee_eq]; ring

lemma Mfun_rotH (σ ψ : ℝ) (u : Hd P) : Mfun σ (rotH P ψ u) = eN 1 ψ * Mfun σ u := by
  unfold Mfun
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coeff_rotH]; simp; ring

lemma qc_profRot (δ r ψ : ℝ) (k : Idx P.d) (l : ℤ) :
    (profRot (P := P) δ r ψ).qc k l = eN l ψ * (profRot (P := P) δ r 0).qc k l := by
  have hq := smoothPer_qvec (P := P) δ (2 * P.K * r) k
  have h1 : (profRot (P := P) δ r ψ).qc k l = fc (fun t => qvec P δ (2 * P.K * r) k (t - ψ)) l := rfl
  have h0 : (profRot (P := P) δ r 0).qc k l = fc (fun t => qvec P δ (2 * P.K * r) k (t - 0)) l := rfl
  rw [h1, h0, fc_rot hq, fc_rot hq, eN_zero_ang, one_mul]

lemma Mq_profRot (δ r ψ : ℝ) :
    (profRot (P := P) δ r ψ).Mq = eN 1 ψ * (profRot (P := P) δ r 0).Mq := by
  unfold Prof.Mq
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [qc_profRot]; ring

lemma g1_profRot (δ r ψ : ℝ) :
    (profRot (P := P) δ r ψ).g1 = eN 1 ψ * (profRot (P := P) δ r 0).g1 := by
  unfold Prof.g1; rw [Mq_profRot]; ring

lemma gm1_profRot (δ r ψ : ℝ) :
    (profRot (P := P) δ r ψ).gm1 = conj (eN 1 ψ) * (profRot (P := P) δ r 0).gm1 := by
  unfold Prof.gm1; rw [Mq_profRot, map_mul]; ring

/-- **Rotation covariance of `B`**: `B_{q_ψ} R_ψ = R_ψ B_{q_0}`. -/
theorem Bop_rot (δ r ψ σ : ℝ) (u : Hd P) :
    (profRot (P := P) δ r ψ).Bop δ σ (rotH P ψ u) = rotH P ψ ((profRot (P := P) δ r 0).Bop δ σ u) := by
  refine Hd_ext_coeff (τ := σ - 1) fun k n => ?_
  rw [coeff_rotH, Prof.coeff_Bop, Prof.coeff_Bop, Mfun_rotH, qc_profRot δ r ψ k (n : ℤ),
    qc_profRot δ r ψ k ((n : ℤ) + 2), g1_profRot, gm1_profRot]
  simp only [coeff_rotH, map_mul]
  have hcc := eN_conj_mul ψ
  have e1 : eN ((n : ℤ) + 1) ψ = eN (n : ℤ) ψ * eN 1 ψ := eN_nat_add _ _
  have e2 : eN ((n : ℤ) + 2) ψ = eN (n : ℤ) ψ * eN 1 ψ * eN 1 ψ := by
    rw [show (n : ℤ) + 2 = ((n : ℤ) + 1) + 1 by ring, eN_nat_add, e1]
  have e3 : eN (((n + 1 : ℕ) : ℤ) + 1) ψ = eN (n : ℤ) ψ * eN 1 ψ * eN 1 ψ := by
    rw [← e2]; congr 1
  by_cases hn : n = 0
  · simp only [if_pos hn, mul_zero]
    rw [e1, e2, e3]
    linear_combination (-Complex.I * (freq n : ℂ) *
      ((profRot (P := P) δ r 0).gm1 * Hd.coeff P σ u k (n + 1) * eN (n : ℤ) ψ * eN 1 ψ
        - Complex.I * (Prof.κ P : ℂ) * conj (Mfun σ u) * (profRot (P := P) δ r 0).qc k ((n : ℤ) + 2) *
          eN (n : ℤ) ψ * eN 1 ψ)) * hcc
  · simp only [if_neg hn]
    have e4 : eN (((n - 1 : ℕ) : ℤ) + 1) ψ = eN (n : ℤ) ψ := by
      congr 1; omega
    rw [e4, e1, e2, e3]
    linear_combination (-Complex.I * (freq n : ℂ) *
      ((profRot (P := P) δ r 0).gm1 * Hd.coeff P σ u k (n + 1) * eN (n : ℤ) ψ * eN 1 ψ
        - Complex.I * (Prof.κ P : ℂ) * conj (Mfun σ u) * (profRot (P := P) δ r 0).qc k ((n : ℤ) + 2) *
          eN (n : ℤ) ψ * eN 1 ψ)) * hcc


/-- **`T_rot`**: `S_ψ(t) R_ψ = R_ψ S_0(t)`. -/
theorem Tq_rot (δ r ψ s τ : ℝ) :
    (Tq (P := P) δ r ψ s τ).comp ((rotH P ψ).restrictScalars ℝ) =
      ((rotH P ψ).restrictScalars ℝ).comp (Tq δ r 0 s τ) := by
  ext x : 1
  rcases le_or_gt 0 τ with hτ | hτ
  · exact (semi_intertwine _ _ ((rotH P ψ).restrictScalars ℝ) _
      (fun u k n => rotH_apply' ψ u k n)
      (by ext u : 1; exact (Bop_rot δ r ψ s u).symm) hτ x).symm
  · have e1 : Tq (P := P) δ r ψ s τ = Tq δ r ψ s 0 := Tmap_of_nonpos _ hτ.le
    have e2 : Tq (P := P) δ r 0 s τ = Tq δ r 0 s 0 := Tmap_of_nonpos _ hτ.le
    simp [e1, e2, Tq_zero]

end T1
end Kuramoto
