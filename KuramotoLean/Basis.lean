module

public import KuramotoLean.BlockNoise
public import KuramotoLean.FourierBasis

/-!
# The normalised cos/sin family of the noise is a Hilbert basis of `Hd P`

The family `bas p` for `p = (k, n, b)` is `2/((n+1)√λᵏ) · cos((n+1)θ) e_k` (`b = false`) or
`2/((n+1)√λᵏ) · sin((n+1)θ) e_k` (`b = true`), with `e_k` the class-`k` component. Its
`funH P 1` embeddings are orthonormal in `Hd P` (`orthonormal_bas`) and their real span is dense
(`topCl_bas`), by the Fourier-coefficient computations of `MildEquation` (`fc_cos`, `fc_sin`,
`eq_zero_of_inner_funH`). The `ℕ`-indexed versions `stdBasis_hon`, `stdBasis_htot` have the shape
of `hon`, `htot` in `StochasticInputs`.
-/

@[expose] public section

noncomputable section

namespace Kuramoto

open Set MeasureTheory Real
open scoped ComplexConjugate

variable {P : Params}

/-- Index of the normalised cos/sin family: class `k`, mode `n` (frequency `n+1`), and
`false` for cosine, `true` for sine. -/
abbrev BIdx (P : Params) := Idx P.d × ℕ × Bool

/-- The unnormalised test function of index `p`: `tC` or `tS`. -/
def gBas (p : BIdx P) : Idx P.d → ℝ → ℝ := if p.2.2 then tS p.1 p.2.1 else tC p.1 p.2.1

/-- The normalisation constant `2 / ((n+1) √λᵏ)`. -/
def cBas (p : BIdx P) : ℝ := 2 / (freq p.2.1 * Real.sqrt (P.lam p.1))

/-- The normalised cos/sin family. -/
def bas (p : BIdx P) : Idx P.d → ℝ → ℝ := fun j θ => cBas p * gBas p j θ

lemma cBas_ne_zero (p : BIdx P) : cBas p ≠ 0 :=
  div_ne_zero two_ne_zero
    (mul_ne_zero (freq_pos _).ne' (Real.sqrt_pos.mpr (P.lam_pos _)).ne')

lemma smoothPer_gBas (p : BIdx P) : SmoothPer P (gBas p) := by
  obtain ⟨k, n, b⟩ := p
  cases b
  · exact smoothPer_tC k n
  · exact smoothPer_tS k n

lemma smoothPer_bas (p : BIdx P) : SmoothPer P (bas p) := fun j => (smoothPer_gBas p j).const_mul _

lemma funH_bas (p : BIdx P) :
    funH P 1 (bas p) (smoothPer_bas p) = (cBas p : ℂ) • funH P 1 (gBas p) (smoothPer_gBas p) :=
  funH_smul (smoothPer_gBas p) (cBas p) 1

lemma fc_gBas (p : BIdx P) (j : Idx P.d) (m : ℕ) :
    fc (gBas p j) ((m : ℤ) + 1) =
      if j = p.1 ∧ m = p.2.1 then (if p.2.2 then -Complex.I / 2 else 1 / 2) else 0 := by
  obtain ⟨k, n, b⟩ := p
  by_cases hj : j = k
  · subst hj
    cases b
    · have e : gBas (j, n, false) j = fun θ => Real.cos (freq n * θ) := by
        funext θ; simp [gBas, tC]
      rw [e, fc_cos]
      by_cases hm : m = n <;> simp [hm]
    · have e : gBas (j, n, true) j = fun θ => Real.sin (freq n * θ) := by
        funext θ; simp [gBas, tS]
      rw [e, fc_sin]
      by_cases hm : m = n <;> simp [hm]
  · have e : gBas (k, n, b) j = fun _ => 0 := by
      funext θ; cases b <;> simp [gBas, tC, tS, hj]
    rw [e, fc_zero]
    simp [hj]

lemma fc_bas (p : BIdx P) (j : Idx P.d) (m : ℕ) :
    fc (bas p j) ((m : ℤ) + 1) =
      if j = p.1 ∧ m = p.2.1 then (cBas p : ℂ) * (if p.2.2 then -Complex.I / 2 else 1 / 2)
      else 0 := by
  have e : bas p j = fun θ => cBas p * gBas p j θ := rfl
  rw [e, fc_const_mul, fc_gBas]
  split_ifs <;> simp

lemma coeff_funH_one {g : Idx P.d → ℝ → ℝ} (hg : SmoothPer P g) (k : Idx P.d) (n : ℕ) :
    Hd.coeff P (-1) (funH P 1 g hg) k n = ((freq n * freq n : ℝ) : ℂ) * fc (g k) ((n : ℤ) + 1) := by
  have hl : Real.sqrt (P.lam k) ≠ 0 := (Real.sqrt_pos.mpr (P.lam_pos k)).ne'
  have hlC : ((Real.sqrt (P.lam k) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl
  unfold Hd.coeff Kuramoto.coeff
  rw [funH_apply, neg_neg, Real.rpow_one]
  push_cast
  field_simp

lemma inner_funH_one_funH_one {g h : Idx P.d → ℝ → ℝ} (hg : SmoothPer P g) (hh : SmoothPer P h) :
    inner ℝ (funH P 1 g hg) (funH P 1 h hh) = ∑ k, P.lam k *
      ∑' n : ℕ, (conj (((freq n * freq n : ℝ) : ℂ) * fc (g k) ((n : ℤ) + 1)) *
        fc (h k) ((n : ℤ) + 1)).re := by
  rw [inner_funH]
  simp only [coeff_funH_one]

lemma inner_bas_eq (p q : BIdx P) :
    inner ℝ (funH P 1 (bas p) (smoothPer_bas p)) (funH P 1 (bas q) (smoothPer_bas q)) =
      P.lam p.1 * (conj (((freq p.2.1 * freq p.2.1 : ℝ) : ℂ) *
        ((cBas p : ℂ) * (if p.2.2 then -Complex.I / 2 else 1 / 2))) *
        (if p.1 = q.1 ∧ p.2.1 = q.2.1 then (cBas q : ℂ) * (if q.2.2 then -Complex.I / 2 else 1 / 2)
          else 0)).re := by
  rw [inner_funH_one_funH_one, Finset.sum_eq_single p.1
    (fun k _ hk => by simp [fc_bas, hk]) (fun h => absurd (Finset.mem_univ _) h)]
  congr 1
  rw [tsum_eq_single p.2.1 (fun n hn => by simp [fc_bas, hn])]
  simp [fc_bas]

/-- The normalisation: `c · (M · s) = 2` with `c = cBas`, `M = freq n`, `s = √λᵏ`. -/
lemma cBas_mul (p : BIdx P) : cBas p * (freq p.2.1 * Real.sqrt (P.lam p.1)) = 2 := by
  unfold cBas
  have hM : freq p.2.1 ≠ 0 := (freq_pos _).ne'
  have hsn : Real.sqrt (P.lam p.1) ≠ 0 := (Real.sqrt_pos.mpr (P.lam_pos _)).ne'
  field_simp

lemma sq_sqrt_lam (k : Idx P.d) : Real.sqrt (P.lam k) * Real.sqrt (P.lam k) = P.lam k :=
  Real.mul_self_sqrt (P.lam_pos k).le

lemma diag_cos (k : Idx P.d) (n : ℕ) :
    P.lam k * (conj (((freq n * freq n : ℝ) : ℂ) * ((cBas (k, n, false) : ℂ) * (1 / 2))) *
      ((cBas (k, n, false) : ℂ) * (1 / 2))).re = 1 := by
  have h := cBas_mul (k, n, false)
  have hs := sq_sqrt_lam k
  simp only at h
  generalize cBas (k, n, false) = c at *
  generalize freq n = M at *
  generalize Real.sqrt (P.lam k) = s at *
  rw [← hs]
  simp [Complex.mul_re, Complex.mul_im]
  have h2 : (c * (M * s)) * (c * (M * s)) = 4 := by rw [h]; norm_num
  linear_combination (1 / 4 : ℝ) * h2

lemma diag_sin (k : Idx P.d) (n : ℕ) :
    P.lam k * (conj (((freq n * freq n : ℝ) : ℂ) * ((cBas (k, n, true) : ℂ) * (-Complex.I / 2))) *
      ((cBas (k, n, true) : ℂ) * (-Complex.I / 2))).re = 1 := by
  have h := cBas_mul (k, n, true)
  have hs := sq_sqrt_lam k
  simp only at h
  generalize cBas (k, n, true) = c at *
  generalize freq n = M at *
  generalize Real.sqrt (P.lam k) = s at *
  rw [← hs]
  simp [Complex.mul_re, Complex.mul_im, Complex.conj_ofNat]
  have h2 : (c * (M * s)) * (c * (M * s)) = 4 := by rw [h]; norm_num
  linear_combination (1 / 4 : ℝ) * h2

/-- Inner products of the normalised family in `Hd P` (level `1`). -/
lemma inner_bas_orth (p q : BIdx P) :
    inner ℝ (funH P 1 (bas p) (smoothPer_bas p)) (funH P 1 (bas q) (smoothPer_bas q)) =
      if p = q then 1 else 0 := by
  obtain ⟨k, n, b⟩ := p
  obtain ⟨k', n', b'⟩ := q
  rw [inner_bas_eq]
  by_cases hkk : k = k' ∧ n = n'
  · obtain ⟨rfl, rfl⟩ := hkk
    cases b <;> cases b'
    · simpa using diag_cos k n
    · simp [Complex.mul_re, Complex.mul_im, Complex.conj_ofNat]
    · simp [Complex.mul_re, Complex.mul_im, Complex.conj_ofNat]
    · simpa using diag_sin k n
  · have hne : (k, n, b) ≠ (k', n', b') := fun h => hkk (by
      simp only [Prod.mk.injEq] at h; exact ⟨h.1, h.2.1⟩)
    simp [hne, hkk]

theorem orthonormal_bas : Orthonormal ℝ (fun p : BIdx P => funH P 1 (bas p) (smoothPer_bas p)) := by
  rw [orthonormal_iff_ite]
  intro p q
  exact inner_bas_orth p q

lemma inner_real_smul_Hd (u x : Hd P) (c : ℝ) : inner ℝ u ((c : ℂ) • x) = c * inner ℝ u x := by
  rw [inner_Hd_real_eq, inner_Hd_real_eq, inner_smul_right, Complex.re_ofReal_mul]

/-- The span of the family detects `0`: an element orthogonal to all of it vanishes. -/
lemma eq_zero_of_bas {u : Hd P}
    (hu : ∀ p : BIdx P, inner ℝ u (funH P 1 (bas p) (smoothPer_bas p)) = 0) : u = 0 := by
  refine eq_zero_of_inner_funH (fun k n => ?_) (fun k n => ?_)
  · have h := hu (k, n, false)
    rw [funH_bas, inner_real_smul_Hd] at h
    exact (mul_eq_zero.mp h).resolve_left (cBas_ne_zero _)
  · have h := hu (k, n, true)
    rw [funH_bas, inner_real_smul_Hd] at h
    exact (mul_eq_zero.mp h).resolve_left (cBas_ne_zero _)

/-- **Density**: the real span of the normalised family is dense in `Hd P`. -/
theorem topCl_bas : ⊤ ≤ (Submodule.span ℝ
    (Set.range fun p : BIdx P => funH P 1 (bas p) (smoothPer_bas p))).topologicalClosure := by
  set K := Submodule.span ℝ (Set.range fun p : BIdx P => funH P 1 (bas p) (smoothPer_bas p))
    with hK
  have hperp : Kᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro u hu
    rw [Submodule.mem_orthogonal] at hu
    apply eq_zero_of_bas
    intro p
    rw [inner_eq_zero_symm]
    exact hu _ (Submodule.subset_span ⟨p, rfl⟩)
  rw [← Submodule.orthogonal_orthogonal_eq_closure, hperp, Submodule.bot_orthogonal_eq_top]

/-- A bijection `ℕ ≃ BIdx P`, to index the family by `ℕ` as in `StochasticInputs`. -/
def bIdxEquiv : ℕ ≃ BIdx P := by
  haveI : Encodable (BIdx P) := Encodable.ofCountable _
  haveI : Infinite (BIdx P) :=
    Infinite.of_injective (fun n : ℕ => ((⟨0, by simp⟩ : Idx P.d), n, false))
      (fun a b h => by simpa using congrArg (fun x => x.2.1) h)
  haveI : Denumerable (BIdx P) := Denumerable.ofEncodableOfInfinite _
  exact (Denumerable.eqv (BIdx P)).symm

/-- The normalised cos/sin family indexed by `ℕ`. -/
def stdBasis (l : ℕ) : Idx P.d → ℝ → ℝ := bas (bIdxEquiv l)

lemma stdBasis_smooth (l : ℕ) : SmoothPer P (stdBasis l) := smoothPer_bas _

/-- The `hon`-shape: the `ℕ`-indexed normalised cos/sin family is `funH P 1`-orthonormal. -/
theorem stdBasis_hon :
    Orthonormal ℝ (fun l => funH P 1 (stdBasis l) (stdBasis_smooth l)) :=
  orthonormal_bas.comp _ (bIdxEquiv (P := P)).injective

/-- The `htot`-shape: the real span of the `ℕ`-indexed family is dense. -/
theorem stdBasis_htot : ⊤ ≤ (Submodule.span ℝ
    (Set.range fun l => funH P 1 (stdBasis l) (stdBasis_smooth l))).topologicalClosure := by
  have hr : Set.range (fun l => funH P 1 (stdBasis l) (stdBasis_smooth l)) =
      Set.range (fun p : BIdx P => funH P 1 (bas p) (smoothPer_bas p)) :=
by
    ext x
    constructor
    · rintro ⟨l, rfl⟩
      exact ⟨bIdxEquiv l, rfl⟩
    · rintro ⟨p, rfl⟩
      exact ⟨(bIdxEquiv (P := P)).symm p, by simp [stdBasis]⟩
  rw [hr]
  exact topCl_bas

end Kuramoto
