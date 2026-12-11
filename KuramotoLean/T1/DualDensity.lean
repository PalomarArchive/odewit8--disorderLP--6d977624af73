module

public import KuramotoLean.T1.Consistency
public import KuramotoLean.Basis

/-!
# Density of the smooth test functions at every level; `duality_smooth` on all of `Hd` (T1-3)
-/

@[expose] public section

noncomputable section

namespace Kuramoto
namespace T1

open Real Set MeasureTheory intervalIntegral

variable {P : Params}

lemma gBas_mean (p : BIdx P) (k : Idx P.d) : ∫ θ in (0 : ℝ)..(2 * π), gBas p k θ = 0 := by
  obtain ⟨k₀, n, b⟩ := p
  have hc : freq n ≠ 0 := (freq_pos n).ne'
  cases b <;> by_cases hk : k = k₀ <;> simp [gBas, tC, tS, hk]
  · rw [intervalIntegral.integral_comp_mul_left (fun x => Real.cos x) hc, integral_cos]
    have : Real.sin (freq n * (2 * π)) = 0 := by
      have := Real.sin_nat_mul_pi (2 * (n + 1))
      rw [show freq n * (2 * π) = ((2 * (n + 1) : ℕ) : ℝ) * π by simp [freq]; ring]; exact this
    simp [this]
  · rw [intervalIntegral.integral_comp_mul_left (fun x => Real.sin x) hc, integral_sin]
    have : Real.cos (freq n * (2 * π)) = 1 := by
      have := Real.cos_nat_mul_two_pi (n + 1)
      rw [show freq n * (2 * π) = ((n + 1 : ℕ) : ℝ) * (2 * π) by simp [freq]]; exact this
    simp [this]


/-- Single-mode test functions rescale between levels. -/
lemma funH_gBas_scale (σ : ℝ) (p : BIdx P) :
    funH P σ (gBas p) (smoothPer_gBas p) =
      (((freq p.2.1) ^ (σ - 1) : ℝ) : ℂ) • funH P 1 (gBas p) (smoothPer_gBas p) := by
  obtain ⟨k₀, n₀, b⟩ := p
  ext k n
  rw [funH_apply (smoothPer_gBas _), PiLp.smul_apply, lp.coeFn_smul, Pi.smul_apply,
    funH_apply (smoothPer_gBas _), fc_gBas]
  by_cases h : k = k₀ ∧ n = n₀
  · obtain ⟨hk, hn⟩ := h
    subst hn; subst hk
    have : freq n ^ σ = freq n ^ (σ - 1) * freq n ^ (1 : ℝ) := by
      rw [← Real.rpow_add (freq_pos n)]; ring_nf
    simp only [and_self, ite_true, smul_eq_mul]
    rw [this]; push_cast; ring
  · simp [h]

/-- The real span of the level-`σ` test functions is dense in `Hd P`. -/
theorem dense_funH_gBas (σ : ℝ) :
    Dense (Submodule.span ℝ (Set.range fun p : BIdx P =>
      funH P σ (gBas p) (smoothPer_gBas p)) : Set (Hd P)) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, eq_top_iff]
  refine (topCl_bas (P := P)).trans (Submodule.topologicalClosure_mono ?_)
  rw [Submodule.span_le]
  rintro _ ⟨p, rfl⟩
  show funH P 1 (bas p) (smoothPer_bas p) ∈ _
  rw [funH_bas, Complex.coe_smul]
  have h1 : funH P 1 (gBas p) (smoothPer_gBas p) =
      (((freq p.2.1 ^ (1 - σ) : ℝ)) : ℂ) • funH P σ (gBas p) (smoothPer_gBas p) := by
    rw [funH_gBas_scale σ, smul_smul, ← Complex.ofReal_mul, ← Real.rpow_add (freq_pos _)]
    simp
  have h0 : funH P 1 (gBas p) (smoothPer_gBas p) ∈ Submodule.span ℝ (Set.range fun p : BIdx P =>
      funH P σ (gBas p) (smoothPer_gBas p)) := by
    rw [h1, Complex.coe_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)
  exact Submodule.smul_mem _ _ h0


/-- Two continuous real functionals agreeing on the level-`σ` test functions are equal. -/
theorem clm_ext_gBas (σ : ℝ) {ℓ₁ ℓ₂ : Hd P →L[ℝ] ℝ}
    (h : ∀ p : BIdx P, ℓ₁ (funH P σ (gBas p) (smoothPer_gBas p)) =
      ℓ₂ (funH P σ (gBas p) (smoothPer_gBas p))) : ℓ₁ = ℓ₂ :=
  ContinuousLinearMap.ext_on (dense_funH_gBas σ) (by rintro _ ⟨p, rfl⟩; exact h p)

/-- **`duality_smooth` on all of `Hd`**: `⟨L u, φ⟩ = ⟨u, L* φ⟩` for every `u` (level `σ`) and
`φ` (level `2 - σ`), by density of the smooth test functions and continuity of both sides. -/
theorem duality_Hd {qv : Idx P.d → ℝ → ℝ} (hq : SmoothPer P qv) (δ σ : ℝ) (u φ : Hd P) :
    inner ℝ ((Prof.ofSmooth hq).Lop_H δ σ u) φ = inner ℝ u ((Prof.ofSmooth hq).Ladj_H δ (2 - σ) φ) := by
  set Q := Prof.ofSmooth hq
  -- step 1: φ a test function, u arbitrary
  have step1 : ∀ p' : BIdx P, ∀ u : Hd P,
      inner ℝ (Q.Lop_H δ σ u) (funH P (2 - σ) (gBas p') (smoothPer_gBas p')) =
        inner ℝ u (Q.Ladj_H δ (2 - σ) (funH P (2 - σ) (gBas p') (smoothPer_gBas p'))) := by
    intro p' u
    have := clm_ext_gBas σ (P := P)
      (ℓ₁ := (innerSL ℝ (funH P (2 - σ) (gBas p') (smoothPer_gBas p'))).comp (Q.Lop_H δ σ))
      (ℓ₂ := (innerSL ℝ (Q.Ladj_H δ (2 - σ) (funH P (2 - σ) (gBas p') (smoothPer_gBas p')))))
      (fun p => by
        simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply]
        have d := duality_smooth hq (smoothPer_gBas p) (smoothPer_gBas p') (gBas_mean p) (gBas_mean p') δ σ
        linarith [real_inner_comm (Q.Lop_H δ σ (funH P σ (gBas p) (smoothPer_gBas p)))
          (funH P (2 - σ) (gBas p') (smoothPer_gBas p')),
          real_inner_comm (funH P σ (gBas p) (smoothPer_gBas p))
          (Q.Ladj_H δ (2 - σ) (funH P (2 - σ) (gBas p') (smoothPer_gBas p')))])
    have h := congrArg (fun ℓ => ℓ u) this
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply] at h
    linarith [real_inner_comm (Q.Lop_H δ σ u) (funH P (2 - σ) (gBas p') (smoothPer_gBas p')),
      real_inner_comm u (Q.Ladj_H δ (2 - σ) (funH P (2 - σ) (gBas p') (smoothPer_gBas p')))]
  have := clm_ext_gBas (2 - σ) (P := P)
    (ℓ₁ := (innerSL ℝ (Q.Lop_H δ σ u)))
    (ℓ₂ := (innerSL ℝ u).comp (Q.Ladj_H δ (2 - σ)))
    (fun p' => by
      simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply]
      exact step1 p' u)
  have h := congrArg (fun ℓ => ℓ φ) this
  simpa using h

end T1
end Kuramoto
