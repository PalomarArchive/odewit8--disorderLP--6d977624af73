module

public import KuramotoLean.T1.PerturbContinuation
public import KuramotoLean.T1.PerturbSmooth

/-! # T1-6: the normalized left mode and its Lipschitz bound at zero disorder -/

@[expose] public section

noncomputable section

open Real MeasureTheory intervalIntegral

namespace Kuramoto.T1

variable {P : Params}

private lemma pair_sub_one_bound (w v d e : Hd P) {a b x : ℝ} (ha : 0 ≤ a)
    (hx : 0 ≤ x) (hx1 : x ≤ 1) (hb : 0 ≤ b)
    (hw : ‖w-v‖ ≤ a*x) (hd : ‖d-e‖ ≤ b*x) (he : inner ℝ v e = 1) :
    |inner ℝ w d - 1| ≤ (a * (‖e‖ + b) + ‖v‖ * b) * x := by
  have hn : ‖d‖ ≤ ‖e‖ + b := by
    have := norm_add_le (d-e) e
    rw [sub_add_cancel] at this
    linarith [mul_le_mul_of_nonneg_left hx1 hb]
  have hsum : inner ℝ w d - 1 = inner ℝ (w-v) d + inner ℝ v (d-e) := by
    rw [inner_sub_left, inner_sub_right, he]; ring
  rw [hsum]
  calc
    _ ≤ _ := abs_add_le _ _
    _ ≤ ‖w-v‖ * ‖d‖ + ‖v‖ * ‖d-e‖ :=
      add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
    _ ≤ (a*x)*(‖e‖+b) + ‖v‖ * (b*x) :=
      add_le_add (mul_le_mul hw hn (norm_nonneg _) (mul_nonneg ha hx))
        (mul_le_mul_of_nonneg_left hd (norm_nonneg _))
    _ = _ := by ring

private lemma normalized_sub_bound (w v : Hd P) {s L a x : ℝ} (hs : 1/2 ≤ s)
    (hL : |s-1| ≤ L*x) (hw : ‖w-v‖ ≤ a*x) :
    ‖s⁻¹ • w - v‖ ≤ (2*a + 2*L*‖v‖)*x := by
  have hs0 : 0 < s := by linarith
  have hi : s⁻¹ ≤ 2 := (inv_le_comm₀ hs0 (by norm_num)).2 (by simpa using hs)
  have he : s⁻¹ - 1 = (1-s)/s := by field_simp
  have hh : |s⁻¹ - 1| ≤ 2*(L*x) := by
    rw [he, abs_div, abs_of_pos hs0, abs_sub_comm, div_eq_mul_inv]
    calc
      _ ≤ (L*x)*2 := mul_le_mul hL hi (inv_nonneg.mpr hs0.le) ((abs_nonneg _).trans hL)
      _ = _ := by ring
  have hd : s⁻¹ • w - v = s⁻¹ • (w-v) + (s⁻¹-1) • v := by
    rw [smul_sub, sub_smul, one_smul]; abel
  rw [hd]
  calc
    _ ≤ _ := norm_add_le _ _
    _ = s⁻¹ * ‖w-v‖ + |s⁻¹-1| * ‖v‖ := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hs0.le)]
    _ ≤ 2*(a*x) + (2*(L*x))*‖v‖ :=
      add_le_add (mul_le_mul hi hw (norm_nonneg _) (by norm_num))
        (mul_le_mul_of_nonneg_right hh (norm_nonneg _))
    _ = _ := by ring

private lemma package_mode {δ r : ℝ} {g : Idx P.d → ℝ → ℝ} (hg : SmoothPer P g)
    (hker : ∃ c : Idx P.d → ℝ, ∀ k θ, Ladj P δ (qvec P δ (2*P.K*r)) g k θ = c k)
    (v : Hd P) {s L a x : ℝ}
    (hpair : s = inner ℝ (funH P 1 g hg) (funH P (-1) (dqfun P δ r) (smoothPer_dqvec δ _)))
    (hs : 1/2 ≤ s) (hL : |s-1| ≤ L*x) (hw : ‖funH P 1 g hg - v‖ ≤ a*x) :
    ∃ V : V0Data P δ r, ‖V.prof.v0 1 - v‖ ≤ (2*a+2*L*‖v‖)*x := by
  have hm (k) : ∫ t in (0:ℝ)..(2*π), dqfun P δ r k t = 0 :=
    (smoothPer_qvec (P := P) δ (2*P.K*r) k).integral_deriv
  have hp := inner_funH_funH_lvl (P := P) (-1) hg (b := dqfun P δ r) (smoothPer_dqvec δ _) hm
  norm_num only [neg_neg] at hp
  rw [← hpair] at hp
  have hs0 : 0 < s := by linarith
  let V : V0Data P δ r := ⟨g, hg, hker, by rw [← hp]; positivity⟩
  have hpV : V.pairing = 4*π*s := hp.symm
  have hv : V.prof.v0 1 = s⁻¹ • funH P 1 g hg := by
    change funH P 1 (fun k θ => (4 * π / V.pairing) * g k θ) _ = _
    rw [funH_smul hg, Complex.coe_smul, hpV]
    congr 1
    field_simp
  exact ⟨V, by rw [hv]; exact normalized_sub_bound _ _ hs hL hw⟩

private lemma package_branch (P : Params) (hK : 1 < P.K)
    {ρ a : ℝ} (hρ : 0 < ρ) (ha : 0 < a)
    (hweak : ∀ δ : ℝ, |δ| < ρ →
      let B := stBranch P hK
      ∃ (g : Idx P.d → ℝ → ℝ) (hg : SmoothPer P g),
        (∃ c : Idx P.d → ℝ, ∀ k θ,
          Ladj P δ (qvec P δ (2*P.K*B.rδ δ)) g k θ = c k) ∧
        ‖funH P 1 g hg - (SpecEnergy.v0Data_zero P hK).prof.v0 1‖ ≤ a*|δ|) :
    let B := stBranch P hK
    ∃ η > (0:ℝ), ∃ C > (0:ℝ), ∀ δ : ℝ, |δ| < η →
      ∃ V : V0Data P δ (B.rδ δ),
        ‖V.prof.v0 1 - (SpecEnergy.v0Data_zero P hK).prof.v0 1‖ ≤ C*|δ| := by
  let B := stBranch P hK
  let D := (SpecEnergy.v0Data_zero P hK).prof
  let e := D.dq (-1)
  let v := D.v0 1
  obtain ⟨ηd, hηd, b, hb, hd⟩ := dqfun_perturbation_stBranch P hK
  let L := a*(‖e‖+b) + ‖v‖*b
  have hL : 0 ≤ L := by dsimp [L]; positivity
  let η := min (min ρ ηd) (min 1 (1/(2*(L+1))))
  have hη : 0 < η := lt_min (lt_min hρ hηd) (lt_min one_pos (by positivity))
  let C := 2*a + 2*L*‖v‖
  refine ⟨η, hη, C, by dsimp [C]; positivity, fun δ hδ => ?_⟩
  have hab := lt_min_iff.mp hδ
  obtain ⟨hρδ, hdδ⟩ := lt_min_iff.mp hab.1
  obtain ⟨h1, hsmall⟩ := lt_min_iff.mp hab.2
  obtain ⟨g, hg, hker, hw⟩ := hweak δ hρδ
  let d := funH P (-1) (dqfun P δ (B.rδ δ)) (smoothPer_dqvec δ _)
  let w := funH P 1 g hg
  let s := inner ℝ w d
  have h0 : inner ℝ v e = 1 := by
    have H := D.pdq (-1) le_rfl
    rwa [neg_neg, re_inner_Hd] at H
  have hpair : |s-1| ≤ L*|δ| :=
    pair_sub_one_bound w v d e ha.le (abs_nonneg _) h1.le hb.le hw (hd δ hdδ) h0
  have hs : 1/2 ≤ s := by
    have hsmall' := (lt_div_iff₀ (show 0 < 2*(L+1) by positivity)).mp hsmall
    nlinarith only [hsmall', neg_le_abs (s-1), hpair, abs_nonneg δ]
  exact package_mode hg hker v rfl hs hpair hw

/-- The synchronized branch has a normalized smooth left neutral mode within
order `|δ|` of its explicit zero-disorder value in H¹. -/
theorem leftMode_stBranch (P : Params) (hK : 1 < P.K) :
    let B := stBranch P hK
    ∃ η > (0:ℝ), ∃ C > (0:ℝ), ∀ δ : ℝ, |δ| < η →
      ∃ V : V0Data P δ (B.rδ δ),
        ‖V.prof.v0 1 - (SpecEnergy.v0Data_zero P hK).prof.v0 1‖ ≤ C*|δ| := by
  let B := stBranch P hK
  obtain ⟨ρ, hρ, a, ha, hw⟩ := weakLeftMode_stBranch P hK
  apply package_branch P hK hρ ha
  intro δ hδ
  obtain ⟨w, hker, hdist⟩ := hw δ hδ
  obtain ⟨g, hg, h3, hgker⟩ := smooth_adjoint_kernel P δ (B.rδ δ) w hker
  refine ⟨g, hg, hgker, ?_⟩
  rw [← h3, funH_incl hg] at hdist
  exact hdist

/-- A single choice of smooth left modes on a branch interval, with the
zero-disorder comparison in the exact form used by `LinearTheory.v0_lip`. -/
theorem leftMode_family_stBranch (P : Params) (hK : 1 < P.K) :
    let B := stBranch P hK
    ∃ (η : ℝ) (hη : 0 < η), η ≤ B.δ₀ ∧ ∃ C > (0:ℝ),
      ∃ V : ∀ (δ : ℝ), |δ| < η → V0Data P δ (B.rδ δ),
        ∀ δ hδ, ‖(V δ hδ).prof.v0 1 - (V 0 (by simpa using hη)).prof.v0 1‖ ≤ C*|δ| := by
  let B := stBranch P hK
  obtain ⟨ρ,hρ,C,hC,h⟩ := leftMode_stBranch P hK
  let η := min ρ B.δ₀
  have hη : 0 < η := lt_min hρ (stBranch_spec P hK).1
  have hw (δ : ℝ) (hδ : |δ| < η) := h δ (lt_of_lt_of_le hδ (min_le_left _ _))
  choose V hV using hw
  refine ⟨η, hη, min_le_right _ _, C, hC, V, fun δ hδ => ?_⟩
  have h0 := hV 0 (by simpa using hη)
  simp only [abs_zero, mul_zero, norm_le_zero_iff, sub_eq_zero] at h0
  rw [h0]
  exact hV δ hδ

end Kuramoto.T1
