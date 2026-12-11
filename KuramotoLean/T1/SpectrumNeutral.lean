module

public import KuramotoLean.T1.SpectrumEnergyForm

/-! # T1-4: the translation mode and its BGP-orthogonal complement -/

@[expose] public section

noncomputable section

open Real MeasureTheory intervalIntegral

namespace Kuramoto.SpecEnergy

/-- The infinitesimal translation of the zero-disorder profile, read at level `s`. -/
def neutralMode (P : Params) (r s : ℝ) : Hd P :=
  funH P s (dqfun P 0 r) (smoothPer_dqvec 0 _)

lemma neutralMode_incl (P : Params) (r s t : ℝ) (h : t ≤ s) :
    inclH P s t h (neutralMode P r s) = neutralMode P r t := funH_incl _ _ _ _

lemma Lop_H_neutralMode (P : Params) {r : ℝ} (hr : momC P (qv0 P r) = r) (s : ℝ) :
    (T1.Prof.ofSmooth (smoothPer_qvec (P := P) 0 (2 * P.K * r))).Lop_H 0 s
      (neutralMode P r s) = 0 := by
  have hm (k) : ∫ θ in (0 : ℝ)..(2 * π), dqfun P 0 r k θ = 0 :=
    (smoothPer_qvec (P := P) 0 (2 * P.K * r) k).integral_deriv
  refine (T1.Lop_H_funH (smoothPer_qvec (P := P) 0 (2 * P.K * r))
    (u := dqfun P 0 r) (smoothPer_dqvec 0 _) hm 0 s).trans ?_
  have he : Lop P 0 (qv0 P r) (dqfun P 0 r) = fun _ _ => 0 :=
    funext fun k => funext (Lop_deriv_q P 0 r hr k)
  exact (funH_congr (P := P) (s - 2) he _ (fun _ => SPer.zero)).trans
    (funH_zero _ (fun _ => SPer.zero))

lemma neutralMode_ne_zero (P : Params) {r : ℝ} (hr : momC P (qv0 P r) = r)
    (hr0 : r ≠ 0) (s : ℝ) : neutralMode P r s ≠ 0 := by
  intro hz
  have hd := inner_funH_funH_lvl (P := P) s
    (a := fun _ => sin) (b := dqfun P 0 r) (fun _ => SpecKer.sper_sin)
    (smoothPer_dqvec 0 _) (fun k => (smoothPer_qvec (P := P) 0 _ k).integral_deriv)
  change 4 * π * inner ℝ _ (neutralMode P r s) = _ at hd
  rw [hz, inner_zero_right, mul_zero] at hd
  unfold dqfun at hd
  have h1 (k) : ContDiff ℝ 1 (qvec P 0 (2 * P.K * r) k) := q_contDiff _ _ _ 1
  have hp (k) : Per (qvec P 0 (2 * P.K * r) k) := q_periodic _ _ _
  simp_rw [int_sin_deriv (h1 _) (hp _), mul_neg,
    Finset.sum_neg_distrib] at hd
  change 0 = -momC P (qv0 P r) at hd
  rw [hr] at hd
  exact hr0 (by linarith)

lemma formBGP_neutralMode_pos (P : Params) {r : ℝ} (hr : momC P (qv0 P r) = r)
    (hr0 : r ≠ 0) (s : ℝ) :
    0 < formBGP P.K r (neutralMode P r s) (neutralMode P r s) := by
  apply lt_of_lt_of_le _ (formBGP_equiv P.K r _).1
  have hn := norm_pos_iff.mpr (neutralMode_ne_zero P hr hr0 s)
  positivity [Zvm_pos (2 * P.K * r)]

/-- Remove the BGP-orthogonal projection onto the translation mode at level minus one. -/
def transverse (P : Params) (r : ℝ) (x : Hd P) : Hd P :=
  let e := neutralMode P r (-1)
  x - (formBGP P.K r x e / formBGP P.K r e e) • e

lemma continuous_transverse (P : Params) (r : ℝ) : Continuous (transverse P r) := by
  let e := neutralMode P r (-1)
  change Continuous (fun x : Hd P => x - (formBGPCLM P.K r x e / formBGP P.K r e e) • e)
  fun_prop

lemma formBGP_transverse_eq_zero (P : Params) (r : ℝ) (x : Hd P) :
    formBGP P.K r (transverse P r x) (neutralMode P r (-1)) = 0 := by
  let e := neutralMode P r (-1)
  let B := formBGPBilin (P := P) P.K r
  change B (x - (B x e / B e e) • e) e = 0
  by_cases he : e = 0
  · simp [he]
  have hpos : 0 < B e e := by
    refine lt_of_lt_of_le ?_ (formBGP_equiv P.K r e).1
    have := norm_pos_iff.mpr he
    positivity [Zvm_pos (2 * P.K * r)]
  simp [map_sub, map_smul, div_mul_cancel₀ _ hpos.ne']

/-- The orthogonal projection minimizes energy among all choices of neutral coefficient. -/
lemma formBGP_transverse_le (P : Params) (r : ℝ) (x : Hd P) (c : ℝ) :
    let e := neutralMode P r (-1)
    formBGP P.K r (transverse P r x) (transverse P r x) ≤
      formBGP P.K r (x - c • e) (x - c • e) := by
  let e := neutralMode P r (-1)
  let a := formBGP P.K r x e / formBGP P.K r e e
  let v := transverse P r x
  have hv : formBGP P.K r v e = 0 := formBGP_transverse_eq_zero P r x
  have hv' : formBGP P.K r e v = 0 := (formBGP_comm _ _ _ _).trans hv
  have hdec : x - c • e = v + (a - c) • e := by
    change x - c • e = x - a • e + (a - c) • e
    rw [sub_smul]; abel
  change formBGP P.K r v v ≤ formBGP P.K r (x - c • e) (x - c • e)
  rw [hdec, formBGP_add_left, formBGP_add_right, formBGP_add_right,
    formBGP_smul_left, formBGP_smul_right, hv, hv']
  have hn := formBGP_nonneg P.K r ((a - c) • e)
  linarith

end Kuramoto.SpecEnergy
