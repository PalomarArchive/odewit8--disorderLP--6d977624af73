module

public import KuramotoLean.T1.PerturbOperator
public import KuramotoLean.T1.SemigroupLinear

/-! # T1-6: finite-time perturbation of the forward semigroup

Subtracting the Volterra equations gives a forcing term linear in the difference
of the drift operators. The weighted Volterra contraction controls its propagation
over any fixed time interval.
-/

@[expose] public section

noncomputable section

namespace Kuramoto.T1

open Real Set

variable {P : Params}

private lemma volterra_forced_bound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (D : Volt.Data E)
    {Z : ℝ → E} (hZ : ContinuousOn Z (Ici 0)) {T F : ℝ} (hT : 0 ≤ T) (hF : 0 ≤ F)
    (hforce : ∀ t ∈ Icc 0 T, ‖Z t - D.V Z t‖ ≤ F) :
    ∀ t ∈ Icc 0 T, ‖Z t‖ ≤ 2 * F * exp (D.lam * T) := by
  let f (r : ℝ) := exp (-D.lam * r) * ‖Z r‖
  have hc : ContinuousOn f (Icc 0 T) :=
    (by fun_prop : Continuous fun r : ℝ => exp (-D.lam * r)).continuousOn.mul
      ((hZ.mono Icc_subset_Ici_self).norm)
  obtain ⟨r, hr, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (⟨0, le_rfl, hT⟩ : (Icc (0 : ℝ) T).Nonempty) hc
  have undo (s : ℝ) : f s * exp (D.lam * s) = ‖Z s‖ := by
    dsimp [f]
    rw [mul_comm (exp _) _, mul_assoc, ← exp_add]
    simp
  have hall (s : ℝ) (hs : s ∈ Icc 0 T) : ‖Z s‖ ≤ f r * exp (D.lam * s) := by
    rw [← undo s]
    exact mul_le_mul_of_nonneg_right (hmax hs) (exp_pos _).le
  have hV := D.V_bound hZ hr.1 (fun s hs => hall s ⟨hs.1, hs.2.trans hr.2⟩)
  have he : 1 ≤ exp (D.lam * r) := Real.one_le_exp (mul_nonneg D.lam_pos.le hr.1)
  have hf : f r ≤ 2 * F := by
    have hz : ‖Z r‖ ≤ F + ‖D.V Z r‖ := by
      calc ‖Z r‖ = ‖(Z r - D.V Z r) + D.V Z r‖ := by rw [sub_add_cancel]
           _ ≤ _ := (norm_add_le _ _).trans (add_le_add_left (hforce r hr) _)
    apply le_of_mul_le_mul_right (a := exp (D.lam * r)) _ (exp_pos _)
    nlinarith only [hz, hV, undo r, mul_le_mul_of_nonneg_left he hF]
  intro t ht
  exact (hall t ht).trans (mul_le_mul hf
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 D.lam_pos.le))
    (exp_pos _).le (by positivity))

private lemma semi_V_apply (A : Hd P →L[ℝ] Hd P) (U : ℝ → Hd P) (t : ℝ) :
    (semi P A).V U t =
      (semi P (ContinuousLinearMap.id ℝ _)).V (fun r => A (U r)) t := rfl

private lemma perturb_flow_residual (A B : Hd P →L[ℝ] Hd P) (x : Hd P)
    {t : ℝ} (ht : 0 ≤ t) :
    let U := fun s => (semi P A).Tmap s x
    let W := fun s => (semi P B).Tmap s x
    (U t - W t) - (semi P A).V (fun s => U s - W s) t =
      (semi P (ContinuousLinearMap.id ℝ _)).V (fun s => (A-B) (W s)) t := by
  let U := fun s => (semi P A).Tmap s x
  let W := fun s => (semi P B).Tmap s x
  let I := semi P (ContinuousLinearMap.id ℝ (Hd P))
  have hU : ContinuousOn U (Ici 0) := (semi P A).Tmap_cont x
  have hW : ContinuousOn W (Ici 0) := (semi P B).Tmap_cont x
  have eu : U t = sop P t x + (semi P A).V U t := (semi P A).Tmap_duhamel x ht
  have ew : W t = sop P t x + (semi P B).V W t := (semi P B).Tmap_duhamel x ht
  change (U t - W t) - (semi P A).V (fun s => U s - W s) t =
    I.V (fun s => A (W s) - B (W s)) t
  rw [(semi P A).V_sub hU hW ht, I.V_sub (F := fun s => A (W s)) (G := fun s => B (W s))
    (A.continuous.comp_continuousOn hW) (B.continuous.comp_continuousOn hW) ht, eu, ew]
  rw [semi_V_apply B W, semi_V_apply A W]
  abel

private def perturbFlowConstant (B : Hd P →L[ℝ] Hd P) (T M : ℝ) : ℝ :=
  2 * ((2 * exp ((semi P B).lam * T)) *
    exp ((semi P (ContinuousLinearMap.id ℝ (Hd P))).lam * T)) * exp (M*T)

private lemma bounded_time_difference (A B : Hd P →L[ℝ] Hd P)
    {T M : ℝ} (hT : 0 ≤ T) (hA : (semi P A).lam ≤ M) :
    ∀ t ∈ Icc 0 T, ‖(semi P A).Tmap t - (semi P B).Tmap t‖ ≤
        perturbFlowConstant B T M * ‖A - B‖ := by
  let I := semi P (ContinuousLinearMap.id ℝ (Hd P))
  let K := 2 * exp ((semi P B).lam * T)
  let H := K * exp (I.lam * T)
  have hK : 0 < K := by dsimp [K]; positivity
  have hH : 0 < H := mul_pos hK (exp_pos _)
  let C := 2 * H * exp (M*T)
  intro t ht
  change _ ≤ C * ‖A-B‖
  apply ContinuousLinearMap.opNorm_le_bound _ (by dsimp [C]; positivity)
  intro x
  let U := fun s => (semi P A).Tmap s x
  let W := fun s => (semi P B).Tmap s x
  have hx : 0 ≤ ‖A - B‖ * ‖x‖ := by positivity
  have hforce (s : ℝ) (hs : s ∈ Icc 0 T) :
      ‖(U s - W s) - (semi P A).V (fun z => U z - W z) s‖ ≤ H * (‖A-B‖ * ‖x‖) := by
    rw [show (U s - W s) - _ = I.V (fun z => (A-B) (W z)) s from perturb_flow_residual A B x hs.1]
    have hb (z : ℝ) (hz : z ∈ Icc 0 s) :
        ‖(A-B) (W z)‖ ≤ (K * (‖A-B‖ * ‖x‖)) * exp (I.lam * z) := by
      have hw : ‖(semi P B).Tmap z‖ ≤ K := ((semi P B).Tmap_norm hz.1).trans
        (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left (hz.2.trans hs.2) (semi P B).lam_pos.le)) (by norm_num))
      calc ‖(A-B) (W z)‖ ≤ ‖A-B‖ * (K * ‖x‖) := mul_le_mul_of_nonneg_left
              (((semi P B).Tmap z).le_opNorm x |>.trans
              (mul_le_mul_of_nonneg_right hw (norm_nonneg _))) (norm_nonneg _)
           |> fun h => ((A-B).le_opNorm _).trans h
           _ = K * (‖A-B‖ * ‖x‖) := by ring
           _ ≤ _ := le_mul_of_one_le_right (mul_nonneg hK.le hx)
             (one_le_exp (mul_nonneg I.lam_pos.le hz.1))
    have hv := I.V_bound ((A-B).continuous.comp_continuousOn ((semi P B).Tmap_cont x)) hs.1 hb
    have he := exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 I.lam_pos.le)
    dsimp [H]
    calc _ ≤ _ := hv
         _ ≤ (K * (‖A-B‖ * ‖x‖)) * exp (I.lam * T) := mul_le_mul
           (by linarith [mul_nonneg hK.le hx]) he (exp_pos _).le (mul_nonneg hK.le hx)
         _ = _ := by ring
  have hd := volterra_forced_bound (semi P A)
    (((semi P A).Tmap_cont x).sub ((semi P B).Tmap_cont x)) hT
    (mul_nonneg hH.le hx) hforce t ht
  calc _ ≤ _ := hd
       _ ≤ 2 * (H * (‖A-B‖ * ‖x‖)) * exp (M*T) := by
         apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hA hT))
         positivity
       _ = C * ‖A-B‖ * ‖x‖ := by dsimp [C]; ring

/-- Finite-time operator-norm comparison along the stationary branch at level H⁻¹.
The comparison constant may depend on the time horizon. -/
theorem Tq_perturbation_stBranch (P : Params) (hK : 1 < P.K) (T : ℝ) (hT : 0 ≤ T) :
    let b := stBranch P hK
    ∃ η > (0 : ℝ), ∃ C > (0 : ℝ), ∀ δ : ℝ, |δ| < η → ∀ t ∈ Icc 0 T,
      ‖Tq (P := P) δ (b.rδ δ) 0 (-1) t - Tq (P := P) 0 b.r₀ 0 (-1) t‖ ≤ C * |δ| := by
  let b := stBranch P hK
  let A (δ : ℝ) := (profRot (P := P) δ (b.rδ δ) 0).Bop δ (-1)
  let B := (profRot (P := P) 0 b.r₀ 0).Bop 0 (-1)
  obtain ⟨η, hη, hb⟩ := Bop_perturbation_stBranch P hK
  obtain ⟨a, ha, hΔ⟩ := hb (-1) (by norm_num)
  let M := 16 * (a + ‖B‖)^2 + 1
  let C := perturbFlowConstant B T M
  have hC : 0 < C := by dsimp [C, perturbFlowConstant]; positivity
  refine ⟨min η 1, lt_min hη one_pos, C*a, mul_pos hC ha, fun δ hδ t ht => ?_⟩
  have hΔ' : ‖A δ-B‖ ≤ a * |δ| := hΔ δ (lt_of_lt_of_le hδ (min_le_left _ _))
  have small : |δ| ≤ 1 := (lt_of_lt_of_le hδ (min_le_right _ _)).le
  have hnorm : ‖A δ‖ ≤ a + ‖B‖ := by
    calc ‖A δ‖ ≤ ‖A δ-B‖ + ‖B‖ := by
           simpa only [sub_add_cancel] using norm_add_le (A δ - B) B
         _ ≤ _ := add_le_add_left (hΔ'.trans (mul_le_of_le_one_right ha.le small)) _
  have hlam : (semi P (A δ)).lam ≤ M := by
    change 16 * (1 * ‖A δ‖)^2 + 1 ≤ 16 * (a + ‖B‖)^2 + 1
    rw [one_mul]
    gcongr
  exact (bounded_time_difference (A δ) B hT hlam t ht).trans
    ((mul_le_mul_of_nonneg_left hΔ' hC.le).trans_eq (mul_assoc _ _ _).symm)

end Kuramoto.T1
