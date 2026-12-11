module

public import KuramotoLean.T1.SemigroupInterpolation
public import KuramotoLean.T1.SmoothingAdj
public import KuramotoLean.T1.UniformBase

/-! # T1-5: uniform regularity of the zero-disorder adjoint semigroup -/

@[expose] public section

noncomputable section

open Real Set

namespace Kuramoto.T1

variable {P : Params}

/-- Two successive unit-time smoothing estimates give a gain of two derivatives. -/
theorem Taq_smooth_two_unit_at (δ r : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ u : Hd P,
      ∃ y : Hd P, inclH P 3 1 (by norm_num) y = Taq δ r 0 1 t u ∧
        ‖y‖ ≤ C * t⁻¹ * ‖u‖ := by
  obtain ⟨A, hA, h₁⟩ := Taq_smooth_unit (P := P) δ r 0 1
  obtain ⟨D, hD, h₂⟩ := Taq_smooth_unit (P := P) δ r 0 2
  norm_num at h₁ h₂
  refine ⟨2 * D * A, by positivity, fun t ht ht₁ u => ?_⟩
  have ht' : 0 < t / 2 := by positivity
  have ht'₁ : t / 2 ≤ 1 := by linarith
  obtain ⟨v, hv, hvn⟩ := h₁ (t/2) ht' ht'₁ u
  obtain ⟨y, hy, hyn⟩ := h₂ (t/2) ht' ht'₁ v
  refine ⟨y, ?_, ?_⟩
  · have hinc := DFunLike.congr_fun (Taq_incl (P := P) δ r 0 (s := 2) (t := 1) (by norm_num) (t/2)) v
    rw [← inclH_trans P (m := 2) (by norm_num) (by norm_num), hy]
    change inclH P 2 1 _ (Taq δ r 0 2 (t/2) v) = Taq δ r 0 1 t u
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars'] at hinc
    rw [hinc, hv]
    exact (DFunLike.congr_fun (Taq_add (P := P) δ r 0 1 (t/2) (t/2) ht'.le ht'.le) u).symm.trans
      (by rw [add_halves])
  · calc
      ‖y‖ ≤ (D * (t/2) ^ (-(1/2 : ℝ))) * ((A * (t/2) ^ (-(1/2 : ℝ))) * ‖u‖) :=
        hyn.trans (mul_le_mul_of_nonneg_left hvn (by positivity))
      _ = (D * A) * ((t/2) ^ (-(1/2 : ℝ)) * (t/2) ^ (-(1/2 : ℝ))) * ‖u‖ := by ring
      _ = _ := by
        rw [← rpow_add ht', show -(1/2 : ℝ) + -(1/2 : ℝ) = -1 by norm_num, rpow_neg_one]
        ring_nf

/-- The zero-disorder specialization. -/
theorem Taq_smooth_two_unit (r : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ u : Hd P,
      ∃ y : Hd P, inclH P 3 1 (by norm_num) y = Taq 0 r 0 1 t u ∧
        ‖y‖ ≤ C * t⁻¹ * ‖u‖ :=
  Taq_smooth_two_unit_at 0 r

/-- Short-time gain of any number of derivatives between zero and two at phase zero. -/
theorem Taq_smooth_fractional_unit_zero_at (δ r β : ℝ) (hβ : 0 ≤ β) (hβ₁ : β ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ u : Hd P,
      ∃ b : Hd P, inclH P (1 + 2*β) 1 (by linarith) b = Taq δ r 0 1 t u ∧
        ‖b‖ ≤ C * t^(-β) * ‖u‖ := by
  obtain ⟨A, hA, hs⟩ := Taq_smooth_two_unit_at (P := P) δ r
  let ω := (semi P ((profRot (P := P) δ r 0).Badj δ 1)).lam
  have hω : 0 < ω := Volt.Data.lam_pos _
  let M := 2 * exp ω
  have hM : 0 < M := by dsimp [M]; positivity
  refine ⟨A+M, by positivity, fun t ht ht₁ u => ?_⟩
  have hn : ‖Taq δ r 0 1 t u‖ ≤ M * ‖u‖ := by
    calc ‖Taq δ r 0 1 t u‖ ≤ _ := (Taq δ r 0 1 t).le_opNorm u
      _ ≤ (2 * exp (ω*t)) * ‖u‖ := mul_le_mul_of_nonneg_right (Taq_norm δ r 0 1 ht.le) (norm_nonneg _)
      _ ≤ _ := by dsimp [M]; gcongr; nlinarith
  obtain ⟨y, hy, hyn⟩ := hs t ht ht₁ u
  refine ⟨inclH P 3 (1+2*β) (by linarith) y, (inclH_trans P _ _ y).trans hy, ?_⟩
  have hi := norm_incl_interpolate P 3 (1-β) t (by linarith) (by linarith) ht y
  rw [inclH_congr_target (show 3-2*(1-β) = 1+2*β by ring) _ (by linarith),
    inclH_congr_target (show (3:ℝ)-2=1 by norm_num) _ (by norm_num), hy,
    show 1 - β - 1 = -β by ring] at hi
  calc _ ≤ _ := hi
    _ ≤ t^(1-β) * (A * t⁻¹ * ‖u‖) + t^(-β) * (M * ‖u‖) := by gcongr
    _ = _ := by
      have he : t^(1-β) * t⁻¹ = t^(-β) := by
        rw [← rpow_neg_one t, ← rpow_add ht]; congr 1; ring
      linear_combination A * ‖u‖ * he

/-- The zero-disorder specialization. -/
theorem Taq_smooth_fractional_unit_zero (r β : ℝ) (hβ : 0 ≤ β) (hβ₁ : β ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ u : Hd P,
      ∃ b : Hd P, inclH P (1 + 2*β) 1 (by linarith) b = Taq 0 r 0 1 t u ∧
        ‖b‖ ≤ C * t^(-β) * ‖u‖ :=
  Taq_smooth_fractional_unit_zero_at 0 r β hβ hβ₁

/-- For times at least one, the unused part of the spectral gap absorbs the
fractional smoothing weight. -/
private lemma adj_tail_weight {g γ β t : ℝ} (hγg : γ < g) (hβ : β ≤ 1) (ht : 1 ≤ t) :
    exp (-g * (t - 1)) ≤ (exp g / (g - γ)) * exp (-γ * t) * t ^ (-β) := by
  have ht0 : 0 < t := by linarith
  have hd : 0 < g - γ := sub_pos.mpr hγg
  have hpow : t ^ β ≤ t := (rpow_le_rpow_of_exponent_le ht hβ).trans_eq (rpow_one _)
  have he : t ^ β ≤ exp ((g - γ) * t) / (g - γ) := by
    apply hpow.trans
    apply (le_div_iff₀ hd).mpr
    rw [mul_comm]
    exact (by linarith [Real.add_one_le_exp ((g-γ)*t)])
  rw [rpow_neg ht0.le, ← div_eq_mul_inv]
  apply (le_div_iff₀ (rpow_pos_of_pos ht0 _)).mpr
  calc exp (-g * (t - 1)) * t ^ β ≤ exp (-g * (t-1)) * (exp ((g-γ)*t) / (g-γ)) :=
      mul_le_mul_of_nonneg_left he (exp_pos _).le
    _ = _ := by
      rw [← mul_div_assoc, ← exp_add, div_mul_eq_mul_div, ← exp_add]
      congr 2
      ring

/-- The neutral part at level one has a lift to every higher level. Its norm
bound is uniform in the rotation angle. -/
private lemma adj_neutral_lift (D : ProfileData P) {s : ℝ} (hs : 1 ≤ s) (ψ : ℝ) (u : Hd P) :
    ∃ b : Hd P, inclH P s 1 hs b = D.P0adj 1 ψ u ∧
      ‖b‖ ≤ (‖D.dq (-1)‖ * ‖D.v0 s‖) * ‖u‖ := by
  let c := (inner ℂ (rotH P ψ (D.dq (-1))) u).re
  refine ⟨c • rotH P ψ (D.v0 s), ?_, ?_⟩
  · change ((inclH P s 1 hs).restrictScalars ℝ) (c • rotH P ψ (D.v0 s)) = _
    rw [map_smul]
    change c • inclH P s 1 hs (rotH P ψ (D.v0 s)) = _
    rw [← ProfileData.rotH_inclH, D.v0_incl, ProfileData.P0adj_apply]
  · have hc : ‖c‖ ≤ ‖D.dq (-1)‖ * ‖u‖ := by
      calc |(inner ℂ (rotH P ψ (D.dq (-1))) u).re| ≤ _ := Complex.abs_re_le_norm _
        _ ≤ _ := norm_inner_le_norm _ _
        _ = _ := by rw [norm_rotH]
    rw [norm_smul, norm_rotH]
    calc ‖c‖ * ‖D.v0 s‖ ≤ (‖D.dq (-1)‖ * ‖u‖) * ‖D.v0 s‖ :=
          mul_le_mul_of_nonneg_right hc (norm_nonneg _)
      _ = _ := by ring

/-- Combine short-time smoothing with long-time decay on the stable part. -/
private lemma adj_projected_all_time (δ r : ℝ) (D : ProfileData P) {β γ g A M : ℝ}
    (hβ : 0 ≤ β) (hβ₁ : β ≤ 1) (hγ : 0 ≤ γ) (hγg : γ < g)
    (hA : 0 < A) (hM : 0 < M)
    (hunit : ∀ ψ t : ℝ, 0 < t → t ≤ 1 → ∀ u : Hd P,
      ∃ b : Hd P, inclH P (1 + 2*β) 1 (by linarith) b = Taq δ r ψ 1 t u ∧
        ‖b‖ ≤ A * t^(-β) * ‖u‖)
    (hdec : ∀ ψ t (u : Hd P), 0 ≤ t →
      ‖Taq δ r ψ 1 t (u - D.P0adj 1 ψ u)‖ ≤ M * exp (-g*t) * ‖u - D.P0adj 1 ψ u‖) :
    ∃ C : ℝ, 0 < C ∧ ∀ ψ t (u : Hd P), 0 < t →
      ∃ b : Hd P, inclH P (1 + 2*β) 1 (by linarith) b = Taq δ r ψ 1 t (u - D.P0adj 1 ψ u) ∧
        ‖b‖ ≤ C * exp (-γ*t) * t^(-β) * ‖u - D.P0adj 1 ψ u‖ := by
  let C₀ := A * exp γ
  let C₁ := A * M * (exp g / (g - γ))
  have hC₀ : 0 < C₀ := by dsimp [C₀]; positivity
  have hC₁ : 0 < C₁ := by dsimp [C₁]; positivity [sub_pos.mpr hγg]
  refine ⟨C₀ + C₁, by positivity, fun ψ t u ht => ?_⟩
  let w := u - D.P0adj 1 ψ u
  rcases le_or_gt t 1 with ht₁ | ht₁
  · obtain ⟨b, hb, hn⟩ := hunit ψ t ht ht₁ w
    refine ⟨b, hb, hn.trans ?_⟩
    have hex : 1 ≤ exp γ * exp (-γ*t) := by
      rw [← exp_add, one_le_exp_iff]
      nlinarith
    have hA' : A ≤ (C₀ + C₁) * exp (-γ*t) := calc
      A = A * 1 := (mul_one _).symm
      _ ≤ A * (exp γ * exp (-γ*t)) := mul_le_mul_of_nonneg_left hex hA.le
      _ = C₀ * exp (-γ*t) := (mul_assoc _ _ _).symm
      _ ≤ _ := by gcongr; linarith
    gcongr
  · obtain ⟨b, hb, hn⟩ := hunit ψ 1 one_pos le_rfl (Taq δ r ψ 1 (t-1) w)
    have hd := hdec ψ (t-1) u (by linarith)
    refine ⟨b, ?_, ?_⟩
    · rw [hb]
      exact (DFunLike.congr_fun (Taq_add (P := P) δ r ψ 1 1 (t-1) (by norm_num) (by linarith)) w).symm.trans
        (by rw [show 1 + (t - 1) = t by ring])
    · rw [one_rpow, mul_one] at hn
      calc ‖b‖ ≤ A * (M * exp (-g*(t-1)) * ‖w‖) := hn.trans (mul_le_mul_of_nonneg_left hd hA.le)
        _ ≤ A * (M * ((exp g / (g - γ)) * exp (-γ*t) * t^(-β)) * ‖w‖) := by
          gcongr
          exact adj_tail_weight hγg hβ₁ ht₁.le
        _ = C₁ * exp (-γ*t) * t^(-β) * ‖w‖ := by dsimp [C₁]; ring
        _ ≤ _ := by gcongr; linarith


/-- Rotation transports the short-time regularity estimate with the same constant. -/
theorem Taq_smooth_fractional_unit_at (δ r β : ℝ) (hβ : 0 ≤ β) (hβ₁ : β ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ ψ t : ℝ, 0 < t → t ≤ 1 → ∀ u : Hd P,
      ∃ b : Hd P, inclH P (1 + 2*β) 1 (by linarith) b = Taq δ r ψ 1 t u ∧
        ‖b‖ ≤ C * t^(-β) * ‖u‖ := by
  obtain ⟨C, hC, hsm⟩ := Taq_smooth_fractional_unit_zero_at (P := P) δ r β hβ hβ₁
  refine ⟨C, hC, fun ψ t ht ht₁ u => ?_⟩
  let x := rotH P (-ψ) u
  obtain ⟨b, hb, hn⟩ := hsm t ht ht₁ x
  refine ⟨rotH P ψ b, ?_, ?_⟩
  · rw [← ProfileData.rotH_inclH, hb, ← Taq_rot_apply _ _ _ _ ht.le]
    congr 1
    exact rotH_cancel' ψ u
  · simpa only [norm_rotH, x] using hn

/-- The zero-disorder specialization. -/
theorem Taq_smooth_fractional_unit (r β : ℝ) (hβ : 0 ≤ β) (hβ₁ : β ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ ψ t : ℝ, 0 < t → t ≤ 1 → ∀ u : Hd P,
      ∃ b : Hd P, inclH P (1 + 2*β) 1 (by linarith) b = Taq 0 r ψ 1 t u ∧
        ‖b‖ ≤ C * t^(-β) * ‖u‖ :=
  Taq_smooth_fractional_unit_at 0 r β hβ hβ₁

/-- B.10 and B.11 with one constant at the indicated pair of exponents. -/
abbrev AdjointRegularity (P : Params) (δ r : ℝ) (D : ProfileData P)
    (β γ C : ℝ) (hβ : 0 ≤ β) : Prop :=
  ∀ ψ t (u : Hd P), 0 < t →
    (∃ b : Hd P, inclH P (1+2*β) 1 (by linarith) b = Taq δ r ψ 1 t (u - D.P0adj 1 ψ u) ∧
      ‖b‖ ≤ C * exp (-γ*t) * t^(-β) * ‖u - D.P0adj 1 ψ u‖) ∧
    (∃ b : Hd P, inclH P (1+2*β) 1 (by linarith) b = Taq δ r ψ 1 t u ∧
      ‖b‖ ≤ C * (1 + exp (-γ*t) * t^(-β)) * ‖u‖)

/-- The adjoint regularity bounds at zero disorder. -/
abbrev AdjointRegularityAt (P : Params) (r : ℝ) (D : ProfileData P)
    (β γ C : ℝ) (hβ : 0 ≤ β) : Prop :=
  AdjointRegularity P 0 r D β γ C hβ

/-- Add the fixed neutral mode to the regularized stable orbit. -/
private lemma adj_regularity_pair (P : Params) {δ r : ℝ} (V : V0Data P δ r) {g M β γ : ℝ}
    (hβ : 0 ≤ β) (hβ₁ : β ≤ 1) (hγ : 0 ≤ γ) (hγg : γ < g) (hM : 0 < M)
    (hd : let D := V.prof
          ∀ ψ t (u : Hd P), 0 ≤ t → ‖Taq δ r ψ 1 t (u - D.P0adj 1 ψ u)‖ ≤
            M * exp (-g*t) * ‖u - D.P0adj 1 ψ u‖) :
    let D := V.prof
    ∃ C > (0 : ℝ), AdjointRegularity P δ r D β γ C hβ := by
  let D := V.prof
  obtain ⟨A, hA, hu⟩ := Taq_smooth_fractional_unit_at (P := P) δ r β hβ hβ₁
  obtain ⟨H, hH, hp⟩ := adj_projected_all_time δ r D hβ hβ₁ hγ hγg hA hM hu hd
  let N := ‖D.dq (-1)‖ * ‖D.v0 1‖
  let Nβ := ‖D.dq (-1)‖ * ‖D.v0 (1+2*β)‖
  let C := H + H * (1+N) + Nβ
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hNβ : 0 ≤ Nβ := by dsimp [Nβ]; positivity
  have hHN : 0 ≤ H * (1+N) := by positivity
  have hCH : H ≤ C := by dsimp [C]; linarith
  have hCN : Nβ ≤ C := by dsimp [C]; linarith
  have hCHN : H*(1+N) ≤ C := by dsimp [C]; linarith
  refine ⟨C, hH.trans_le hCH, fun ψ t u ht => ?_⟩
  let p := D.P0adj 1 ψ u
  let f := exp (-γ*t) * t^(-β)
  have hf : 0 ≤ f := by dsimp [f]; positivity
  have hpn : ‖p‖ ≤ N * ‖u‖ := by
    change ‖D.P0adj 1 ψ u‖ ≤ _
    rw [ProfileData.P0adj_apply, norm_smul, norm_rotH]
    have hc := (Complex.abs_re_le_norm (inner ℂ (rotH P ψ (D.dq (-1))) u)).trans
      (norm_inner_le_norm _ _)
    rw [norm_rotH] at hc
    exact (mul_le_mul_of_nonneg_right hc (norm_nonneg _)).trans_eq (by dsimp [N]; ring)
  have hwn : ‖u - p‖ ≤ (1+N) * ‖u‖ := (norm_sub_le _ _).trans (by linarith only [hpn])
  obtain ⟨b, hb, hn⟩ := hp ψ t u ht
  have hbc : ‖b‖ ≤ H * f * ‖u - p‖ := by simpa only [f, p, mul_assoc] using hn
  obtain ⟨b₀, hb₀, hn₀⟩ := adj_neutral_lift D (s := 1+2*β) (by linarith) ψ u
  constructor
  · refine ⟨b, hb, hn.trans ?_⟩
    gcongr
  · refine ⟨b+b₀, ?_, ?_⟩
    · rw [map_add, hb, hb₀, map_sub, Taq_P0adj_fixed_of_mode V 1 ψ ht.le u, sub_add_cancel]
    · change ‖b+b₀‖ ≤ C * (1+f) * ‖u‖
      calc ‖b+b₀‖ ≤ ‖b‖ + ‖b₀‖ := norm_add_le _ _
        _ ≤ H*f*((1+N)*‖u‖) + Nβ*‖u‖ :=
          add_le_add (hbc.trans (mul_le_mul_of_nonneg_left hwn (mul_nonneg hH.le hf))) hn₀
        _ = (Nβ + H*(1+N)*f) * ‖u‖ := by ring
        _ ≤ (C + C*f) * ‖u‖ := by gcongr
        _ = _ := by ring

/-- Projected and full adjoint regularity for any profile with transverse decay. -/
theorem Taq_regularity_of_decay (P : Params) {δ r : ℝ} (V : V0Data P δ r)
    (hs : SelfCons P δ r) {g₀ M₀ : ℝ} (hg₀ : 0 < g₀) (hM₀ : 0 < M₀) (H : StableDecay V g₀ M₀) :
    ∃ g > (0 : ℝ), ∃ C : ℝ → ℝ → ℝ, (∀ β γ, 0 < C β γ) ∧
      ∀ β γ (hβ : 0 ≤ β), β ≤ 1 → 0 ≤ γ → γ < g → AdjointRegularity P δ r V.prof β γ (C β γ) hβ := by
  classical
  let g := g₀
  have hg : 0 < g := hg₀
  obtain ⟨M, hM, hd⟩ := Taq_projected_decay_of_decay V hs hM₀ H
  have h (β γ : ℝ) : ∃ C > (0 : ℝ), ∀ hβ : 0 ≤ β, β ≤ 1 → 0 ≤ γ → γ < g →
      AdjointRegularity P δ r V.prof β γ C hβ := by
    by_cases hab : 0 ≤ β ∧ β ≤ 1 ∧ 0 ≤ γ ∧ γ < g
    · obtain ⟨C, hC, hc⟩ := adj_regularity_pair P V hab.1 hab.2.1 hab.2.2.1 hab.2.2.2 hM hd
      exact ⟨C, hC, fun _ _ _ _ => hc⟩
    · exact ⟨1, one_pos, fun h₁ h₂ h₃ h₄ => (hab ⟨h₁, h₂, h₃, h₄⟩).elim⟩
  choose C hC hc using h
  exact ⟨g, hg, C, hC, hc⟩

/-- **T1-5, B.10 and B.11.** At zero disorder the projected and full adjoint
semigroups satisfy the fractional regularity fields with common constants
uniform in the phase and all positive times. -/
theorem Taq_regularity_zero_fields (P : Params) (hK : 1 < P.K) :
    let r := (stBranch P hK).r₀
    let D := (SpecEnergy.v0Data_zero P hK).prof
    ∃ g > (0 : ℝ), ∃ C : ℝ → ℝ → ℝ, (∀ β γ, 0 < C β γ) ∧
      ∀ β γ (hβ : 0 ≤ β), β ≤ 1 → 0 ≤ γ → γ < g → AdjointRegularityAt P r D β γ (C β γ) hβ := by
  let V := SpecEnergy.v0Data_zero P hK
  obtain ⟨g, hg, M, hM, hd⟩ := SpecEnergy.exists_Tq_Ps_decay_zero P hK
  obtain ⟨hδ, _, _, h0, hsc, _⟩ := stBranch_spec P hK
  have hs := hsc 0 ⟨by linarith, hδ⟩
  rw [h0] at hs
  exact Taq_regularity_of_decay P V hs hg hM (hd V)

end Kuramoto.T1
