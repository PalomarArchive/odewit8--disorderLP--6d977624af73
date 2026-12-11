module

public import KuramotoLean.Prop53

/-!
# The projection `proj_M` (Lemma 2.8, `lem:existence projM`) and its first order expansion

Luçon–Poquet, arXiv:1505.00497, Lemma 2.8 and App. C (Lemma C.1). The paper obtains `proj_M` from
the implicit function theorem applied to `f(ψ, h) = p_ψ(h - q_ψ)` (`f(ψ₀, q_{ψ₀}) = 0`,
`∂_ψ f = -p_ψ(∂_ψ q_ψ) = -1`). Here `p_ψ = -pCLM(-1) ψ`, `q_ψ = R_ψ q_0`, and the scalar equation
`Ψ_h(ψ) := pCLM(-1) ψ (h - q_ψ) = 0` in the single variable `ψ` is solved directly:
`Ψ_h` is a small perturbation of `ψ ↦ ψ - a` on `[a - r, a + r]` (`Psi_diff`, `mono`), hence
strictly increasing with a unique zero there (intermediate value theorem).

Since `M` is a circle (`q_{ψ+2π} = q_ψ`), `proj` takes a hint `a`: `proj a h` is the zero of `Ψ_h`
in `[a - r, a + r]` (if any), for `h` within `σ` of `q_a`.
-/

@[expose] public section

noncomputable section

namespace Kuramoto

open Set

variable {P : Params}

namespace ProjCon

variable (D : ProfileData P) (Q : SmoothQ D)

/-- `Ψ_h(ψ) = p_ψ-functional applied to `h - q_ψ` (with the sign `pCLM = -p`). -/
def Psi (h : Hd P) (ψ : ℝ) : ℝ := D.pCLM (-1) ψ (h - rotH P ψ Q.q0)

/-- The constants. -/
def kap : ℝ := ‖D.v0 2‖ * ‖Q.b0‖ + 6 * ‖D.v0 1‖ * ‖Q.c0‖ + 1

/-- The radius of the window around the hint. -/
def rr : ℝ := 1 / (4 * kap D Q)

/-- The radius `σ` of Lemma 2.8. -/
def sg : ℝ := min (1 / (4 * (‖D.v0 2‖ + 1))) (rr D Q / (4 * (‖D.v0 1‖ + 1)))

lemma kap_pos : 0 < kap D Q := by unfold kap; positivity
lemma rr_pos : 0 < rr D Q := by unfold rr; have := kap_pos D Q; positivity
lemma sg_pos : 0 < sg D Q := by
  have := rr_pos D Q
  unfold sg; refine lt_min (by positivity) (by positivity)

lemma kap_rr : kap D Q * rr D Q = 1 / 4 := by
  have := (kap_pos D Q).ne'
  unfold rr; field_simp

lemma Lv_sg : ‖D.v0 2‖ * sg D Q ≤ 1 / 4 := by
  have h1 : sg D Q ≤ 1 / (4 * (‖D.v0 2‖ + 1)) := min_le_left _ _
  have hL := norm_nonneg (D.v0 2)
  have hs := (sg_pos D Q).le
  calc ‖D.v0 2‖ * sg D Q ≤ (‖D.v0 2‖ + 1) * sg D Q := by gcongr; linarith
    _ ≤ (‖D.v0 2‖ + 1) * (1 / (4 * (‖D.v0 2‖ + 1))) := by gcongr
    _ = 1 / 4 := by field_simp

lemma V_sg : ‖D.v0 1‖ * sg D Q ≤ rr D Q / 4 := by
  have h1 : sg D Q ≤ rr D Q / (4 * (‖D.v0 1‖ + 1)) := min_le_right _ _
  have hL := norm_nonneg (D.v0 1)
  have hs := (sg_pos D Q).le
  have hr := rr_pos D Q
  calc ‖D.v0 1‖ * sg D Q ≤ (‖D.v0 1‖ + 1) * sg D Q := by gcongr; linarith
    _ ≤ (‖D.v0 1‖ + 1) * (rr D Q / (4 * (‖D.v0 1‖ + 1))) := by gcongr
    _ = rr D Q / 4 := by field_simp

/-- `p_ψ(∂_ψ q_ψ) = 1` in the `pCLM` normalisation: `pCLM ψ (R_ψ b_0) = -1`. -/
lemma pCLM_b0 (hc : Q.c = -1) (ψ : ℝ) : D.pCLM (-1) ψ (rotH P ψ Q.b0) = -1 := by
  have hX := D.pCLM_dq (s := -1) (by norm_num) ψ
  rw [Q.b0_eq, hc, ContinuousLinearMap.map_smul_of_tower, map_smul, hX]
  simp

/-- The key two-point expansion of `Ψ_h`:
`Ψ_h(ψ₁) - Ψ_h(ψ₂) = (ψ₁ - ψ₂) + O(|ψ₁ - ψ₂| ‖h - q_{ψ₁}‖ + |ψ₁ - ψ₂|²)`. -/
lemma Psi_diff (hc : Q.c = -1) (h : Hd P) (ψ1 ψ2 : ℝ) :
    |Psi D Q h ψ1 - Psi D Q h ψ2 - (ψ1 - ψ2)| ≤
      ‖D.v0 2‖ * |ψ1 - ψ2| * ‖h - rotH P ψ1 Q.q0‖ + 3 * ‖D.v0 1‖ * ‖Q.c0‖ * (ψ1 - ψ2) ^ 2 := by
  set τ : Hd P := rotH P ψ1 Q.q0 - rotH P ψ2 Q.q0 - (ψ1 - ψ2) • rotH P ψ2 Q.b0 with hτ
  have hb := pCLM_b0 D Q hc ψ2
  have key : Psi D Q h ψ1 - Psi D Q h ψ2 - (ψ1 - ψ2) =
      (D.pCLM (-1) ψ1 - D.pCLM (-1) ψ2) (h - rotH P ψ1 Q.q0) - D.pCLM (-1) ψ2 τ := by
    simp only [Psi, hτ, map_sub, map_smul, hb, ContinuousLinearMap.sub_apply, smul_eq_mul]
    ring
  rw [key]
  have t2 := norm_rotH_taylor_le (P := P) ψ1 ψ2 Q.q0 Q.b0 Q.c0 Q.hb0 Q.hc0
  rw [Complex.coe_smul] at t2
  have t2' : ‖τ‖ ≤ 3 * |ψ1 - ψ2| ^ 2 * ‖Q.c0‖ := t2
  have n1 : ‖(D.pCLM (-1) ψ1 - D.pCLM (-1) ψ2) (h - rotH P ψ1 Q.q0)‖ ≤
      ‖D.v0 2‖ * |ψ1 - ψ2| * ‖h - rotH P ψ1 Q.q0‖ := by
    have := (D.pCLM (-1) ψ1 - D.pCLM (-1) ψ2).le_opNorm (h - rotH P ψ1 Q.q0)
    have h2 := D.norm_pCLM_sub_le (-1) ψ1 ψ2
    have e2 : (1 : ℝ) - -1 = 2 := by norm_num
    rw [e2] at h2
    exact this.trans (by gcongr)
  have n2 : ‖D.pCLM (-1) ψ2 τ‖ ≤ 3 * ‖D.v0 1‖ * ‖Q.c0‖ * (ψ1 - ψ2) ^ 2 := by
    refine (D.norm_pCLM_le ψ2 τ).trans ?_
    calc ‖D.v0 1‖ * ‖τ‖ ≤ ‖D.v0 1‖ * (3 * |ψ1 - ψ2| ^ 2 * ‖Q.c0‖) :=
        mul_le_mul_of_nonneg_left t2' (norm_nonneg _)
      _ = _ := by rw [sq_abs]; ring
  rw [← Real.norm_eq_abs]
  exact (norm_sub_le _ _).trans (add_le_add n1 n2)

/-- Monotonicity of `Ψ_h` on the window `[a - r, a + r]` when `‖h - q_a‖ ≤ σ`. -/
lemma mono (hc : Q.c = -1) {a ψ1 ψ2 : ℝ} {h : Hd P} (hh : ‖h - rotH P a Q.q0‖ ≤ sg D Q)
    (h1 : |ψ1 - a| ≤ rr D Q) (h2 : |ψ2 - a| ≤ rr D Q) :
    |Psi D Q h ψ1 - Psi D Q h ψ2 - (ψ1 - ψ2)| ≤ |ψ1 - ψ2| / 2 := by
  refine (Psi_diff D Q hc h ψ1 ψ2).trans ?_
  set X := |ψ1 - ψ2| with hX
  have hX0 : 0 ≤ X := abs_nonneg _
  have hX2 : X ≤ 2 * rr D Q := by
    rw [hX]
    calc |ψ1 - ψ2| = |(ψ1 - a) - (ψ2 - a)| := by ring_nf
      _ ≤ |ψ1 - a| + |ψ2 - a| := abs_sub _ _
      _ ≤ _ := by linarith
  have hq : ‖h - rotH P ψ1 Q.q0‖ ≤ sg D Q + ‖Q.b0‖ * rr D Q := by
    have e : h - rotH P ψ1 Q.q0 = (h - rotH P a Q.q0) + (rotH P a Q.q0 - rotH P ψ1 Q.q0) := by abel
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add hh ?_)
    refine (norm_rotH_q_sub_le Q a ψ1).trans ?_
    rw [abs_sub_comm]; gcongr
  have hL := norm_nonneg (D.v0 2)
  have hV := norm_nonneg (D.v0 1)
  have hC := norm_nonneg Q.c0
  have hB := norm_nonneg Q.b0
  have hr := rr_pos D Q
  have hkr := kap_rr D Q
  have hLs := Lv_sg D Q
  have sq : (ψ1 - ψ2) ^ 2 = X * X := by rw [hX, ← sq_abs, sq]
  rw [sq]
  have s1 : ‖D.v0 2‖ * X * ‖h - rotH P ψ1 Q.q0‖ ≤ ‖D.v0 2‖ * X * (sg D Q + ‖Q.b0‖ * rr D Q) := by
    gcongr
  have s2 : 3 * ‖D.v0 1‖ * ‖Q.c0‖ * (X * X) ≤ 3 * ‖D.v0 1‖ * ‖Q.c0‖ * (X * (2 * rr D Q)) := by
    gcongr
  have e : ‖D.v0 2‖ * X * (sg D Q + ‖Q.b0‖ * rr D Q) +
      3 * ‖D.v0 1‖ * ‖Q.c0‖ * (X * (2 * rr D Q)) =
      X * (‖D.v0 2‖ * sg D Q + (kap D Q * rr D Q - rr D Q)) := by
    unfold kap; ring
  rw [hkr] at e
  have : X * (‖D.v0 2‖ * sg D Q + (1 / 4 - rr D Q)) ≤ X * (1 / 2) := by
    gcongr; linarith
  linarith

lemma continuous_Psi (h : Hd P) : Continuous (Psi D Q h) := by
  have hq : Continuous fun ψ : ℝ => rotH P ψ Q.q0 := by
    refine (LipschitzWith.of_dist_le_mul (K := ‖Q.b0‖₊) fun x y => ?_).continuous
    rw [dist_eq_norm, Real.dist_eq, coe_nnnorm]
    exact norm_rotH_q_sub_le Q x y
  exact (D.continuous_pCLM (-1)).clm_apply (continuous_const.sub hq)

lemma abs_Psi_le (h : Hd P) (a : ℝ) : |Psi D Q h a| ≤ ‖D.v0 1‖ * ‖h - rotH P a Q.q0‖ := by
  have := D.norm_pCLM_le a (h - rotH P a Q.q0)
  rwa [Real.norm_eq_abs] at this

/-- A zero of `Ψ_h` exists in the window. -/
lemma exists_root (hc : Q.c = -1) {a : ℝ} {h : Hd P} (hh : ‖h - rotH P a Q.q0‖ ≤ sg D Q) :
    ∃ ψ, |ψ - a| ≤ rr D Q ∧ Psi D Q h ψ = 0 := by
  have hr := rr_pos D Q
  have h0 : |Psi D Q h a| ≤ rr D Q / 4 :=
    (abs_Psi_le D Q h a).trans ((mul_le_mul_of_nonneg_left hh (norm_nonneg _)).trans (V_sg D Q))
  have hp := mono D Q hc hh (ψ1 := a + rr D Q) (ψ2 := a) (by simp [abs_of_pos hr])
    (by simp [hr.le])
  have hm := mono D Q hc hh (ψ1 := a - rr D Q) (ψ2 := a) (by simp [abs_of_pos hr])
    (by simp [hr.le])
  have hpa : |a + rr D Q - a| = rr D Q := by simp [abs_of_pos hr]
  have hma : |a - rr D Q - a| = rr D Q := by simp [abs_of_pos hr]
  rw [show a + rr D Q - a = rr D Q by ring, abs_of_pos hr] at hp
  rw [show a - rr D Q - a = -rr D Q by ring, abs_neg, abs_of_pos hr] at hm
  rw [abs_le] at hp hm h0
  have hlo : Psi D Q h (a - rr D Q) ≤ 0 := by linarith
  have hhi : 0 ≤ Psi D Q h (a + rr D Q) := by linarith
  have := intermediate_value_Icc (show a - rr D Q ≤ a + rr D Q by linarith)
    (continuous_Psi D Q h).continuousOn ⟨hlo, hhi⟩
  obtain ⟨ψ, hψ, hz⟩ := this
  exact ⟨ψ, by rw [abs_le]; constructor <;> linarith [hψ.1, hψ.2], hz⟩

lemma root_unique (hc : Q.c = -1) {a : ℝ} {h : Hd P} (hh : ‖h - rotH P a Q.q0‖ ≤ sg D Q)
    {ψ1 ψ2 : ℝ} (h1 : |ψ1 - a| ≤ rr D Q) (h2 : |ψ2 - a| ≤ rr D Q)
    (z1 : Psi D Q h ψ1 = 0) (z2 : Psi D Q h ψ2 = 0) : ψ1 = ψ2 := by
  have := mono D Q hc hh h1 h2
  rw [z1, z2] at this
  have h3 : |ψ1 - ψ2| ≤ |ψ1 - ψ2| / 2 := by simpa [abs_sub_comm] using this
  have : |ψ1 - ψ2| = 0 := by linarith [abs_nonneg (ψ1 - ψ2)]
  linarith [abs_eq_zero.1 this]

open Classical in
/-- The projection: the zero of `Ψ_h` in `[a - r, a + r]`, if there is one (else `a`). -/
def projRaw (a : ℝ) (h : Hd P) : ℝ :=
  if H : ∃ ψ, |ψ - a| ≤ rr D Q ∧ Psi D Q h ψ = 0 then H.choose else a

lemma projRaw_spec (hc : Q.c = -1) {a : ℝ} {h : Hd P} (hh : ‖h - rotH P a Q.q0‖ ≤ sg D Q) :
    |projRaw D Q a h - a| ≤ rr D Q ∧ Psi D Q h (projRaw D Q a h) = 0 := by
  unfold projRaw
  rw [dif_pos (exists_root D Q hc hh)]
  exact (exists_root D Q hc hh).choose_spec

lemma projRaw_eq (hc : Q.c = -1) {a b : ℝ} {h : Hd P} (hh : ‖h - rotH P a Q.q0‖ ≤ sg D Q)
    (hb : |b - a| ≤ rr D Q) (hz : Psi D Q h b = 0) : projRaw D Q a h = b := by
  have := projRaw_spec D Q hc hh
  exact root_unique D Q hc hh this.1 hb this.2 hz

lemma projRaw_self (hc : Q.c = -1) (a : ℝ) : projRaw D Q a (rotH P a Q.q0) = a := by
  have hs := (sg_pos D Q).le
  refine projRaw_eq D Q hc (by simpa using hs) (by simpa using (rr_pos D Q).le) ?_
  simp [Psi]

lemma projRaw_lip (hc : Q.c = -1) {a : ℝ} {h h' : Hd P} (hh : ‖h - rotH P a Q.q0‖ ≤ sg D Q)
    (hh' : ‖h' - rotH P a Q.q0‖ ≤ sg D Q) :
    |projRaw D Q a h - projRaw D Q a h'| ≤ (2 * ‖D.v0 1‖) * ‖h - h'‖ := by
  obtain ⟨b1, z1⟩ := projRaw_spec D Q hc hh
  obtain ⟨b2, z2⟩ := projRaw_spec D Q hc hh'
  set b := projRaw D Q a h
  set b' := projRaw D Q a h'
  have hm := mono D Q hc hh b1 b2
  rw [z1] at hm
  have e : Psi D Q h b' = D.pCLM (-1) b' (h - h') := by
    have : Psi D Q h' b' = D.pCLM (-1) b' (h' - rotH P b' Q.q0) := rfl
    simp only [Psi] at z2 ⊢
    rw [show h - rotH P b' Q.q0 = (h - h') + (h' - rotH P b' Q.q0) by abel, map_add, z2, add_zero]
  have hb : |D.pCLM (-1) b' (h - h')| ≤ ‖D.v0 1‖ * ‖h - h'‖ := by
    have := D.norm_pCLM_le b' (h - h')
    rwa [Real.norm_eq_abs] at this
  rw [e] at hm
  set y := D.pCLM (-1) b' (h - h')
  have h4 : b - b' = -(0 - y - (b - b')) + -y := by ring
  have h3 : |b - b'| ≤ |b - b'| / 2 + |y| := by
    calc |b - b'| = |-(0 - y - (b - b')) + -y| := by rw [← h4]
      _ ≤ |-(0 - y - (b - b'))| + |-y| := abs_add_le _ _
      _ = |0 - y - (b - b')| + |y| := by rw [abs_neg, abs_neg]
      _ ≤ _ := by linarith
  linarith

lemma projRaw_fix (hc : Q.c = -1) (a : ℝ) (h : Hd P)
    (hh : ‖h - rotH P (projRaw D Q a h) Q.q0‖ ≤ sg D Q) :
    projRaw D Q (projRaw D Q a h) h = projRaw D Q a h := by
  by_cases H : ∃ ψ, |ψ - a| ≤ rr D Q ∧ Psi D Q h ψ = 0
  · have hb : |projRaw D Q a h - a| ≤ rr D Q ∧ Psi D Q h (projRaw D Q a h) = 0 := by
      unfold projRaw; rw [dif_pos H]; exact H.choose_spec
    exact projRaw_eq D Q hc hh (by simpa using (rr_pos D Q).le) hb.2
  · have : projRaw D Q a h = a := by unfold projRaw; rw [dif_neg H]
    rw [this]; exact this

/-- The constant of the first-order expansion (Lemma C.1). -/
def Cp1 : ℝ :=
  2 * ‖D.v0 1‖ * ‖D.v0 2‖ * (1 + 2 * ‖D.v0 1‖ * ‖Q.b0‖) + 12 * ‖D.v0 1‖ ^ 3 * ‖Q.c0‖

lemma Cp1_nonneg : 0 ≤ Cp1 D Q := by unfold Cp1; positivity

/-- **Lemma C.1** (`lem:first order projM`): `proj_M(q_ψ + h) = ψ + p_ψ(h) + O(‖h‖²)`. -/
lemma first_order (hc : Q.c = -1) (ψ : ℝ) (h : Hd P) (hh : ‖h‖ ≤ sg D Q) :
    |projRaw D Q ψ (rotH P ψ Q.q0 + h) - ψ - (-(D.pCLM (-1) ψ h))| ≤ Cp1 D Q * ‖h‖ ^ 2 := by
  set H := rotH P ψ Q.q0 + h with hH
  have hHq : ‖H - rotH P ψ Q.q0‖ = ‖h‖ := by rw [hH, add_sub_cancel_left]
  have hHs : ‖H - rotH P ψ Q.q0‖ ≤ sg D Q := by rw [hHq]; exact hh
  obtain ⟨b1, z1⟩ := projRaw_spec D Q hc hHs
  set b := projRaw D Q ψ H
  have hl' : |b - ψ| ≤ 2 * ‖D.v0 1‖ * ‖h‖ := by
    have := projRaw_lip D Q hc hHs (h' := rotH P ψ Q.q0) (by simpa using (sg_pos D Q).le)
    rw [projRaw_self D Q hc, hHq] at this
    simpa [sub_zero] using this
  have hd := Psi_diff D Q hc H b ψ
  have hPsiψ : Psi D Q H ψ = D.pCLM (-1) ψ h := by
    simp only [Psi]; rw [hH, add_sub_cancel_left]
  rw [z1, hPsiψ] at hd
  have e : |0 - D.pCLM (-1) ψ h - (b - ψ)| = |b - ψ - -(D.pCLM (-1) ψ h)| := by
    rw [← abs_neg]; congr 1; ring
  rw [e] at hd
  refine hd.trans ?_
  have hq : ‖H - rotH P b Q.q0‖ ≤ ‖h‖ + ‖Q.b0‖ * |b - ψ| := by
    have e : H - rotH P b Q.q0 = h + (rotH P ψ Q.q0 - rotH P b Q.q0) := by rw [hH]; abel
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    refine (norm_rotH_q_sub_le Q ψ b).trans ?_
    rw [abs_sub_comm]
  set X := |b - ψ|
  have hV := norm_nonneg (D.v0 1)
  have hL := norm_nonneg (D.v0 2)
  have hC := norm_nonneg Q.c0
  have hB := norm_nonneg Q.b0
  have hn := norm_nonneg h
  have hX0 : 0 ≤ X := abs_nonneg _
  have sq : (b - ψ) ^ 2 = X ^ 2 := (sq_abs _).symm
  rw [sq]
  have s1 : ‖D.v0 2‖ * X * ‖H - rotH P b Q.q0‖ ≤
      ‖D.v0 2‖ * (2 * ‖D.v0 1‖ * ‖h‖) * (‖h‖ + ‖Q.b0‖ * (2 * ‖D.v0 1‖ * ‖h‖)) := by
    gcongr
    exact hq.trans (by gcongr)
  have s2 : 3 * ‖D.v0 1‖ * ‖Q.c0‖ * X ^ 2 ≤ 3 * ‖D.v0 1‖ * ‖Q.c0‖ * (2 * ‖D.v0 1‖ * ‖h‖) ^ 2 := by
    gcongr
  have e2 : ‖D.v0 2‖ * (2 * ‖D.v0 1‖ * ‖h‖) * (‖h‖ + ‖Q.b0‖ * (2 * ‖D.v0 1‖ * ‖h‖)) +
      3 * ‖D.v0 1‖ * ‖Q.c0‖ * (2 * ‖D.v0 1‖ * ‖h‖) ^ 2 = Cp1 D Q * ‖h‖ ^ 2 := by
    unfold Cp1; ring
  linarith

/-- Joint Lipschitz-type bound in `h` across nearby hints: for `|a' - a| ≤ r/2` and both points in
their tubes, `|proj_{a'}(h') - proj_a(h)| ≤ 2‖v₀‖ ‖h' - h‖`. -/
lemma projRaw_cross (hc : Q.c = -1) {a a' : ℝ} {h h' : Hd P} (hh : ‖h - rotH P a Q.q0‖ ≤ sg D Q)
    (hh' : ‖h' - rotH P a' Q.q0‖ ≤ sg D Q) (ha : |a' - a| ≤ rr D Q / 2) :
    |projRaw D Q a' h' - projRaw D Q a h| ≤ (2 * ‖D.v0 1‖) * ‖h' - h‖ := by
  obtain ⟨b1, z1⟩ := projRaw_spec D Q hc hh
  obtain ⟨b2, z2⟩ := projRaw_spec D Q hc hh'
  set b := projRaw D Q a h
  set b' := projRaw D Q a' h'
  have hl : |b - a| ≤ rr D Q / 2 := by
    have := projRaw_lip D Q hc hh (h' := rotH P a Q.q0) (by simpa using (sg_pos D Q).le)
    rw [projRaw_self D Q hc] at this
    have h3 := V_sg D Q
    have h4 : ‖h - rotH P a Q.q0‖ * ‖D.v0 1‖ ≤ sg D Q * ‖D.v0 1‖ :=
      mul_le_mul_of_nonneg_right hh (norm_nonneg _)
    have : |b - a| ≤ 2 * ‖D.v0 1‖ * ‖h - rotH P a Q.q0‖ := this
    nlinarith [norm_nonneg (D.v0 1), norm_nonneg (h - rotH P a Q.q0)]
  have hb : |b - a'| ≤ rr D Q := by
    calc |b - a'| = |(b - a) + (a - a')| := by ring_nf
      _ ≤ |b - a| + |a - a'| := abs_add_le _ _
      _ ≤ rr D Q / 2 + rr D Q / 2 := by rw [abs_sub_comm a a']; linarith
      _ = rr D Q := by ring
  have hm := mono D Q hc hh' b2 hb
  rw [z2] at hm
  have e : Psi D Q h' b = D.pCLM (-1) b (h' - h) := by
    simp only [Psi] at z1 ⊢
    rw [show h' - rotH P b Q.q0 = (h' - h) + (h - rotH P b Q.q0) by abel, map_add, z1, add_zero]
  have hbd : |D.pCLM (-1) b (h' - h)| ≤ ‖D.v0 1‖ * ‖h' - h‖ := by
    have := D.norm_pCLM_le b (h' - h)
    rwa [Real.norm_eq_abs] at this
  rw [e] at hm
  set y := D.pCLM (-1) b (h' - h)
  have h4 : b' - b = -(0 - y - (b' - b)) + -y := by ring
  have h3 : |b' - b| ≤ |b' - b| / 2 + |y| := by
    calc |b' - b| = |-(0 - y - (b' - b)) + -y| := by rw [← h4]
      _ ≤ |-(0 - y - (b' - b))| + |-y| := abs_add_le _ _
      _ = |0 - y - (b' - b)| + |y| := by rw [abs_neg, abs_neg]
      _ ≤ _ := by linarith
  linarith

/-- `proj` is continuous on the closed tube `{‖h - q_a‖ ≤ σ}` (jointly in `(a, h)`). -/
lemma projRaw_continuousOn (hc : Q.c = -1) :
    ContinuousOn (fun p : ℝ × Hd P => projRaw D Q p.1 p.2)
      {p : ℝ × Hd P | ‖p.2 - rotH P p.1 Q.q0‖ ≤ sg D Q} := by
  rintro ⟨a, h⟩ hm
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hr := rr_pos D Q
  have hV := norm_nonneg (D.v0 1)
  refine ⟨min (rr D Q / 2) (ε / (2 * ‖D.v0 1‖ + 1)), lt_min (by positivity) (by positivity), ?_⟩
  rintro ⟨a', h'⟩ hm' hd
  have hd1 : dist a' a < min (rr D Q / 2) (ε / (2 * ‖D.v0 1‖ + 1)) :=
    lt_of_le_of_lt (by simp only [Prod.dist_eq]; exact le_max_left _ _) hd
  have hd2 : dist h' h < min (rr D Q / 2) (ε / (2 * ‖D.v0 1‖ + 1)) :=
    lt_of_le_of_lt (by simp only [Prod.dist_eq]; exact le_max_right _ _) hd
  have h1 := projRaw_cross D Q hc (a := a) (a' := a') (h := h) (h' := h') hm hm'
    (by rw [← Real.dist_eq]; exact (hd1.trans_le (min_le_left _ _)).le)
  rw [Real.dist_eq]
  refine lt_of_le_of_lt h1 ?_
  rw [dist_eq_norm] at hd2
  have := hd2.trans_le (min_le_right _ _)
  rw [lt_div_iff₀ (by positivity)] at this
  nlinarith [norm_nonneg (h' - h)]

end ProjCon

open ProjCon in
/-- The truncated projection: `projRaw` on the tube `‖h - q_a‖ ≤ σ`, and the hint `a` outside
(so that `proj` is Borel measurable, `measurable_projFn_comp`). -/
def projFn (D : ProfileData P) (Q : SmoothQ D) (a : ℝ) (h : Hd P) : ℝ := by
  classical
  exact if ‖h - rotH P a Q.q0‖ ≤ sg D Q then projRaw D Q a h else a

open ProjCon in
lemma projFn_of_le (D : ProfileData P) (Q : SmoothQ D) {a : ℝ} {h : Hd P}
    (hh : ‖h - rotH P a Q.q0‖ ≤ sg D Q) : projFn D Q a h = projRaw D Q a h := by
  unfold projFn; rw [if_pos hh]

open ProjCon in
lemma projFn_of_not_le (D : ProfileData P) (Q : SmoothQ D) {a : ℝ} {h : Hd P}
    (hh : ¬ ‖h - rotH P a Q.q0‖ ≤ sg D Q) : projFn D Q a h = a := by
  unfold projFn; rw [if_neg hh]

open ProjCon in
/-- **Measurability of the projection along a continuous parametrisation**: for any second
countable `Y` and continuous `Φ : Y → Hd P`, `(a, y) ↦ proj_a(Φ y)` is Borel measurable. -/
theorem measurable_projFn_comp (D : ProfileData P) (Q : SmoothQ D) (hc : Q.c = -1)
    {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y] {Φ : Y → Hd P} (hΦ : Continuous Φ) :
    Measurable fun p : ℝ × Y => projFn D Q p.1 (Φ p.2) := by
  classical
  have hq : Continuous fun ψ : ℝ => rotH P ψ Q.q0 := by
    refine (LipschitzWith.of_dist_le_mul (K := ‖Q.b0‖₊) fun x y => ?_).continuous
    rw [dist_eq_norm, Real.dist_eq, coe_nnnorm]
    exact norm_rotH_q_sub_le Q x y
  set G : Set (ℝ × Y) := {p | ‖Φ p.2 - rotH P p.1 Q.q0‖ ≤ sg D Q} with hG
  have hGc : IsClosed G :=
    isClosed_le ((hΦ.comp continuous_snd).sub (hq.comp continuous_fst)).norm continuous_const
  have hfun : (fun p : ℝ × Y => projFn D Q p.1 (Φ p.2)) =
      G.piecewise (fun p => projRaw D Q p.1 (Φ p.2)) (fun p => p.1) := by
    funext p
    by_cases hp : p ∈ G
    · rw [Set.piecewise_eq_of_mem _ _ _ hp]; exact projFn_of_le D Q hp
    · rw [Set.piecewise_eq_of_notMem _ _ _ hp]; exact projFn_of_not_le D Q hp
  rw [hfun]
  refine ContinuousOn.measurable_piecewise ?_ continuous_fst.continuousOn hGc.measurableSet
  have h := projRaw_continuousOn D Q hc
  have hmap : ContinuousOn (fun p : ℝ × Y => (p.1, Φ p.2)) G :=
    (continuous_fst.prodMk (hΦ.comp continuous_snd)).continuousOn
  exact h.comp hmap (fun p hp => hp)

open ProjCon in
/-- **Lemma 2.8, concrete**: the projection data of the circle `M = {R_ψ q_0}`, with
`p_ψ = -pCLM(-1) ψ` (the projection is truncated off the tube, see `projFn`). -/
def projData (D : ProfileData P) (Q : SmoothQ D) (hc : Q.c = -1) : ProjData (Hd P) where
  q := fun ψ => rotH P ψ Q.q0
  p := fun ψ u => -(D.pCLM (-1) ψ u)
  proj := projFn D Q
  σ := sg D Q
  σ_pos := sg_pos D Q
  Cproj := 2 * ‖D.v0 1‖
  Cproj_nonneg := by positivity
  proj_spec := fun a h hh => by
    rw [projFn_of_le D Q hh]
    have := (projRaw_spec D Q hc hh).2
    simp only [Psi] at this
    show -(D.pCLM (-1) (projRaw D Q a h) (h - rotH P (projRaw D Q a h) Q.q0)) = 0
    rw [this, neg_zero]
  proj_lip := fun a h h' hh hh' => by
    rw [projFn_of_le D Q hh, projFn_of_le D Q hh']; exact projRaw_lip D Q hc hh hh'
  proj_fix := fun a h hh => by
    by_cases ha : ‖h - rotH P a Q.q0‖ ≤ sg D Q
    · rw [projFn_of_le D Q ha] at hh ⊢
      rw [projFn_of_le D Q hh]; exact projRaw_fix D Q hc a h hh
    · rw [projFn_of_not_le D Q ha] at hh ⊢
      rw [projFn_of_not_le D Q ha]

open ProjCon in
theorem projData_firstOrder (D : ProfileData P) (Q : SmoothQ D) (hc : Q.c = -1) :
    Scheme.FirstOrder (projData D Q hc) (Cp1 D Q) := fun ψ h hh => by
  have h1 : ‖(rotH P ψ Q.q0 + h) - rotH P ψ Q.q0‖ ≤ sg D Q := by
    rwa [add_sub_cancel_left]
  show |projFn D Q ψ (rotH P ψ Q.q0 + h) - ψ - (-(D.pCLM (-1) ψ h))| ≤ Cp1 D Q * ‖h‖ ^ 2
  rw [projFn_of_le D Q h1]
  exact first_order D Q hc ψ h hh

open ProjCon in
/-- `proj_M(q_a) = a` (consistency of the hint at a point of `M`). -/
theorem projData_proj_q (D : ProfileData P) (Q : SmoothQ D) (hc : Q.c = -1) (a : ℝ) :
    (projData D Q hc).proj a ((projData D Q hc).q a) = a := by
  show projFn D Q a (rotH P a Q.q0) = a
  rw [projFn_of_le D Q (by simpa using (sg_pos D Q).le)]
  exact projRaw_self D Q hc a

end Kuramoto
