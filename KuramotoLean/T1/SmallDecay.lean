module

public import KuramotoLean.T1.PerturbFlow
public import KuramotoLean.T1.UniformBase

/-! # T1-6: decay on the perturbed stable complement -/

@[expose] public section

noncomputable section

open Real Set Filter Topology

namespace Kuramoto.T1

variable {P : Params}

/-- A contraction in one fixed time block gives continuous-time decay on the
invariant kernel of the neutral functional. -/
private theorem block_decay {δ r T M : ℝ} (V : V0Data P δ r) (hT : 0 < T)
    (hM : 0 ≤ M) (hshort : ∀ s ∈ Icc 0 T, ∀ x : Hd P, ‖Tq δ r 0 (-1) s x‖ ≤ M*‖x‖)
    (hblock : ∀ x : Hd P, V.prof.pCLM (-1) 0 x = 0 →
      ‖Tq δ r 0 (-1) T x‖ ≤ exp (-1) * ‖x‖)
    (t : ℝ) (ht : 0 ≤ t) (x : Hd P) (hx : V.prof.pCLM (-1) 0 x = 0) :
    ‖Tq δ r 0 (-1) t x‖ ≤ (M * exp 1) * exp (-(1/T)*t) * ‖x‖ := by
  have hn : ∀ n : ℕ, ‖Tq δ r 0 (-1) (n*T) x‖ ≤ exp (-(n:ℝ)) * ‖x‖ := by
    intro n
    induction n with
    | zero => simp [Tq_zero]
    | succ n ih =>
      have hnT : 0 ≤ (n:ℝ)*T := by positivity
      have hh := hblock (Tq δ r 0 (-1) (n*T) x) ((pCLM_Tq V _ _ hnT x).trans hx)
      have he : ((n.succ : ℕ) : ℝ)*T = T + n*T := by push_cast; ring
      rw [he, Tq_add _ _ _ _ _ _ hT.le hnT, ContinuousLinearMap.comp_apply]
      refine hh.trans ((mul_le_mul_of_nonneg_left ih (exp_pos _).le).trans_eq ?_)
      rw [← mul_assoc, ← exp_add]
      push_cast; ring_nf
  let n := ⌊t/T⌋₊
  have h1 : (n : ℝ)*T ≤ t := (le_div_iff₀ hT).mp (Nat.floor_le (div_nonneg ht hT.le))
  have h2 : t / T < (n : ℝ) + 1 := Nat.lt_floor_add_one _
  have hs : t-n*T ∈ Icc 0 T := ⟨sub_nonneg.mpr h1, by
    have := (div_lt_iff₀ hT).mp h2
    linarith⟩
  have hsplit : Tq (P:=P) δ r 0 (-1) t =
      (Tq δ r 0 (-1) (t-n*T)).comp (Tq δ r 0 (-1) (n*T)) := by
    simpa only [sub_add_cancel] using Tq_add (P:=P) δ r 0 (-1) _ _ hs.1
      (mul_nonneg (Nat.cast_nonneg n) hT.le)
  rw [hsplit, ContinuousLinearMap.comp_apply]
  refine (hshort _ hs _).trans ((mul_le_mul_of_nonneg_left (hn n) hM).trans ?_)
  have he : exp (-(n:ℝ)) ≤ exp 1 * exp (-(1/T)*t) := by
    rw [← exp_add, exp_le_exp]
    linarith only [h2, show -(1/T)*t = -(t/T) by ring]
  calc
    _ ≤ M*((exp 1 * exp (-(1/T)*t))*‖x‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he (norm_nonneg _)) hM
    _ = _ := by ring

/-- On the perturbed complement the *unperturbed* neutral component is
controlled by the change of the left eigenvector in the dual norm. -/
private theorem base_neutral_le (D V : ProfileData P) (x : Hd P)
    (hx : V.pCLM (-1) 0 x = 0) :
    ‖D.P0 (-1) 0 x‖ ≤ ‖D.v0 1 - V.v0 1‖ * ‖D.dq (-1)‖ * ‖x‖ := by
  have hp (A : ProfileData P) : A.pCLM (-1) 0 x = inner ℝ (A.v0 1) x := by
    rw [ProfileData.pCLM_apply, rotH_zero, ContinuousLinearMap.id_apply, re_inner_Hd]
    norm_num
  have hh : D.pCLM (-1) 0 x = inner ℝ (D.v0 1 - V.v0 1) x := by
    rw [inner_sub_left, ← hp V, hx, sub_zero, hp D]
  rw [ProfileData.P0_apply, hh, norm_smul, Real.norm_eq_abs, norm_rotH]
  calc
    _ ≤ (‖D.v0 1 - V.v0 1‖ * ‖x‖) * ‖D.dq (-1)‖ :=
      mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) (norm_nonneg _)
    _ = _ := by ring

/-- Rotation transports the decay estimate from phase zero to every phase. -/
private theorem stable_decay_rotate {δ r g C : ℝ} (V : V0Data P δ r)
    (hdec : ∀ t : ℝ, 0 ≤ t → ∀ x : Hd P, V.prof.pCLM (-1) 0 x = 0 →
      ‖Tq δ r 0 (-1) t x‖ ≤ C * exp (-g*t) * ‖x‖)
    (ψ t : ℝ) (u : Hd P) (ht : 0 ≤ t) :
    ‖Tq δ r ψ (-1) t (V.prof.Ps (-1) ψ u)‖ ≤ C * exp (-g*t) * ‖V.prof.Ps (-1) ψ u‖ := by
  let x := rotH P (-ψ) u
  let y := V.prof.Ps (-1) 0 x
  have hp : rotH P ψ y = V.prof.Ps (-1) ψ u := by
    have h := DFunLike.congr_fun (V.prof.rotH_comp_Ps (-1) ψ) x
    change rotH P ψ y = V.prof.Ps (-1) ψ (rotH P ψ (rotH P (-ψ) u)) at h
    simpa only [rotH_cancel'] using h
  have hy : V.prof.pCLM (-1) 0 y = 0 := by
    change V.prof.pCLM (-1) 0 (x - V.prof.pCLM (-1) 0 x • rotH P 0 (V.prof.dq (-1))) = 0
    rw [map_sub, map_smul, V.prof.pCLM_dq le_rfl, smul_eq_mul, mul_one, sub_self]
  have hrot : Tq δ r ψ (-1) t (rotH P ψ y) = rotH P ψ (Tq δ r 0 (-1) t y) :=
    DFunLike.congr_fun (Tq_rot (P:=P) δ r ψ (-1) t) y
  rw [← hp, hrot, norm_rotH, norm_rotH]
  exact hdec t ht y hy

set_option maxHeartbeats 1500000 in
/-- A common finite-time perturbation bound and the order-|δ| control of the
left mode preserve exponential decay for all sufficiently small disorders. -/
theorem Tq_decay_stBranch (P : Params) (hK : 1 < P.K)
    (L : ℝ) (hL : 0 ≤ L) :
    let B := stBranch P hK
    let D := (SpecEnergy.v0Data_zero P hK).prof
    ∃ η > (0:ℝ), ∃ g > (0:ℝ), ∃ C > (0:ℝ), ∀ δ : ℝ, |δ| < η →
      ∀ V : V0Data P δ (B.rδ δ), ‖V.prof.v0 1 - D.v0 1‖ ≤ L*|δ| →
        ∀ ψ t (u : Hd P), 0 ≤ t →
        ‖Tq δ (B.rδ δ) ψ (-1) t (V.prof.Ps (-1) ψ u)‖ ≤
          C * exp (-g*t) * ‖V.prof.Ps (-1) ψ u‖ := by
  let B := stBranch P hK
  let V₀ := SpecEnergy.v0Data_zero P hK
  let D := V₀.prof
  obtain ⟨g, hg, C, hC, hdec⟩ := SpecEnergy.exists_Tq_Ps_decay_zero P hK
  have hCP : 0 < D.CPs := one_pos.trans_le D.one_le_CPs
  obtain ⟨s, hs, hs'⟩ : ∃ s : ℝ, 0 < s ∧ exp (-s) < exp (-1)/(2*C*D.CPs) := by
    exact ((eventually_gt_atTop 0).and
      (tendsto_exp_neg_atTop_nhds_zero.eventually_lt_const (by positivity))).exists
  let T := s/g
  have hT : 0 < T := div_pos hs hg
  have hzero : (C * exp (-g*T)) * D.CPs ≤ exp (-1)/2 := by
    have he : -g*T = -s := by dsimp [T]; field_simp
    rw [he]
    have := (lt_div_iff₀ (show 0 < 2*C*D.CPs by positivity)).mp hs'
    linarith only [this, show exp (-s) * (2*C*D.CPs) = 2*((C*exp (-s))*D.CPs) by ring]
  obtain ⟨η, hη, A, hA, hf⟩ := Tq_perturbation_stBranch P hK T hT.le
  let M := exp |2 * P.K * B.r₀|
  have hM : 0 < M := exp_pos _
  let F := A + M*L*‖D.dq (-1)‖
  have hF : 0 < F := by dsimp [F]; positivity
  let ρ := min η (min 1 (exp (-1)/(2*F)))
  have hρ : 0 < ρ := lt_min hη (lt_min one_pos (by positivity))
  refine ⟨ρ, hρ, 1/T, by positivity, (A+M)*exp 1, by positivity, fun δ hδ V hv => ?_⟩
  have hδa : |δ| < η := (lt_min_iff.mp hδ).1
  obtain ⟨hδ1, hδ2⟩ := lt_min_iff.mp (lt_min_iff.mp hδ).2
  have hpert : F * |δ| ≤ exp (-1)/2 := by
    have := (lt_div_iff₀ (show 0 < 2*F by positivity)).mp hδ2
    linarith only [this, show |δ| * (2*F) = 2*(F*|δ|) by ring]
  let S := fun t => Tq (P:=P) 0 B.r₀ 0 (-1) t
  let Sδ := fun t => Tq (P:=P) δ (B.rδ δ) 0 (-1) t
  have hdiff (t : ℝ) (ht : t ∈ Icc 0 T) (x : Hd P) :
      ‖Sδ t x‖ ≤ A*|δ| * ‖x‖ + ‖S t x‖ := by
    have hn := ((Sδ t - S t).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right (hf δ hδa t ht) (norm_nonneg x))
    calc
      _ = ‖(Sδ t - S t) x + S t x‖ := by simp
      _ ≤ ‖(Sδ t - S t) x‖ + ‖S t x‖ := norm_add_le _ _
      _ ≤ _ := add_le_add hn le_rfl
  have hshort (t : ℝ) (ht : t ∈ Icc 0 T) (x : Hd P) : ‖Sδ t x‖ ≤ (A+M)*‖x‖ := by
    have hAδ := mul_le_mul_of_nonneg_left hδ1.le hA.le
    rw [mul_one] at hAδ
    exact (hdiff t ht x).trans <| (add_le_add
      (mul_le_mul_of_nonneg_right hAδ (norm_nonneg x))
      (Tq_norm_uniform_zero P hK ht.1 x)).trans_eq (add_mul _ _ _).symm
  have hblock (x : Hd P) (hx : V.prof.pCLM (-1) 0 x = 0) : ‖Sδ T x‖ ≤ exp (-1)*‖x‖ := by
    have hneutral := base_neutral_le D V.prof x hx
    rw [norm_sub_rev (D.v0 1) (V.prof.v0 1)] at hneutral
    have hne : ‖S T (D.P0 (-1) 0 x)‖ ≤ M*((L*|δ|)*‖D.dq (-1)‖*‖x‖) :=
      (Tq_norm_uniform_zero P hK hT.le _).trans (mul_le_mul_of_nonneg_left (hneutral.trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hv (norm_nonneg _))
          (norm_nonneg _))) hM.le)
    have hst : ‖S T (D.Ps (-1) 0 x)‖ ≤ (exp (-1)/2)*‖x‖ := by
      calc
        _ ≤ C * exp (-g*T) * ‖D.Ps (-1) 0 x‖ := hdec V₀ 0 T x hT.le
        _ ≤ C * exp (-g*T) * (D.CPs * ‖x‖) :=
          mul_le_mul_of_nonneg_left (D.norm_Ps_le 0 x) (by positivity)
        _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hzero (norm_nonneg x)
    have hsplit : S T x = S T (D.Ps (-1) 0 x) + S T (D.P0 (-1) 0 x) := by
      rw [← map_add]; congr 1; exact (sub_add_cancel _ _).symm
    have hhalf := mul_le_mul_of_nonneg_right hpert (norm_nonneg x)
    calc
      _ ≤ _ := hdiff T ⟨hT.le,le_rfl⟩ x
      _ ≤ A*|δ| * ‖x‖ + ((exp (-1)/2)*‖x‖ + M*((L*|δ|)*‖D.dq (-1)‖*‖x‖)) := by
        rw [hsplit]; exact add_le_add le_rfl ((norm_add_le _ _).trans (add_le_add hst hne))
      _ = (exp (-1)/2)*‖x‖ + (F*|δ|)*‖x‖ := by dsimp only [F]; ring
      _ ≤ _ := by linarith only [hhalf]
  exact fun ψ t u ht => stable_decay_rotate V (fun t ht x hx =>
    block_decay V hT (add_pos hA hM).le hshort hblock t ht x hx) ψ t u ht

end Kuramoto.T1
