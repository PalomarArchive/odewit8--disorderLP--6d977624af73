module

public import KuramotoLean.T1.SpectrumDecay
public import KuramotoLean.T1.Dual
public import KuramotoLean.MildEquation

/-! # T1-5: uniform base-level bounds and the neutral modes -/

@[expose] public section

noncomputable section

open Real Set

namespace Kuramoto.T1

open SpecEnergy

variable {P : Params}

/-- Rotation covariance of the adjoint follows from duality and unitarity of rotations. -/
theorem Taq_rot_apply (δ r ψ s : ℝ) {t : ℝ} (ht : 0 ≤ t) (u : Hd P) :
    Taq δ r ψ s t (rotH P ψ u) = rotH P ψ (Taq δ r 0 s t u) := by
  apply ext_inner_left ℝ
  intro x
  have hd (φ : ℝ) (a b : Hd P) := Tq_dual δ r φ (-s) ht a b
  simp only [neg_neg] at hd
  rw [← hd, ← real_inner_rotH, ← real_inner_rotH, ← hd]
  have h := DFunLike.congr_fun (Tq_rot (P := P) δ r ψ (-s) t) (rotH P (-ψ) x)
  change Tq δ r ψ (-s) t (rotH P ψ (rotH P (-ψ) x)) =
    rotH P ψ (Tq δ r 0 (-s) t (rotH P (-ψ) x)) at h
  rw [rotH_cancel'] at h
  rw [h, rotH_cancel]

/-- Every stationary translation mode is fixed at every Sobolev level. -/
theorem Tq_dq_fixed {δ r : ℝ} (V : V0Data P δ r) (hr : SelfCons P δ r) (s ψ : ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    Tq δ r ψ s t (rotH P ψ (V.prof.dq s)) = rotH P ψ (V.prof.dq s) := by
  have h := Tq_generator (P := P) δ r ψ s ((smoothPer_dqvec δ (2 * P.K * r)).rot_vec ψ)
    (fun k => integral_deriv_rot (smoothPer_qvec δ (2 * P.K * r) k) ψ)
  rw [funH_Lop_dq δ r hr.momC_qvec s ψ, funH_rot (smoothPer_dqvec δ (2 * P.K * r)) s ψ] at h
  have hi := DualAbs.gen_integral (sgQ δ r ψ s) h ht
  change Tq δ r ψ s t (rotH P ψ (funH P s _ (smoothPer_dqvec δ (2 * P.K * r)))) =
    rotH P ψ (funH P s _ (smoothPer_dqvec δ (2 * P.K * r)))
  simpa only [V0Data.prof, dqfun, sgQ, map_zero, intervalIntegral.integral_zero, add_zero] using hi

/-- An adjoint kernel vector is fixed by the semigroup on every level. -/
theorem Taq_v0_fixed {δ r : ℝ} (V : V0Data P δ r) (s ψ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    Taq δ r ψ s t (rotH P ψ (V.prof.v0 s)) = rotH P ψ (V.prof.v0 s) := by
  rw [Taq_rot_apply _ _ _ _ ht]
  congr 1
  obtain ⟨c, hc⟩ := V.v0fun_ker
  have he : Ladj P δ (rotv P 0 (qvec P δ (2 * P.K * r))) (meanZero V.v0fun) =
      fun k _ => c k := by
    funext k θ
    rw [Nonlin.rotv_zero, ← hc k θ]
    have hd (j) : _root_.deriv (meanZero V.v0fun j) = _root_.deriv (V.v0fun j) := by
      funext a
      change _root_.deriv (fun t => V.v0fun j t - _) a = _
      exact deriv_sub_const _
    simp only [Ladj, hd]
  have h := Taq_generator (P := P) δ r 0 s (meanZero_smooth V.v0fun_smooth)
    (meanZero_integral V.v0fun_smooth)
  rw [funH_meanZero V.v0fun_smooth] at h
  simp only [he, funH_const] at h
  have hi := DualAbs.gen_integral (sgQa δ r 0 s) h ht
  simpa only [V0Data.prof, sgQa, map_zero, intervalIntegral.integral_zero, add_zero] using hi

theorem Taq_P0adj_fixed (P : Params) (hK : 1 < P.K) (s ψ : ℝ) {t : ℝ}
    (ht : 0 ≤ t) (u : Hd P) :
    let r := (stBranch P hK).r₀
    let D := (v0Data_zero P hK).prof
    Taq 0 r ψ s t (D.P0adj s ψ u) = D.P0adj s ψ u := by
  dsimp only
  rw [ProfileData.P0adj_apply, map_smul, Taq_v0_fixed _ _ _ ht]

/-- The neutral part of any normalized left mode is fixed. -/
theorem Taq_P0adj_fixed_of_mode {δ r : ℝ} (V : V0Data P δ r) (s ψ : ℝ) {t : ℝ}
    (ht : 0 ≤ t) (u : Hd P) :
    Taq δ r ψ s t (V.prof.P0adj s ψ u) = V.prof.P0adj s ψ u := by
  rw [ProfileData.P0adj_apply, map_smul, Taq_v0_fixed _ _ _ ht]

/-- Exponential decay of the forward flow on the stable complement at level minus one. -/
abbrev StableDecay {δ r : ℝ} (V : V0Data P δ r) (g C : ℝ) : Prop :=
  ∀ ψ t (x : Hd P), 0 ≤ t →
    ‖Tq δ r ψ (-1) t (V.prof.Ps (-1) ψ x)‖ ≤
      C * exp (-g * t) * ‖V.prof.Ps (-1) ψ x‖

/-- Uniform forward bound from dissipation in the BGP norm. -/
theorem Tq_norm_uniform_zero (P : Params) (hK : 1 < P.K) {t : ℝ} (ht : 0 ≤ t) (u : Hd P) :
    ‖Tq 0 (stBranch P hK).r₀ 0 (-1) t u‖ ≤ exp |2 * P.K * (stBranch P hK).r₀| * ‖u‖ := by
  have h := formBGP_Tq_antitone_stBranch P hK u (show (0 : ℝ) ∈ Ici 0 from le_rfl) ht ht
  simp only [Tq_zero, ContinuousLinearMap.id_apply] at h
  have hh := norm_le_of_formBGP_decay (a := 0) _ _ (by simpa using h)
  simpa using hh

private lemma norm_le_of_inner_bound (y : Hd P) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ x : Hd P, inner ℝ x y ≤ ‖x‖ * M) : ‖y‖ ≤ M := by
  have hh := h y
  rw [real_inner_self_eq_norm_sq, sq] at hh
  by_cases hz : y = 0
  · subst y
    simpa using hM
  exact le_of_mul_le_mul_left hh (norm_pos_iff.mpr hz)

/-- Uniform adjoint bound at the dual base level. -/
theorem Taq_norm_uniform_zero (P : Params) (hK : 1 < P.K) {t : ℝ} (ht : 0 ≤ t) (u : Hd P) :
    ‖Taq 0 (stBranch P hK).r₀ 0 1 t u‖ ≤ exp |2 * P.K * (stBranch P hK).r₀| * ‖u‖ := by
  apply norm_le_of_inner_bound _ (by positivity)
  intro x
  have h := Tq_dual 0 (stBranch P hK).r₀ 0 (-1) ht x u
  norm_num only at h
  rw [← h]
  calc
    _ ≤ _ := real_inner_le_norm _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right (Tq_norm_uniform_zero P hK ht x) (norm_nonneg u)
    _ = _ := by ring

/-- The forward and adjoint neutral projections remove mutually dual modes. -/
private lemma inner_dq_transverse_adj (D : ProfileData P) (ψ : ℝ) (u : Hd P) :
    inner ℝ (rotH P ψ (D.dq (-1))) (u - D.P0adj 1 ψ u) = 0 := by
  let e := rotH P ψ (D.dq (-1))
  have he : D.P0 (-1) ψ e = e := by
    rw [ProfileData.P0_apply, D.pCLM_dq le_rfl, one_smul]
  have h := D.P0adj_adjoint 1 ψ u e
  rw [he, re_inner_Hd, re_inner_Hd, ← real_inner_comm u e, ← real_inner_comm (D.P0adj 1 ψ u) e] at h
  rw [inner_sub_right]
  exact sub_eq_zero.mpr h

/-- Duality transfers all-phase transverse decay to the adjoint. -/
theorem Taq_projected_decay_of_decay {δ r g C : ℝ} (V : V0Data P δ r)
    (hs : SelfCons P δ r) (hC : 0 < C) (hdec : StableDecay V g C) :
    ∃ M > (0 : ℝ), ∀ ψ t (u : Hd P), 0 ≤ t →
      ‖Taq δ r ψ 1 t (u - V.prof.P0adj 1 ψ u)‖ ≤
        M * exp (-g*t) * ‖u - V.prof.P0adj 1 ψ u‖ := by
  let D := V.prof
  have hCP : 0 < D.CPs := one_pos.trans_le D.one_le_CPs
  refine ⟨C * D.CPs, mul_pos hC hCP, fun ψ t u ht => ?_⟩
  let y := u - D.P0adj 1 ψ u
  change ‖Taq δ r ψ 1 t y‖ ≤ C * D.CPs * exp (-g * t) * ‖y‖
  apply norm_le_of_inner_bound _ (by positivity)
  intro x
  have h := Tq_dual δ r ψ (-1) ht x y
  norm_num only at h
  rw [← h]
  have hsplit : inner ℝ (Tq δ r ψ (-1) t (D.Ps (-1) ψ x)) y =
      inner ℝ (Tq δ r ψ (-1) t x) y := by
    change inner ℝ (Tq δ r ψ (-1) t (x - (D.pCLM (-1) ψ x) • rotH P ψ (V.prof.dq (-1)))) y = _
    rw [map_sub, map_smul, Tq_dq_fixed V hs _ _ ht, inner_sub_left,
      real_inner_smul_left, inner_dq_transverse_adj D ψ u, mul_zero, sub_zero]
  rw [← hsplit]
  calc
    _ ≤ _ := real_inner_le_norm _ _
    _ ≤ C * exp (-g * t) * (D.CPs * ‖x‖) * ‖y‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg y)
      exact (hdec ψ t x ht).trans (mul_le_mul_of_nonneg_left (D.norm_Ps_le ψ x) (by positivity))
    _ = _ := by ring

/-- Duality transfers the forward stable decay estimate to the adjoint
complement at level one, with phase-independent constants. -/
theorem Taq_projected_decay_zero (P : Params) (hK : 1 < P.K) :
    let r := (stBranch P hK).r₀
    let D := (v0Data_zero P hK).prof
    ∃ g > (0 : ℝ), ∃ C > (0 : ℝ), ∀ ψ t (u : Hd P), 0 ≤ t →
      ‖Taq 0 r ψ 1 t (u - D.P0adj 1 ψ u)‖ ≤
        C * exp (-g * t) * ‖u - D.P0adj 1 ψ u‖ := by
  let r := (stBranch P hK).r₀
  let V := v0Data_zero P hK
  obtain ⟨g, hg, C, hC, hdec⟩ := exists_Tq_Ps_decay_zero P hK
  obtain ⟨hδ, _, _, h0, hsc, _⟩ := stBranch_spec P hK
  have hs := hsc 0 ⟨by linarith, hδ⟩
  rw [h0] at hs
  exact ⟨g, hg, Taq_projected_decay_of_decay V hs hC (hdec V)⟩

/-- Adding the fixed neutral part gives a global level-minus-one bound. -/
theorem Tq_bound_of_decay {δ r g C : ℝ} (V : V0Data P δ r) (hs : SelfCons P δ r)
    (hg : 0 < g) (hC : 0 < C) (hd : StableDecay V g C) :
    ∃ M > (0 : ℝ), ∀ t : ℝ, 0 ≤ t → ∀ x : Hd P, ‖Tq δ r 0 (-1) t x‖ ≤ M * ‖x‖ := by
  let D := V.prof
  let N := ‖D.v0 1‖ * ‖D.dq (-1)‖
  have hn : 0 ≤ N := by dsimp [N]; positivity
  have hCP : 0 < D.CPs := one_pos.trans_le D.one_le_CPs
  refine ⟨C*D.CPs + N, by positivity, fun t ht x => ?_⟩
  let u := D.pCLM (-1) 0 x • rotH P 0 (D.dq (-1))
  have hsplit : D.Ps (-1) 0 x + u = x := sub_add_cancel _ _
  have hu : Tq δ r 0 (-1) t u = u := by
    dsimp only [u]; rw [map_smul, Tq_dq_fixed V hs _ _ ht]
  have hnu : ‖u‖ ≤ N * ‖x‖ := by
    dsimp only [u, N]
    rw [norm_smul, norm_rotH]
    exact (mul_le_mul_of_nonneg_right (D.norm_pCLM_le 0 x) (norm_nonneg _)).trans_eq (by ring)
  have he : exp (-g*t) ≤ 1 := exp_le_one_iff.mpr (by nlinarith)
  calc
    ‖Tq δ r 0 (-1) t x‖ = ‖Tq δ r 0 (-1) t (D.Ps (-1) 0 x) + u‖ := by
      conv_lhs => rw [← hsplit, map_add, hu]
    _ ≤ _ := norm_add_le _ _
    _ ≤ C * exp (-g*t) * ‖D.Ps (-1) 0 x‖ + N * ‖x‖ := add_le_add (hd 0 t x ht) hnu
    _ ≤ C * 1 * (D.CPs * ‖x‖) + N * ‖x‖ := by gcongr; exact D.norm_Ps_le 0 x
    _ = _ := by ring

/-- Transfer a uniform phase-zero bound to the dual space. -/
theorem Taq_bound_of_forward (δ r M : ℝ) (hM : 0 < M)
    (hb : ∀ t : ℝ, 0 ≤ t → ∀ x : Hd P, ‖Tq δ r 0 (-1) t x‖ ≤ M*‖x‖)
    {t : ℝ} (ht : 0 ≤ t) (u : Hd P) : ‖Taq δ r 0 1 t u‖ ≤ M*‖u‖ := by
  apply norm_le_of_inner_bound _ (by positivity)
  intro x
  have h := Tq_dual δ r 0 (-1) ht x u
  norm_num only at h
  rw [← h]
  exact (real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_right (hb t ht x)
    (norm_nonneg u)).trans_eq (by ring))

/-- The neutral coefficient is conserved at every level. -/
theorem pCLM_Tq {δ r : ℝ} (V : V0Data P δ r) (s ψ : ℝ) {t : ℝ} (ht : 0 ≤ t) (u : Hd P) :
    V.prof.pCLM s ψ (Tq δ r ψ s t u) = V.prof.pCLM s ψ u := by
  simp only [ProfileData.pCLM_apply, re_inner_Hd]
  rw [real_inner_comm (Tq _ _ _ _ _ u), Tq_dual _ _ _ _ ht,
    Taq_v0_fixed V (-s) ψ ht, real_inner_comm]

/-- At dual levels the semigroup preserves both summands of the adjoint splitting. -/
theorem Taq_comm_P0adj {δ r : ℝ} (V : V0Data P δ r) (hr : SelfCons P δ r)
    (s ψ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (Taq δ r ψ s t).comp (V.prof.P0adj s ψ) = (V.prof.P0adj s ψ).comp (Taq δ r ψ s t) := by
  ext u : 1
  simp only [ContinuousLinearMap.comp_apply, ProfileData.P0adj_apply, map_smul,
    Taq_v0_fixed V s ψ ht, re_inner_Hd]
  have h := Tq_dual δ r ψ (-s) ht (rotH P ψ (V.prof.dq (-s))) u
  rw [neg_neg, Tq_dq_fixed V hr (-s) ψ ht] at h
  rw [h]

end Kuramoto.T1
