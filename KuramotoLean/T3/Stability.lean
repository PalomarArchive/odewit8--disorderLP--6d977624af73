module

public import KuramotoLean.T3.WellPosed
public import KuramotoLean.Approach
public import KuramotoLean.SmallArith
public import KuramotoLean.PhaseExpansion

/-!
# Nonlinear stability and asymptotic phase for the McKean–Vlasov PDE (T3-2)

Luçon–Poquet, Prop. 2.9 and §7 step 1 (deterministic part); [21] Thm 2.2.
-/

@[expose] public section

noncomputable section

namespace Kuramoto
namespace T3

open Set MeasureTheory

variable {P : Params} {δ r : ℝ} {hr : SelfCons P δ r} (LA : LinearAt P δ r hr)

namespace Stab

/-- Smallness radius `ε*`: all the conditions of `HalfSmall` (with `η = 0`) and the tube. -/
def cQ : ℝ := LA.K.CL * (LA.K.T + 2 * Real.sqrt LA.K.T) * LA.K.CR * (2 * LA.K.CL) ^ 2

lemma cQ_nonneg : 0 ≤ cQ LA := by
  have := LA.K.one_le_CL; have := LA.K.CR_nonneg; have := LA.K.one_le_T
  unfold cQ; positivity

def epsStar : ℝ :=
  min (min (LA.K.r0 / (2 * LA.K.CL)) (Mcf LA.K / (cQ LA + 1)))
    (min (1 / (8 * (K2cf LA.K + 1))) (LA.pd.σ / (2 * LA.K.CL)))

lemma Mcf_pos : 0 < Mcf LA.K := by
  have := LA.K.one_le_CL; have := LA.K.CP_pos
  unfold Mcf; exact lt_min (by linarith) (by positivity)

lemma K2cf_nonneg : 0 ≤ K2cf LA.K := by
  have := LA.K.Crec_nonneg; have := LA.K.CP_pos
  unfold K2cf; positivity

lemma epsStar_pos : 0 < epsStar LA := by
  have := LA.K.one_le_CL; have := LA.K.CP_pos; have := LA.K.r0_pos
  have := Mcf_pos LA; have := cQ_nonneg LA; have := K2cf_nonneg LA; have := LA.pd.σ_pos
  unfold epsStar
  refine lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by positivity))

lemma halfSmall_le {ε : ℝ} (hε : 0 < ε) (h : ε ≤ epsStar LA) : LA.K.HalfSmall ε 0 := by
  have hCL := LA.K.one_le_CL
  have h1 : ε ≤ LA.K.r0 / (2 * LA.K.CL) := h.trans ((min_le_left _ _).trans (min_le_left _ _))
  have h2 : ε ≤ Mcf LA.K / (cQ LA + 1) := h.trans ((min_le_left _ _).trans (min_le_right _ _))
  have h3 : ε ≤ 1 / (8 * (K2cf LA.K + 1)) := h.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hK2 := K2cf_nonneg LA
  refine halfSmall_of_bounds LA.K hε le_rfl ?_ ?_ ?_
  · rw [le_div_iff₀ (by positivity)] at h1; linarith
  · have hc := cQ_nonneg LA
    have hM := Mcf_pos LA
    rw [le_div_iff₀ (by positivity)] at h2
    have e : LA.K.Q ε 0 = cQ LA * ε * ε := by
      unfold BlockConsts.Q cQ; ring
    rw [e]
    nlinarith
  · rw [le_div_iff₀ (by positivity)] at h3
    nlinarith

/-- The radius of the PDE ball used for all blocks. -/
def r0S : ℝ := 8 * LA.K.CL ^ 2 * epsStar LA

lemma r0S_pos : 0 < r0S LA := by
  have := LA.K.one_le_CL; have := epsStar_pos LA
  unfold r0S; positivity

lemma r0S_half : r0S LA / (2 * (2 * LA.K.CL)) = 2 * LA.K.CL * epsStar LA := by
  have : LA.K.CL ≠ 0 := by have := LA.K.one_le_CL; positivity
  unfold r0S; field_simp; ring

/-- `g` on `[0,b]` is `q_ψ + R_ψ u` for a mild solution `u` (frame-`0` solution of the PDE around
`q_0` with datum `R_{-ψ}(x - q_ψ)`): the solution of the PDE started from `x`, written in the frame
of the phase `ψ`. -/
def BlockSol (ψ : ℝ) (x : Hd P) (g : ℝ → Hd P) (b : ℝ) : Prop :=
  ∃ u, (setting LA (r0S LA) (r0S_pos LA)).MildOn (rotH P (-ψ) (x - rotH P ψ LA.Q.q0)) u b ∧
    (setting LA (r0S LA) (r0S_pos LA)).InBall u b ∧
    ∀ t ∈ Icc 0 b, g t = rotH P ψ LA.Q.q0 + rotH P ψ (u t)

lemma pCLM_zero_of {ψ : ℝ} {x : Hd P} (hp : LA.pd.p ψ (x - rotH P ψ LA.Q.q0) = 0) :
    LA.I.prof.pCLM (-1) ψ (rotH P ψ (rotH P (-ψ) (x - rotH P ψ LA.Q.q0))) = 0 := by
  rw [rotH_cancel']
  have := LA.pd_p ψ (x - rotH P ψ LA.Q.q0)
  rw [this] at hp
  exact neg_eq_zero.1 hp

/-- Bounds in a block: `‖g_t - q_ψ‖ < 2 C_L ε` and `‖g_T - q_ψ‖ ≤ 3ε/(8 C_P)`. -/
theorem block_bounds {ψ : ℝ} {x : Hd P} {g : ℝ → Hd P} {ε : ℝ} (hε : 0 < ε)
    (hεs : ε ≤ epsStar LA) (hx : ‖x - rotH P ψ LA.Q.q0‖ ≤ ε)
    (hp : LA.pd.p ψ (x - rotH P ψ LA.Q.q0) = 0) (hg : BlockSol LA ψ x g LA.K.T) :
    (∀ t ∈ Icc 0 LA.K.T, ‖g t - rotH P ψ LA.Q.q0‖ < 2 * LA.K.CL * ε) ∧
      ‖g LA.K.T - rotH P ψ LA.Q.q0‖ ≤ 3 * ε / (8 * LA.K.CP) := by
  obtain ⟨u, hm, hb, hgu⟩ := hg
  have hT0 : 0 ≤ LA.K.T := by linarith [LA.K.one_le_T]
  have hHS := halfSmall_le LA hε hεs
  let B := toMildBlockOn LA (r0S_pos LA) ψ 0 LA.K.T hT0 le_rfl le_rfl hm hb (pCLM_zero_of LA hp)
  have h0 : ‖B.ν 0‖ ≤ ε := by
    show ‖rotH P ψ (u 0)‖ ≤ ε
    rw [MildSetting.MildOn.zero hm hT0, norm_rotH, norm_rotH]; exact hx
  have e : ∀ t ∈ Icc 0 LA.K.T, g t - rotH P ψ LA.Q.q0 = B.ν t := fun t ht => by
    rw [hgu t ht]; show _ = rotH P ψ (u t); abel
  refine ⟨fun t ht => ?_, ?_⟩
  · rw [e t ht]; exact MildBlockOn.norm_lt B hHS.toSmall h0 t ht
  · rw [e _ ⟨hT0, le_rfl⟩]
    exact MildBlockOn.norm_end_le_half B rfl hHS h0

/-- **Existence of a block** of length `T` from any datum within `ε*` of `q_ψ` with `p_ψ = 0`:
the maximal solution cannot blow up (leave the ball) before `T`, by the a priori bound. -/
theorem block_exists {ψ : ℝ} {x : Hd P} (hx : ‖x - rotH P ψ LA.Q.q0‖ ≤ epsStar LA)
    (hp : LA.pd.p ψ (x - rotH P ψ LA.Q.q0) = 0) :
    ∃ g : ℝ → Hd P, g 0 = x ∧ BlockSol LA ψ x g LA.K.T := by
  have hCL := LA.K.one_le_CL
  have hε := epsStar_pos LA
  have hT0 : 0 ≤ LA.K.T := by linarith [LA.K.one_le_T]
  have hHS := halfSmall_le LA hε le_rfl
  have hu0 : ‖rotH P (-ψ) (x - rotH P ψ LA.Q.q0)‖ ≤ r0S LA / (2 * (2 * LA.K.CL)) := by
    rw [r0S_half, norm_rotH]; nlinarith
  obtain ⟨Tm, u, hTm, hex, -, hcont⟩ := pde_maximal LA (r0S_pos LA) hu0
  have hlt : ENNReal.ofReal LA.K.T < Tm := by
    by_contra hnot
    rw [not_lt] at hnot
    have hne : Tm ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hnot
    have h0Tm : ENNReal.ofReal 0 < Tm :=
      by rw [ENNReal.ofReal_zero]; exact lt_of_lt_of_le (ENNReal.ofReal_pos.2 (MildSetting.aStar_pos _)) hTm
    obtain ⟨t, ht0, htm, hbig⟩ := hcont hne 0 h0Tm
    have htK : t ≤ LA.K.T := (ENNReal.ofReal_le_ofReal_iff hT0).1 (htm.le.trans hnot)
    obtain ⟨hm, hb⟩ := hex t ht0.le htm
    let B := toMildBlockOn LA (r0S_pos LA) ψ 0 t ht0.le htK le_rfl hm hb (pCLM_zero_of LA hp)
    have h0 : ‖B.ν 0‖ ≤ epsStar LA := by
      show ‖rotH P ψ (u 0)‖ ≤ _
      rw [MildSetting.MildOn.zero hm ht0.le, norm_rotH, norm_rotH]; exact hx
    have := MildBlockOn.norm_lt B hHS.toSmall h0 t ⟨ht0.le, le_rfl⟩
    have e : ‖B.ν t‖ = ‖u t‖ := norm_rotH P ψ (u t)
    rw [e] at this
    rw [r0S_half] at hbig
    linarith
  obtain ⟨hm, hb⟩ := hex LA.K.T hT0 hlt
  refine ⟨fun t => rotH P ψ LA.Q.q0 + rotH P ψ (u t), ?_, u, hm, hb, fun t _ => rfl⟩
  show rotH P ψ LA.Q.q0 + rotH P ψ (u 0) = x
  rw [MildSetting.MildOn.zero hm hT0, rotH_cancel']; abel

/-- **Re-centring step** (phase jump and `decomp_nu0`): if `x`, `y` are `σ`-close to `q_ψ`, and
`ψ = proj_ψ x`, then with `ψ' = proj_ψ y`: `|ψ' - ψ| ≤ C_proj(‖y-q_ψ‖+‖x-q_ψ‖)` and
`‖y - q_{ψ'}‖ ≤ C_P‖y-q_ψ‖ + C_rec(‖y-q_ψ‖+‖x-q_ψ‖)²`. -/
theorem recentre {ψ : ℝ} {x y : Hd P} (hx : ‖x - rotH P ψ LA.Q.q0‖ ≤ LA.pd.σ)
    (hy : ‖y - rotH P ψ LA.Q.q0‖ ≤ LA.pd.σ) (hfix : LA.pd.proj ψ x = ψ) :
    |LA.pd.proj ψ y - ψ| ≤ LA.pd.Cproj * (‖y - rotH P ψ LA.Q.q0‖ + ‖x - rotH P ψ LA.Q.q0‖) ∧
    LA.pd.p (LA.pd.proj ψ y) (y - rotH P (LA.pd.proj ψ y) LA.Q.q0) = 0 ∧
    ‖y - rotH P (LA.pd.proj ψ y) LA.Q.q0‖ ≤
      LA.K.CP * ‖y - rotH P ψ LA.Q.q0‖ + LA.K.Crec *
        (‖y - rotH P ψ LA.Q.q0‖ + ‖x - rotH P ψ LA.Q.q0‖) ^ 2 := by
  have hx' : ‖x - LA.pd.q ψ‖ ≤ LA.pd.σ := by rw [LA.pd_q]; exact hx
  have hy' : ‖y - LA.pd.q ψ‖ ≤ LA.pd.σ := by rw [LA.pd_q]; exact hy
  set a := ‖x - rotH P ψ LA.Q.q0‖ with ha_def
  set b := ‖y - rotH P ψ LA.Q.q0‖ with hb_def
  have ha : 0 ≤ a := norm_nonneg _
  have hb : 0 ≤ b := norm_nonneg _
  have hj : |LA.pd.proj ψ y - ψ| ≤ LA.pd.Cproj * (b + a) := by
    have := LA.pd.proj_lip ψ y x hy' hx'
    rw [hfix] at this
    refine this.trans (mul_le_mul_of_nonneg_left ?_ LA.pd.Cproj_nonneg)
    calc ‖y - x‖ = ‖(y - rotH P ψ LA.Q.q0) - (x - rotH P ψ LA.Q.q0)‖ := by congr 1; abel
      _ ≤ b + a := norm_sub_le _ _
  have hsp := LA.pd.proj_spec ψ y hy'
  rw [LA.pd_q] at hsp
  refine ⟨hj, hsp, ?_⟩
  set ψ' := LA.pd.proj ψ y with hψ'
  have hspec : LA.I.prof.pCLM (-1) ψ' (y - rotH P ψ' LA.Q.q0) = 0 := by
    rw [LA.pd_p] at hsp
    exact neg_eq_zero.1 hsp
  have key : LA.I.prof.Ps (-1) ψ' (y - rotH P ψ' LA.Q.q0) = y - rotH P ψ' LA.Q.q0 := by
    rw [ProfileData.Ps_apply, hspec, zero_smul, sub_zero]
  have hν' : y - rotH P ψ' LA.Q.q0 = LA.I.prof.Ps (-1) ψ'
      (rotH P ψ LA.Q.q0 + (y - rotH P ψ LA.Q.q0) - rotH P ψ' LA.Q.q0) := by
    rw [show rotH P ψ LA.Q.q0 + (y - rotH P ψ LA.Q.q0) - rotH P ψ' LA.Q.q0 =
      y - rotH P ψ' LA.Q.q0 by abel, key]
  rw [hν']
  have hrc := Ps_recentre LA.I.prof LA.Q ψ' ψ (y - rotH P ψ LA.Q.q0)
  have hL := LA.I.prof.LPs_nonneg
  have hc := LA.I.prof.CPs_nonneg
  have hC := LA.pd.Cproj_nonneg
  have hD0 := abs_nonneg (ψ' - ψ)
  have s1 : LA.I.prof.LPs * |ψ' - ψ| * b ≤ LA.I.prof.LPs * LA.pd.Cproj * (a + b) ^ 2 := by
    calc _ ≤ LA.I.prof.LPs * (LA.pd.Cproj * (b + a)) * b := by gcongr
      _ ≤ LA.I.prof.LPs * (LA.pd.Cproj * (b + a)) * (a + b) := by gcongr; linarith
      _ = _ := by ring
  have s2 : 3 * LA.I.prof.CPs * ‖LA.Q.c0‖ * |ψ' - ψ| ^ 2 ≤
      3 * LA.I.prof.CPs * ‖LA.Q.c0‖ * LA.pd.Cproj ^ 2 * (a + b) ^ 2 := by
    have : |ψ' - ψ| ^ 2 ≤ (LA.pd.Cproj * (b + a)) ^ 2 := pow_le_pow_left₀ hD0 hj 2
    calc _ ≤ 3 * LA.I.prof.CPs * ‖LA.Q.c0‖ * (LA.pd.Cproj * (b + a)) ^ 2 := by gcongr
      _ = _ := by ring
  have s3 : LA.I.prof.CPs * b ≤ LA.K.CP * b := by gcongr; exact LA.hCP
  have s4 : LA.K.Crec * (b + a) ^ 2 ≥ (LA.I.prof.LPs * LA.pd.Cproj +
      3 * LA.I.prof.CPs * ‖LA.Q.c0‖ * LA.pd.Cproj ^ 2) * (a + b) ^ 2 := by
    rw [add_comm b a]; gcongr; exact LA.hCrec
  rw [abs_sub_comm] at s1 s2 hrc
  nlinarith

/-! ### The iteration over blocks -/

/-- A state: the current phase `ψ` and the datum `x = p_{T_n}`. -/
def Good (s : ℝ × Hd P) : Prop :=
  ‖s.2 - rotH P s.1 LA.Q.q0‖ ≤ epsStar LA ∧ LA.pd.p s.1 (s.2 - rotH P s.1 LA.Q.q0) = 0

open Classical in
/-- The solution on one block (chosen by `block_exists`; arbitrary off the good states). -/
def blk (s : ℝ × Hd P) : ℝ → Hd P :=
  if h : Good LA s then Classical.choose (block_exists LA h.1 h.2) else fun _ => s.2

lemma blk_spec {s : ℝ × Hd P} (h : Good LA s) :
    blk LA s 0 = s.2 ∧ BlockSol LA s.1 s.2 (blk LA s) LA.K.T := by
  unfold blk
  simp only [h, ↓reduceDIte]
  exact Classical.choose_spec (block_exists LA h.1 h.2)

/-- The next state: the phase is re-projected at the end of the block. -/
def nxt (s : ℝ × Hd P) : ℝ × Hd P :=
  (LA.pd.proj s.1 (blk LA s LA.K.T), blk LA s LA.K.T)

variable (ψ0 : ℝ) (p0 : Hd P)

/-- The initial state: `ψ_0 = proj_{ψ} p_0`. -/
def s0 : ℝ × Hd P := (LA.pd.proj ψ0 p0, p0)

/-- The state `(ψ_n, p_{T_n})` after `n` blocks. -/
def st (n : ℕ) : ℝ × Hd P := (nxt LA)^[n] (s0 LA ψ0 p0)

lemma st_succ (n : ℕ) : st LA ψ0 p0 (n + 1) = nxt LA (st LA ψ0 p0 n) :=
  Function.iterate_succ_apply' _ _ _

/-- The invariant of the halving scheme (`‖ν_{n,0}‖ ≤ h_1/2^n`, `p_{ψ_n}(ν_{n,0}) = 0`,
`ψ_n = proj_{ψ_n}(p_{T_n})`). -/
structure Inv (h1 : ℝ) (n : ℕ) : Prop where
  small : ‖(st LA ψ0 p0 n).2 - rotH P (st LA ψ0 p0 n).1 LA.Q.q0‖ ≤ h1 / 2 ^ n
  spec : LA.pd.p (st LA ψ0 p0 n).1 ((st LA ψ0 p0 n).2 - rotH P (st LA ψ0 p0 n).1 LA.Q.q0) = 0
  fix : LA.pd.proj (st LA ψ0 p0 n).1 (st LA ψ0 p0 n).2 = (st LA ψ0 p0 n).1

/-- The constant `h_1 = (1 + C_q C_proj) h`. -/
def h1of (h : ℝ) : ℝ := (1 + ‖LA.Q.b0‖ * LA.pd.Cproj) * h

lemma h1of_pos {h : ℝ} (hh : 0 < h) : 0 < h1of LA h := by
  have := LA.pd.Cproj_nonneg
  unfold h1of; positivity

lemma le_h1of {h : ℝ} (hh : 0 < h) : h ≤ h1of LA h := by
  have := LA.pd.Cproj_nonneg
  unfold h1of; nlinarith [mul_nonneg (norm_nonneg LA.Q.b0) this]

lemma epsStar_le_sigma : epsStar LA ≤ LA.pd.σ := by
  have hCL := LA.K.one_le_CL
  have h : epsStar LA ≤ LA.pd.σ / (2 * LA.K.CL) :=
    (min_le_right _ _).trans (min_le_right _ _)
  refine h.trans ?_
  rw [div_le_iff₀ (by positivity)]
  nlinarith [LA.pd.σ_pos]

lemma two_CL_eps_le_sigma : 2 * LA.K.CL * epsStar LA ≤ LA.pd.σ := by
  have hCL := LA.K.one_le_CL
  have h : epsStar LA ≤ LA.pd.σ / (2 * LA.K.CL) :=
    (min_le_right _ _).trans (min_le_right _ _)
  rwa [le_div_iff₀ (by positivity), mul_comm] at h

theorem inv_zero {h : ℝ} (hh : 0 < h) (h1 : h1of LA h ≤ epsStar LA)
    (hp0 : ‖p0 - rotH P ψ0 LA.Q.q0‖ ≤ h) : Inv LA ψ0 p0 (h1of LA h) 0 := by
  have hσ := epsStar_le_sigma LA
  have hh1 := le_h1of LA hh
  have hp0σ : ‖p0 - LA.pd.q ψ0‖ ≤ LA.pd.σ := by rw [LA.pd_q]; linarith
  set ψ' := LA.pd.proj ψ0 p0 with hψ'
  have hjump : |ψ' - ψ0| ≤ LA.pd.Cproj * h := by
    have := LA.pd.proj_lip ψ0 p0 (LA.pd.q ψ0) hp0σ (by simpa using LA.pd.σ_pos.le)
    rw [LA.pd_proj_q] at this
    refine this.trans (mul_le_mul_of_nonneg_left ?_ LA.pd.Cproj_nonneg)
    rw [LA.pd_q]; exact hp0
  have hsmall : ‖p0 - rotH P ψ' LA.Q.q0‖ ≤ h1of LA h := by
    have hl := norm_rotH_q_sub_le LA.Q ψ0 ψ'
    calc ‖p0 - rotH P ψ' LA.Q.q0‖
        = ‖(p0 - rotH P ψ0 LA.Q.q0) + (rotH P ψ0 LA.Q.q0 - rotH P ψ' LA.Q.q0)‖ := by
          congr 1; abel
      _ ≤ ‖p0 - rotH P ψ0 LA.Q.q0‖ + ‖rotH P ψ0 LA.Q.q0 - rotH P ψ' LA.Q.q0‖ := norm_add_le _ _
      _ ≤ h + ‖LA.Q.b0‖ * (LA.pd.Cproj * h) := by
          rw [abs_sub_comm] at hjump
          have := mul_le_mul_of_nonneg_left hjump (norm_nonneg LA.Q.b0)
          linarith
      _ = _ := by unfold h1of; ring
  have hs : ‖p0 - LA.pd.q ψ'‖ ≤ LA.pd.σ := by rw [LA.pd_q]; linarith
  refine ⟨?_, ?_, ?_⟩
  · simpa [st, s0] using hsmall
  · have := LA.pd.proj_spec ψ0 p0 hp0σ
    simpa [st, s0, LA.pd_q] using this
  · show LA.pd.proj ψ' p0 = ψ'
    exact LA.pd.proj_fix ψ0 p0 hs

/-- **One block of the halving scheme** (deterministic `halving_bound`): the invariant propagates,
the solution stays `2 C_L ε`-close to `q_{ψ_n}`, and the phase moves by `≲ ε`. -/
theorem inv_succ {h1 : ℝ} (hh1 : 0 < h1) (h1s : h1 ≤ epsStar LA) {n : ℕ}
    (hI : Inv LA ψ0 p0 h1 n) :
    Inv LA ψ0 p0 h1 (n + 1) ∧
    (∀ t ∈ Icc 0 LA.K.T, ‖blk LA (st LA ψ0 p0 n) t - rotH P (st LA ψ0 p0 n).1 LA.Q.q0‖ <
      2 * LA.K.CL * (h1 / 2 ^ n)) ∧
    |(st LA ψ0 p0 (n + 1)).1 - (st LA ψ0 p0 n).1| ≤
      LA.pd.Cproj * (1 + 3 / (8 * LA.K.CP)) * (h1 / 2 ^ n) := by
  have hCL := LA.K.one_le_CL
  have hCP := LA.K.CP_pos
  have hσ := epsStar_le_sigma LA
  set ε := h1 / 2 ^ n with hε
  have hεpos : 0 < ε := by positivity
  have hεle : ε ≤ h1 := by
    rw [hε, div_le_iff₀ (by positivity)]
    have : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    nlinarith
  have hεs : ε ≤ epsStar LA := hεle.trans h1s
  set s := st LA ψ0 p0 n with hs
  have hgood : Good LA s := ⟨hI.small.trans hεs, hI.spec⟩
  obtain ⟨hb0, hsol⟩ := blk_spec LA hgood
  obtain ⟨hlt, hend⟩ := block_bounds LA hεpos hεs hI.small hI.spec hsol
  have hT0 : LA.K.T ∈ Icc 0 LA.K.T := ⟨by linarith [LA.K.one_le_T], le_rfl⟩
  have hHS := halfSmall_le LA hεpos hεs
  have hσ2 := two_CL_eps_le_sigma LA
  have hyσ : ‖blk LA s LA.K.T - rotH P s.1 LA.Q.q0‖ ≤ LA.pd.σ := by
    have := hlt _ hT0
    have h2 : 2 * LA.K.CL * ε ≤ 2 * LA.K.CL * epsStar LA := by gcongr
    linarith
  have hxσ : ‖s.2 - rotH P s.1 LA.Q.q0‖ ≤ LA.pd.σ := by linarith [hI.small]
  obtain ⟨hj, hsp, hrc⟩ := recentre LA hxσ hyσ hI.fix
  have hnx : st LA ψ0 p0 (n + 1) = (LA.pd.proj s.1 (blk LA s LA.K.T), blk LA s LA.K.T) := by
    rw [st_succ]; rfl
  set y := blk LA s LA.K.T with hy
  set a := ‖s.2 - rotH P s.1 LA.Q.q0‖
  set b := ‖y - rotH P s.1 LA.Q.q0‖
  have ha0 : 0 ≤ a := norm_nonneg _
  have hb0' : 0 ≤ b := norm_nonneg _
  have hsmall : ‖y - rotH P (LA.pd.proj s.1 y) LA.Q.q0‖ ≤ ε / 2 := by
    refine hrc.trans ?_
    have hsq : LA.K.Crec * (b + a) ^ 2 ≤ LA.K.Crec * (3 * ε / (8 * LA.K.CP) + ε) ^ 2 := by
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (add_le_add hend hI.small) 2)
        LA.K.Crec_nonneg
    have hP : LA.K.CP * (3 * ε / (8 * LA.K.CP)) = 3 * ε / 8 := by field_simp
    have hP' : LA.K.CP * b ≤ LA.K.CP * (3 * ε / (8 * LA.K.CP)) := by gcongr
    have := hHS.recentre_half
    linarith
  have hσ' : ‖y - LA.pd.q (LA.pd.proj s.1 y)‖ ≤ LA.pd.σ := by
    rw [LA.pd_q]; linarith
  refine ⟨⟨?_, ?_, ?_⟩, hlt, ?_⟩
  · rw [hnx]
    show ‖y - rotH P (LA.pd.proj s.1 y) LA.Q.q0‖ ≤ h1 / 2 ^ (n + 1)
    rw [pow_succ, ← div_div]; exact hsmall
  · rw [hnx]; exact hsp
  · rw [hnx]
    show LA.pd.proj (LA.pd.proj s.1 y) y = LA.pd.proj s.1 y
    exact LA.pd.proj_fix s.1 y hσ'
  · rw [hnx]
    refine hj.trans ?_
    have h3 : b + a ≤ (1 + 3 / (8 * LA.K.CP)) * ε := by
      have : 3 * ε / (8 * LA.K.CP) = 3 / (8 * LA.K.CP) * ε := by ring
      nlinarith [hI.small, hend]
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h3 LA.pd.Cproj_nonneg

/-! ### The global path -/

/-- The glued path on `[0,∞)`: on `[nT,(n+1)T]` it is the `n`-th block solution. -/
def Pf (t : ℝ) : Hd P :=
  blk LA (st LA ψ0 p0 ⌊t / LA.K.T⌋₊) (t - ⌊t / LA.K.T⌋₊ * LA.K.T)

/-- The PDE solution from `p_0` (constant `p_0` for `t < 0`). -/
def pth (t : ℝ) : Hd P := Pf LA ψ0 p0 (max t 0)

lemma T_pos : 0 < LA.K.T := by linarith [LA.K.one_le_T]

lemma Pf_block (hg : ∀ n, Good LA (st LA ψ0 p0 n)) (n : ℕ) {t : ℝ}
    (ht : t ∈ Icc ((n : ℝ) * LA.K.T) (((n : ℝ) + 1) * LA.K.T)) :
    Pf LA ψ0 p0 t = blk LA (st LA ψ0 p0 n) (t - n * LA.K.T) := by
  have hT := T_pos LA
  have ht0 : 0 ≤ t / LA.K.T := div_nonneg (le_trans (by positivity) ht.1) hT.le
  rcases ht.2.lt_or_eq with hlt | heq
  · have hf : ⌊t / LA.K.T⌋₊ = n := by
      rw [Nat.floor_eq_iff ht0]
      exact ⟨by rw [le_div_iff₀ hT]; exact ht.1, by rw [div_lt_iff₀ hT]; exact hlt⟩
    unfold Pf; rw [hf]
  · have hf : ⌊t / LA.K.T⌋₊ = n + 1 := by
      have : t / LA.K.T = ((n + 1 : ℕ) : ℝ) := by
        rw [heq]; push_cast; field_simp
      rw [this, Nat.floor_natCast]
    unfold Pf; rw [hf]
    have e1 : t - ((n + 1 : ℕ) : ℝ) * LA.K.T = 0 := by rw [heq]; push_cast; ring
    have e2 : t - n * LA.K.T = LA.K.T := by rw [heq]; ring
    rw [e1, e2, (blk_spec LA (hg (n + 1))).1, st_succ]
    rfl

lemma continuousOn_blk {s : ℝ × Hd P} (hs : Good LA s) :
    ContinuousOn (blk LA s) (Icc 0 LA.K.T) := by
  obtain ⟨-, u, hm, -, hgu⟩ := blk_spec LA hs
  have hc : ContinuousOn (fun t => rotH P s.1 LA.Q.q0 + rotH P s.1 (u t)) (Icc 0 LA.K.T) :=
    continuousOn_const.add ((rotH P s.1).continuous.comp_continuousOn hm.1)
  exact hc.congr hgu

theorem pth_continuous (hg : ∀ n, Good LA (st LA ψ0 p0 n)) : Continuous (pth LA ψ0 p0) := by
  have hT := T_pos LA
  have hP : ContinuousOn (Pf LA ψ0 p0) (Ici 0) := by
    have hcov : (⋃ n : ℕ, Icc ((n : ℝ) * LA.K.T) (((n : ℝ) + 1) * LA.K.T)) = Ici 0 := by
      ext t
      simp only [mem_iUnion, mem_Icc, mem_Ici]
      constructor
      · rintro ⟨n, h1, -⟩; exact le_trans (by positivity) h1
      · intro ht
        have ht0 : 0 ≤ t / LA.K.T := div_nonneg ht hT.le
        refine ⟨⌊t / LA.K.T⌋₊, ?_, ?_⟩
        · have := Nat.floor_le ht0
          rwa [le_div_iff₀ hT] at this
        · have := Nat.lt_floor_add_one (t / LA.K.T)
          rw [div_lt_iff₀ hT] at this; exact this.le
    rw [← hcov]
    refine LocallyFinite.continuousOn_iUnion ?_ (fun n => isClosed_Icc) (fun n => ?_)
    · intro t
      refine ⟨Iio (t + 1), Iio_mem_nhds (by linarith), ?_⟩
      refine (Set.finite_Iic ⌈(t + 1) / LA.K.T⌉₊).subset ?_
      intro n hn
      obtain ⟨x, hx1, hx2⟩ := hn
      simp only [mem_Iic]
      have h2 : (n : ℝ) ≤ (t + 1) / LA.K.T := by
        rw [le_div_iff₀ hT]; have := hx1.1; have := hx2.out; linarith
      exact_mod_cast h2.trans (Nat.le_ceil _)
    · have h1 : ContinuousOn (fun t => blk LA (st LA ψ0 p0 n) (t - n * LA.K.T))
          (Icc ((n : ℝ) * LA.K.T) (((n : ℝ) + 1) * LA.K.T)) := by
        refine (continuousOn_blk LA (hg n)).comp (continuousOn_id.sub continuousOn_const) ?_
        intro t ht
        exact ⟨by linarith [ht.1], by nlinarith [ht.2]⟩
      exact h1.congr fun t ht => Pf_block LA ψ0 p0 hg n ht
  exact hP.comp_continuous (continuous_id.max continuous_const) (fun t => le_max_right _ _)

/-! ### Phases, exponential convergence -/

/-- `θ_0(p_0)`: the limit of the block phases `ψ_n`. -/
def θlim : ℝ := Filter.limUnder Filter.atTop (fun n => (st LA ψ0 p0 n).1)

/-- The geometric constant of the phase jump. -/
def Cj : ℝ := LA.pd.Cproj * (1 + 3 / (8 * LA.K.CP))

lemma Cj_nonneg : 0 ≤ Cj LA := by
  have := LA.pd.Cproj_nonneg; have := LA.K.CP_pos
  unfold Cj; positivity

variable {ψ0 p0}

theorem inv_all {h : ℝ} (hh : 0 < h) (h1 : h1of LA h ≤ epsStar LA)
    (hp0 : ‖p0 - rotH P ψ0 LA.Q.q0‖ ≤ h) (n : ℕ) : Inv LA ψ0 p0 (h1of LA h) n := by
  induction n with
  | zero => exact inv_zero LA ψ0 p0 hh h1 hp0
  | succ n ih => exact (inv_succ LA ψ0 p0 (h1of_pos LA hh) h1 ih).1

theorem good_all {h : ℝ} (hh : 0 < h) (h1 : h1of LA h ≤ epsStar LA)
    (hp0 : ‖p0 - rotH P ψ0 LA.Q.q0‖ ≤ h) (n : ℕ) : Good LA (st LA ψ0 p0 n) := by
  have hI := inv_all LA hh h1 hp0 n
  refine ⟨hI.small.trans ?_, hI.spec⟩
  have : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  have hp := h1of_pos LA hh
  calc h1of LA h / 2 ^ n ≤ h1of LA h := div_le_self hp.le this
    _ ≤ _ := h1

theorem phase_tendsto {h : ℝ} (hh : 0 < h) (h1 : h1of LA h ≤ epsStar LA)
    (hp0 : ‖p0 - rotH P ψ0 LA.Q.q0‖ ≤ h) :
    Filter.Tendsto (fun n => (st LA ψ0 p0 n).1) Filter.atTop (nhds (θlim LA ψ0 p0)) ∧
    ∀ n, |(st LA ψ0 p0 n).1 - θlim LA ψ0 p0| ≤ 2 * Cj LA * h1of LA h / 2 ^ n := by
  have hd : ∀ n, dist ((st LA ψ0 p0 n).1) ((st LA ψ0 p0 (n + 1)).1) ≤
      (2 * Cj LA * h1of LA h) / 2 / 2 ^ n := by
    intro n
    have := (inv_succ LA ψ0 p0 (h1of_pos LA hh) h1 (inv_all LA hh h1 hp0 n)).2.2
    rw [Real.dist_eq, abs_sub_comm]
    refine this.trans (le_of_eq ?_)
    unfold Cj; ring
  have hc := cauchySeq_of_le_geometric_two hd
  have ht := hc.tendsto_limUnder
  refine ⟨ht, fun n => ?_⟩
  have := dist_le_of_le_geometric_two_of_tendsto (C := 2 * Cj LA * h1of LA h) hd ht n
  rwa [Real.dist_eq] at this

/-- `2^{-n} ≤ 2 e^{-(log 2/T) t}` for `t ≤ (n+1)T`. -/
lemma two_pow_le_exp {n : ℕ} {t T : ℝ} (hT : 0 < T) (ht : t ≤ ((n : ℝ) + 1) * T) :
    1 / (2 : ℝ) ^ n ≤ 2 * Real.exp (-(Real.log 2 / T * t)) := by
  have e1 : (2 : ℝ) ^ n = Real.exp (n * Real.log 2) := by
    rw [Real.exp_natCast_mul, Real.exp_log two_pos]
  have e2 : 2 * Real.exp (-(Real.log 2 / T * t)) =
      Real.exp (Real.log 2 + -(Real.log 2 / T * t)) := by
    rw [Real.exp_add, Real.exp_log two_pos]
  rw [e1, one_div, ← Real.exp_neg, e2]
  apply Real.exp_le_exp.2
  have hl := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have : Real.log 2 / T * t ≤ ((n : ℝ) + 1) * Real.log 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hT]
    nlinarith
  linarith

/-- The decay constant. -/
def Cdec : ℝ := 2 * (2 * LA.K.CL + 2 * ‖LA.Q.b0‖ * Cj LA) * (1 + ‖LA.Q.b0‖ * LA.pd.Cproj)

/-- The phase-shift constant. -/
def Cph : ℝ := 2 * Cj LA * (1 + ‖LA.Q.b0‖ * LA.pd.Cproj) + LA.pd.Cproj

/-- The exponential rate: halving every block of length `T`. -/
def γ' : ℝ := Real.log 2 / LA.K.T

lemma γ'_pos : 0 < γ' LA := div_pos (Real.log_pos (by norm_num)) (T_pos LA)

lemma Cdec_pos : 0 < Cdec LA := by
  have := LA.K.one_le_CL; have := Cj_nonneg LA; have := LA.pd.Cproj_nonneg
  unfold Cdec; positivity

lemma Cph_nonneg : 0 ≤ Cph LA := by
  have := Cj_nonneg LA; have := LA.pd.Cproj_nonneg
  unfold Cph; positivity

/-- **The path is a PDE solution**: it is continuous, starts at `p_0`, and on every block
`[nT,(n+1)T]` it is `q_{ψ_n} + R_{ψ_n} u` for a mild solution `u` (in the ball) of the PDE around
`q_0`, with the phases `ψ_n` given by re-projection at the end of the blocks. -/
structure IsPDEPath (ψ : ℝ) (p0 : Hd P) (p : ℝ → Hd P) (ψs : ℕ → ℝ) : Prop where
  zero : p 0 = p0
  phase0 : ψs 0 = LA.pd.proj ψ p0
  phase_succ : ∀ n : ℕ, ψs (n + 1) = LA.pd.proj (ψs n) (p (((n : ℝ) + 1) * LA.K.T))
  block : ∀ n : ℕ, BlockSol LA (ψs n) (p ((n : ℝ) * LA.K.T)) (fun s => p ((n : ℝ) * LA.K.T + s))
    LA.K.T

theorem pth_close {h : ℝ} (hh : 0 < h) (h1 : h1of LA h ≤ epsStar LA)
    (hp0 : ‖p0 - rotH P ψ0 LA.Q.q0‖ ≤ h) (n : ℕ) {t : ℝ}
    (ht : t ∈ Icc ((n : ℝ) * LA.K.T) (((n : ℝ) + 1) * LA.K.T)) :
    ‖pth LA ψ0 p0 t - rotH P (st LA ψ0 p0 n).1 LA.Q.q0‖ < 2 * LA.K.CL * (h1of LA h / 2 ^ n) := by
  have hg := good_all LA hh h1 hp0
  have hT := T_pos LA
  have ht0 : 0 ≤ t := le_trans (by positivity) ht.1
  have e : pth LA ψ0 p0 t = blk LA (st LA ψ0 p0 n) (t - n * LA.K.T) := by
    unfold pth; rw [max_eq_left ht0]; exact Pf_block LA ψ0 p0 hg n ht
  rw [e]
  exact (inv_succ LA ψ0 p0 (h1of_pos LA hh) h1 (inv_all LA hh h1 hp0 n)).2.1 _
    ⟨by linarith [ht.1], by nlinarith [ht.2]⟩

theorem pth_decay {h : ℝ} (hh : 0 < h) (h1 : h1of LA h ≤ epsStar LA)
    (hp0 : ‖p0 - rotH P ψ0 LA.Q.q0‖ ≤ h) {t : ℝ} (ht : 0 ≤ t) :
    ‖pth LA ψ0 p0 t - rotH P (θlim LA ψ0 p0) LA.Q.q0‖ ≤
      Cdec LA * Real.exp (-(γ' LA * t)) * h := by
  have hT := T_pos LA
  set n := ⌊t / LA.K.T⌋₊ with hn
  have ht0 : 0 ≤ t / LA.K.T := div_nonneg ht hT.le
  have htn : t ∈ Icc ((n : ℝ) * LA.K.T) (((n : ℝ) + 1) * LA.K.T) := by
    refine ⟨?_, ?_⟩
    · have := Nat.floor_le ht0
      rwa [le_div_iff₀ hT] at this
    · have := Nat.lt_floor_add_one (t / LA.K.T)
      rw [div_lt_iff₀ hT] at this; exact this.le
  have hc := pth_close LA hh h1 hp0 n htn
  obtain ⟨-, hph⟩ := phase_tendsto LA hh h1 hp0
  have hq := norm_rotH_q_sub_le LA.Q (st LA ψ0 p0 n).1 (θlim LA ψ0 p0)
  have hCq := norm_nonneg LA.Q.b0
  have hexp := two_pow_le_exp (n := n) hT htn.2
  have hh1 := h1of_pos LA hh
  have hCL := LA.K.one_le_CL
  have hCj := Cj_nonneg LA
  set X : ℝ := 1 / 2 ^ n with hX
  have hX0 : 0 ≤ X := by positivity
  have hXe : h1of LA h / 2 ^ n = h1of LA h * X := by rw [hX]; ring
  have hph' : |(st LA ψ0 p0 n).1 - θlim LA ψ0 p0| ≤ 2 * Cj LA * h1of LA h * X := by
    refine (hph n).trans (le_of_eq ?_); rw [hX]; ring
  calc ‖pth LA ψ0 p0 t - rotH P (θlim LA ψ0 p0) LA.Q.q0‖
      = ‖(pth LA ψ0 p0 t - rotH P (st LA ψ0 p0 n).1 LA.Q.q0) +
          (rotH P (st LA ψ0 p0 n).1 LA.Q.q0 - rotH P (θlim LA ψ0 p0) LA.Q.q0)‖ := by
        congr 1; abel
    _ ≤ 2 * LA.K.CL * (h1of LA h * X) + ‖LA.Q.b0‖ * (2 * Cj LA * h1of LA h * X) := by
        refine (norm_add_le _ _).trans ?_
        rw [hXe] at hc
        have := mul_le_mul_of_nonneg_left hph' hCq
        linarith
    _ = (2 * LA.K.CL + 2 * ‖LA.Q.b0‖ * Cj LA) * h1of LA h * X := by ring
    _ ≤ (2 * LA.K.CL + 2 * ‖LA.Q.b0‖ * Cj LA) * h1of LA h * (2 * Real.exp (-(γ' LA * t))) := by
        gcongr
        unfold γ'; exact hexp
    _ = Cdec LA * Real.exp (-(γ' LA * t)) * h := by unfold Cdec h1of; ring

theorem θlim_close {h : ℝ} (hh : 0 < h) (h1 : h1of LA h ≤ epsStar LA)
    (hp0 : ‖p0 - rotH P ψ0 LA.Q.q0‖ ≤ h) : |θlim LA ψ0 p0 - ψ0| ≤ Cph LA * h := by
  obtain ⟨-, hph⟩ := phase_tendsto LA hh h1 hp0
  have h0 := hph 0
  have hI0 := inv_zero LA ψ0 p0 hh h1 hp0
  have hσ := epsStar_le_sigma LA
  have hle := le_h1of LA hh
  have hp0σ : ‖p0 - LA.pd.q ψ0‖ ≤ LA.pd.σ := by rw [LA.pd_q]; linarith
  have hjump : |LA.pd.proj ψ0 p0 - ψ0| ≤ LA.pd.Cproj * h := by
    have := LA.pd.proj_lip ψ0 p0 (LA.pd.q ψ0) hp0σ (by simpa using LA.pd.σ_pos.le)
    rw [LA.pd_proj_q] at this
    refine this.trans (mul_le_mul_of_nonneg_left ?_ LA.pd.Cproj_nonneg)
    rw [LA.pd_q]; exact hp0
  have e0 : (st LA ψ0 p0 0).1 = LA.pd.proj ψ0 p0 := rfl
  rw [e0, pow_zero, div_one] at h0
  calc |θlim LA ψ0 p0 - ψ0| = |-(LA.pd.proj ψ0 p0 - θlim LA ψ0 p0) + (LA.pd.proj ψ0 p0 - ψ0)| := by
        congr 1; ring
    _ ≤ |LA.pd.proj ψ0 p0 - θlim LA ψ0 p0| + |LA.pd.proj ψ0 p0 - ψ0| := by
        refine (abs_add_le _ _).trans ?_; rw [abs_neg]
    _ ≤ 2 * Cj LA * h1of LA h + LA.pd.Cproj * h := add_le_add h0 hjump
    _ = Cph LA * h := by unfold Cph h1of; ring

lemma pth_eq_blk (hg : ∀ n, Good LA (st LA ψ0 p0 n)) (n : ℕ) {s : ℝ} (hs : s ∈ Icc 0 LA.K.T) :
    pth LA ψ0 p0 ((n : ℝ) * LA.K.T + s) = blk LA (st LA ψ0 p0 n) s := by
  have hT := T_pos LA
  have hn0 : 0 ≤ (n : ℝ) * LA.K.T := by positivity
  have ht : (n : ℝ) * LA.K.T + s ∈ Icc ((n : ℝ) * LA.K.T) (((n : ℝ) + 1) * LA.K.T) :=
    ⟨by linarith [hs.1], by nlinarith [hs.2]⟩
  unfold pth
  rw [max_eq_left (by linarith [hs.1])]
  rw [Pf_block LA ψ0 p0 hg n ht]
  congr 1; ring

theorem pth_isPath (hg : ∀ n, Good LA (st LA ψ0 p0 n)) :
    IsPDEPath LA ψ0 p0 (pth LA ψ0 p0) (fun n => (st LA ψ0 p0 n).1) where
  zero := by
    have := pth_eq_blk LA hg 0 (s := 0) ⟨le_rfl, (T_pos LA).le⟩
    simp only [Nat.cast_zero, zero_mul, zero_add] at this
    rw [this, (blk_spec LA (hg 0)).1]; rfl
  phase0 := rfl
  phase_succ := fun n => by
    have hT := T_pos LA
    have h1 := pth_eq_blk LA hg n (s := LA.K.T) ⟨hT.le, le_rfl⟩
    have e : (n : ℝ) * LA.K.T + LA.K.T = ((n : ℝ) + 1) * LA.K.T := by ring
    rw [e] at h1
    rw [h1, st_succ]; rfl
  block := fun n => by
    have hT := T_pos LA
    have h0 := pth_eq_blk LA hg n (s := 0) ⟨le_rfl, hT.le⟩
    rw [add_zero, (blk_spec LA (hg n)).1] at h0
    rw [h0]
    obtain ⟨u, hm, hb, hgu⟩ := (blk_spec LA (hg n)).2
    exact ⟨u, hm, hb, fun s hs => by show pth LA ψ0 p0 _ = _; rw [pth_eq_blk LA hg n hs]; exact hgu s hs⟩

/-- **Core stability theorem** (deterministic halving scheme, noise free): for `‖p_0 - q_ψ‖ ≤ h`
with `(1 + C_q C_proj) h ≤ ε*`. -/
theorem core {h : ℝ} (hh : 0 < h) (h1 : h1of LA h ≤ epsStar LA)
    (hp0 : ‖p0 - rotH P ψ0 LA.Q.q0‖ ≤ h) :
    Continuous (pth LA ψ0 p0) ∧
    IsPDEPath LA ψ0 p0 (pth LA ψ0 p0) (fun n => (st LA ψ0 p0 n).1) ∧
    (∀ t, 0 ≤ t → ‖pth LA ψ0 p0 t - rotH P (θlim LA ψ0 p0) LA.Q.q0‖ ≤
      Cdec LA * Real.exp (-(γ' LA * t)) * h) ∧
    |θlim LA ψ0 p0 - ψ0| ≤ Cph LA * h := by
  have hg := good_all LA hh h1 hp0
  exact ⟨pth_continuous LA ψ0 p0 hg, pth_isPath LA hg, fun t ht => pth_decay LA hh h1 hp0 ht,
    θlim_close LA hh h1 hp0⟩

/-- From "for all `h ≥ ε`" to the bound with `ε` itself. -/
lemma le_of_forall_h {x C ε ε₀ : ℝ} (hC : 0 < C) (hε : 0 ≤ ε) (hε₀ : 0 < ε₀) (hεε : ε ≤ ε₀)
    (H : ∀ h, 0 < h → h ≤ ε₀ → ε ≤ h → x ≤ C * h) : x ≤ C * ε := by
  rcases hε.eq_or_lt with h0 | hpos
  · by_contra hx
    push Not at hx
    rw [← h0] at hx
    have hx' : 0 < x := by simpa using hx
    have hm : 0 < min ε₀ (x / (2 * C)) := lt_min hε₀ (by positivity)
    have := H _ hm (min_le_left _ _) (by rw [← h0]; exact hm.le)
    have h2 : C * min ε₀ (x / (2 * C)) ≤ C * (x / (2 * C)) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le
    have h3 : C * (x / (2 * C)) = x / 2 := by field_simp
    linarith
  · exact H ε hpos hεε le_rfl

/-- The smallness radius `ε₀`. -/
def eps0 : ℝ := epsStar LA / (1 + ‖LA.Q.b0‖ * LA.pd.Cproj)

lemma eps0_pos : 0 < eps0 LA := by
  have := epsStar_pos LA; have := LA.pd.Cproj_nonneg
  unfold eps0; positivity

lemma h1of_le {h : ℝ} (hh : h ≤ eps0 LA) : h1of LA h ≤ epsStar LA := by
  have := LA.pd.Cproj_nonneg
  have hp : 0 < 1 + ‖LA.Q.b0‖ * LA.pd.Cproj := by positivity
  unfold eps0 at hh
  rw [le_div_iff₀ hp] at hh
  unfold h1of; linarith

/-- The constant `C` of the final statement. -/
def Cfin : ℝ := Cdec LA + ‖LA.Q.b0‖ * Cph LA + Cph LA + 1

lemma Cfin_pos : 0 < Cfin LA := by
  have := Cdec_pos LA; have := Cph_nonneg LA
  unfold Cfin; positivity

end Stab

open Stab in
/-- **T3-2: nonlinear stability and asymptotic phase** (LP Prop. 2.9 / §7 step 1, deterministic
part; [21] Thm 2.2), by the noise-free halving scheme. There are `ε₀, C, γ' > 0` such that for every
`p_0` with `‖p_0 - q_ψ‖ ≤ ε₀` there is a continuous PDE solution `p` (`IsPDEPath`: blockwise mild
solutions around `q_{ψ_n}`, `ψ_n` the re-projected phases) and a phase `θ_0` with
`‖p_t - q_{θ_0}‖ ≤ C e^{-γ' t} ‖p_0 - q_ψ‖`, `|θ_0 - ψ| ≤ C ‖p_0 - q_ψ‖` and
`‖p_t - q_ψ‖ ≤ C ‖p_0 - q_ψ‖` (the solution stays in the tube). -/
theorem stability : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧
    ∀ (ψ : ℝ) (p0 : Hd P), ‖p0 - rotH P ψ LA.Q.q0‖ ≤ ε₀ →
      ∃ (p : ℝ → Hd P) (θ0 : ℝ) (ψs : ℕ → ℝ), Continuous p ∧ IsPDEPath LA ψ p0 p ψs ∧
        (∀ t, 0 ≤ t → ‖p t - rotH P θ0 LA.Q.q0‖ ≤ C * Real.exp (-(γ * t)) * ‖p0 - rotH P ψ LA.Q.q0‖) ∧
        |θ0 - ψ| ≤ C * ‖p0 - rotH P ψ LA.Q.q0‖ ∧
        (∀ t, 0 ≤ t → ‖p t - rotH P ψ LA.Q.q0‖ ≤ C * ‖p0 - rotH P ψ LA.Q.q0‖) := by
  refine ⟨eps0 LA, eps0_pos LA, Cfin LA, γ' LA, Cfin_pos LA, γ'_pos LA, fun ψ p0 hp0 => ?_⟩
  have hCf := Cfin_pos LA
  have hex : ∀ h, 0 < h → h ≤ eps0 LA → ‖p0 - rotH P ψ LA.Q.q0‖ ≤ h →
      Continuous (pth LA ψ p0) ∧ IsPDEPath LA ψ p0 (pth LA ψ p0) (fun n => (st LA ψ p0 n).1) ∧
      (∀ t, 0 ≤ t → ‖pth LA ψ p0 t - rotH P (θlim LA ψ p0) LA.Q.q0‖ ≤
        Cdec LA * Real.exp (-(γ' LA * t)) * h) ∧ |θlim LA ψ p0 - ψ| ≤ Cph LA * h :=
    fun h hh hle hε => core LA hh (h1of_le LA hle) hε
  have hε0 := norm_nonneg (p0 - rotH P ψ LA.Q.q0)
  have hCd := Cdec_pos LA
  have hCp := Cph_nonneg LA
  have hCq := norm_nonneg LA.Q.b0
  have hcdec : Cdec LA ≤ Cfin LA := by unfold Cfin; nlinarith [mul_nonneg hCq hCp]
  have hcph : Cph LA ≤ Cfin LA := by unfold Cfin; nlinarith [mul_nonneg hCq hCp]
  have hcq : Cdec LA + ‖LA.Q.b0‖ * Cph LA ≤ Cfin LA := by unfold Cfin; linarith
  refine ⟨pth LA ψ p0, θlim LA ψ p0, fun n => (st LA ψ p0 n).1, ?_, ?_, ?_, ?_, ?_⟩
  · by_cases hpos : 0 < ‖p0 - rotH P ψ LA.Q.q0‖
    · exact (hex _ hpos hp0 le_rfl).1
    · have := hex (eps0 LA) (eps0_pos LA) le_rfl hp0
      exact this.1
  · exact (hex (eps0 LA) (eps0_pos LA) le_rfl hp0).2.1
  · intro t ht
    have := le_of_forall_h (x := ‖pth LA ψ p0 t - rotH P (θlim LA ψ p0) LA.Q.q0‖)
      (C := Cdec LA * Real.exp (-(γ' LA * t))) (by positivity) hε0 (eps0_pos LA) hp0
      (fun h hh hle hεh => (hex h hh hle hεh).2.2.1 t ht)
    refine this.trans ?_
    have : Cdec LA * Real.exp (-(γ' LA * t)) ≤ Cfin LA * Real.exp (-(γ' LA * t)) := by gcongr
    nlinarith [mul_nonneg (Real.exp_pos (-(γ' LA * t))).le hε0]
  · have := le_of_forall_h (x := |θlim LA ψ p0 - ψ|) (C := Cph LA + 1) (by linarith) hε0
      (eps0_pos LA) hp0 (fun h hh hle hεh => by
        have := (hex h hh hle hεh).2.2.2; nlinarith)
    refine this.trans ?_
    have h3 : Cph LA + 1 ≤ Cfin LA := by unfold Cfin; nlinarith [mul_nonneg hCq hCp, hCd]
    exact mul_le_mul_of_nonneg_right h3 hε0
  · intro t ht
    have key := le_of_forall_h (x := ‖pth LA ψ p0 t - rotH P ψ LA.Q.q0‖)
      (C := Cdec LA + ‖LA.Q.b0‖ * Cph LA) (by positivity) hε0 (eps0_pos LA) hp0
      (fun h hh hle hεh => by
        obtain ⟨-, -, hd, hph⟩ := hex h hh hle hεh
        have hexp : Real.exp (-(γ' LA * t)) ≤ 1 := by
          rw [Real.exp_le_one_iff]; have := γ'_pos LA; nlinarith
        have h1 := hd t ht
        have h2 := norm_rotH_q_sub_le LA.Q (θlim LA ψ p0) ψ
        calc ‖pth LA ψ p0 t - rotH P ψ LA.Q.q0‖
            ≤ ‖pth LA ψ p0 t - rotH P (θlim LA ψ p0) LA.Q.q0‖ +
              ‖rotH P (θlim LA ψ p0) LA.Q.q0 - rotH P ψ LA.Q.q0‖ := by
              refine le_trans (le_of_eq ?_) (norm_add_le _ _); congr 1; abel
          _ ≤ Cdec LA * Real.exp (-(γ' LA * t)) * h + ‖LA.Q.b0‖ * (Cph LA * h) :=
              add_le_add h1 (h2.trans (mul_le_mul_of_nonneg_left hph hCq))
          _ ≤ (Cdec LA + ‖LA.Q.b0‖ * Cph LA) * h := by
              have : Cdec LA * Real.exp (-(γ' LA * t)) * h ≤ Cdec LA * h := by
                have := hh.le
                calc _ ≤ Cdec LA * 1 * h := by gcongr
                  _ = _ := by ring
              nlinarith)
    refine key.trans ?_
    exact mul_le_mul_of_nonneg_right hcq hε0

open Stab in
/-- **The form needed by `PDETheory.step1`** (deterministic part): `ε₀`, a PDE solution `sol p₀`
with phase `θ₀(p₀)`, and an explicit time `s₁(ε) = max 0 (log(C ε₀/ε)/γ')`, independent of `p₀`, after
which `‖p_{s₁} - q_{θ₀}‖ ≤ ε` (and for all later times). -/
theorem det_step1 : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ (sol : Hd P → ℝ → Hd P) (θ0 : Hd P → ℝ)
    (s1 : Hd P → ℝ → ℝ), (∀ p0 ε, 0 ≤ s1 p0 ε) ∧
    ∀ p0 : Hd P, (∃ ψ, ‖p0 - rotH P ψ LA.Q.q0‖ ≤ ε₀) →
      Continuous (sol p0) ∧ sol p0 0 = p0 ∧
      ∀ ε, 0 < ε → ∀ t, s1 p0 ε ≤ t → ‖sol p0 t - rotH P (θ0 p0) LA.Q.q0‖ ≤ ε := by
  obtain ⟨ε₀, hε₀, C, γ, hC, hγ, H⟩ := stability LA
  have : ∀ p0 : Hd P, ∃ (p : ℝ → Hd P) (θ : ℝ), (∃ ψ, ‖p0 - rotH P ψ LA.Q.q0‖ ≤ ε₀) →
      Continuous p ∧ p 0 = p0 ∧ ∀ t, 0 ≤ t → ‖p t - rotH P θ LA.Q.q0‖ ≤ C * Real.exp (-(γ * t)) * ε₀ := by
    intro p0
    by_cases h : ∃ ψ, ‖p0 - rotH P ψ LA.Q.q0‖ ≤ ε₀
    · obtain ⟨ψ, hψ⟩ := h
      obtain ⟨p, θ, ψs, hc, hp, hd, -, -⟩ := H ψ p0 hψ
      refine ⟨p, θ, fun _ => ⟨hc, hp.zero, fun t ht => (hd t ht).trans ?_⟩⟩
      have := mul_le_mul_of_nonneg_left hψ (mul_nonneg hC.le (Real.exp_pos (-(γ * t))).le)
      linarith
    · exact ⟨fun _ => p0, 0, fun h' => absurd h' h⟩
  choose sol θ0 Hs using this
  refine ⟨ε₀, hε₀, sol, θ0, fun _ ε => max 0 (Real.log (C * ε₀ / ε) / γ), fun _ _ => le_max_left _ _,
    fun p0 hp0 => ⟨(Hs p0 hp0).1, (Hs p0 hp0).2.1, fun ε hε t ht => ?_⟩⟩
  have ht0 : 0 ≤ t := (le_max_left _ _).trans ht
  refine ((Hs p0 hp0).2.2 t ht0).trans ?_
  have hA : 0 < C * ε₀ / ε := by positivity
  have h1 : Real.log (C * ε₀ / ε) ≤ γ * t := by
    have : Real.log (C * ε₀ / ε) / γ ≤ t := (le_max_right _ _).trans ht
    rw [div_le_iff₀ hγ] at this; linarith
  have h2 : Real.exp (-(γ * t)) ≤ ε / (C * ε₀) := by
    have : Real.exp (-(γ * t)) ≤ Real.exp (-Real.log (C * ε₀ / ε)) :=
      Real.exp_le_exp.2 (by linarith)
    rw [Real.exp_neg (Real.log (C * ε₀ / ε)), Real.exp_log hA, inv_div] at this
    exact this
  calc C * Real.exp (-(γ * t)) * ε₀ ≤ C * (ε / (C * ε₀)) * ε₀ := by gcongr
    _ = ε := by field_simp

end T3
end Kuramoto
