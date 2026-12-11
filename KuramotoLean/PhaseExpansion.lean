module

public import KuramotoLean.SchemeBounds
public import KuramotoLean.LinearInputs

/-!
# Prop. 5.2 (`prop:expansion_psi`): discharging `hrec` and `hdec` (block E3)

Luçon–Poquet, arXiv:1505.00497, §5 and App. C. Everything is pathwise.

* `Taylor`: `‖R_ψ a - R_ψ' a - (ψ-ψ') R_ψ' a'‖ ≤ 3 |ψ-ψ'|² ‖a''‖` on smooth vectors.
* `hrec_of_inputs`: the re-centring bound `hrec` of `Scheme.scheme_bound` (`decomp_nu0` and
  `eq:bound_delta_psi`).
* `hdec_of_mild`: `decom ppsinu` from the mild equation.
* `phase_expansion`: the asymptotic assembly (single `O(N^{-1/4+2ζ})` statement).
-/

@[expose] public section

noncomputable section

namespace Kuramoto

open Set

/-! ### Second-order bound for rotations of smooth vectors -/

lemma norm_exp_taylor_le (x : ℝ) :
    ‖Complex.exp (Complex.I * x) - 1 - Complex.I * x‖ ≤ 3 * x ^ 2 := by
  by_cases hx : |x| ≤ 1
  · have h := Complex.norm_exp_sub_one_sub_id_le (x := Complex.I * x) (by simpa using hx)
    have e : ‖Complex.I * (x : ℂ)‖ ^ 2 = x ^ 2 := by simp
    nlinarith [sq_nonneg x]
  · push Not at hx
    have h1 : ‖Complex.exp (Complex.I * x) - 1 - Complex.I * x‖ ≤ 1 + 1 + |x| := by
      have t1 := norm_sub_le (Complex.exp (Complex.I * x) - 1) (Complex.I * x)
      have t2 := norm_sub_le (Complex.exp (Complex.I * x)) 1
      have t3 : ‖Complex.exp (Complex.I * (x:ℂ))‖ = 1 := Complex.norm_exp_I_mul_ofReal x
      have t4 : ‖Complex.I * (x:ℂ)‖ = |x| := by simp
      simp only [norm_one] at t2
      linarith
    have h2 : |x| ≤ x ^ 2 := by nlinarith [sq_abs x, abs_nonneg x]
    nlinarith

lemma norm_rot_taylor_le (ψ ψ' : ℝ) (a b c : L2) (hb : ∀ n, b n = (-(Complex.I * freq n)) * a n)
    (hc : ∀ n, c n = (-(Complex.I * freq n)) * b n) :
    ‖rot ψ a - rot ψ' a - ((ψ - ψ' : ℝ) : ℂ) • rot ψ' b‖ ≤ 3 * |ψ - ψ'| ^ 2 * ‖c‖ := by
  have h3 : (0:ℝ) ≤ 3 * |ψ - ψ'| ^ 2 := by positivity
  refine lp.norm_le_of_tsum_le (p := 2) (by norm_num) (by positivity) ?_
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [mul_pow, norm_sq_eq_tsum c, ← tsum_mul_left]
  refine (summable_norm_sq _).tsum_le_tsum (fun n => ?_) ((summable_norm_sq c).mul_left _)
  have key : ‖(rot ψ a - rot ψ' a - ((ψ - ψ' : ℝ) : ℂ) • rot ψ' b) n‖ ≤
      3 * |ψ - ψ'| ^ 2 * ‖c n‖ := by
    have e : (rot ψ a - rot ψ' a - ((ψ - ψ' : ℝ) : ℂ) • rot ψ' b) n =
        Complex.exp (((-(freq n * ψ')) : ℝ) * Complex.I) * (a n) *
          (Complex.exp (Complex.I * ((-(freq n * (ψ - ψ')) : ℝ) : ℂ)) - 1
            - Complex.I * ((-(freq n * (ψ - ψ')) : ℝ) : ℂ)) := by
      have : (rot ψ a - rot ψ' a - ((ψ - ψ' : ℝ) : ℂ) • rot ψ' b) n =
          rot ψ a n - rot ψ' a n - ((ψ - ψ' : ℝ) : ℂ) * rot ψ' b n := rfl
      rw [this, rot_apply, rot_apply, rot_apply, hb n]
      have : Complex.exp (((-(freq n * ψ)) : ℝ) * Complex.I) =
          Complex.exp (((-(freq n * ψ')) : ℝ) * Complex.I) *
            Complex.exp (Complex.I * ((-(freq n * (ψ - ψ')) : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [this]; push_cast; ring
    rw [e, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    have ec : ‖c n‖ = freq n ^ 2 * ‖a n‖ := by
      rw [hc n, hb n, ← mul_assoc, norm_mul, norm_mul, norm_neg, norm_mul, Complex.norm_I,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (freq_pos n)]
      simp
      left; ring
    have t := norm_exp_taylor_le (-(freq n * (ψ - ψ')))
    rw [ec]
    calc ‖a n‖ * _ ≤ ‖a n‖ * (3 * (-(freq n * (ψ - ψ'))) ^ 2) := by gcongr
      _ = _ := by rw [neg_sq, mul_pow, sq_abs]; ring
  calc _ ≤ (3 * |ψ - ψ'| ^ 2 * ‖c n‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) key 2
    _ = _ := mul_pow _ _ _

variable {P : Params}

lemma norm_rotH_taylor_le (ψ ψ' : ℝ) (a b c : Hd P)
    (hb : ∀ k n, WithLp.ofLp b k n = (-(Complex.I * freq n)) * WithLp.ofLp a k n)
    (hc : ∀ k n, WithLp.ofLp c k n = (-(Complex.I * freq n)) * WithLp.ofLp b k n) :
    ‖rotH P ψ a - rotH P ψ' a - ((ψ - ψ' : ℝ) : ℂ) • rotH P ψ' b‖ ≤ 3 * |ψ - ψ'| ^ 2 * ‖c‖ := by
  have h3 : (0:ℝ) ≤ 3 * |ψ - ψ'| ^ 2 := by positivity
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  have := norm_rot_taylor_le ψ ψ' (WithLp.ofLp a k) (WithLp.ofLp b k) (WithLp.ofLp c k)
    (hb k) (hc k)
  have e : (rotH P ψ a - rotH P ψ' a - ((ψ - ψ' : ℝ) : ℂ) • rotH P ψ' b) k =
      rot ψ (WithLp.ofLp a k) - rot ψ' (WithLp.ofLp a k)
        - ((ψ - ψ' : ℝ) : ℂ) • rot ψ' (WithLp.ofLp b k) := rfl
  rw [e]
  calc _ ≤ (3 * |ψ - ψ'| ^ 2 * ‖WithLp.ofLp c k‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) this 2
    _ = _ := mul_pow _ _ _

/-! ### The projection `P^s_ψ` (block C5) -/

namespace ProfileData

variable (D : ProfileData P)

lemma Ps_apply (s ψ : ℝ) (u : Hd P) :
    D.Ps s ψ u = u - D.pCLM s ψ u • rotH P ψ (D.dq s) := by
  simp [Ps, P0_apply]

lemma dq_coeff (k : Idx P.d) (n : ℕ) :
    WithLp.ofLp (D.dq 0) k n = freq n * WithLp.ofLp (D.dq (-1)) k n := by
  have h := congrArg (fun w : Hd P => WithLp.ofLp w k n) (D.dq_incl 0 (-1) (by norm_num))
  simp only [inclH, mapH_apply, incl, mult_apply] at h
  have hf := freq_pos n
  rw [← h]
  have e : freq n ^ (-1 - (0:ℝ)) = (freq n)⁻¹ := by
    rw [show -1 - (0:ℝ) = (-1 : ℝ) by ring, Real.rpow_neg_one]
  rw [e]
  have : (freq n : ℂ) ≠ 0 := by exact_mod_cast hf.ne'
  push_cast
  field_simp

/-- `‖p_ψ‖ ≤ ‖v_0‖` (level `-1`): rotations are isometries. -/
lemma norm_pCLM_le (ψ : ℝ) (u : Hd P) : ‖D.pCLM (-1) ψ u‖ ≤ ‖D.v0 1‖ * ‖u‖ := by
  rw [pCLM_apply, Real.norm_eq_abs]
  refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  rw [neg_neg, norm_rotH]

/-- The constant `C_P` bounding `‖P^s_ψ‖` (level `-1`). -/
def CPs : ℝ := 1 + ‖D.v0 1‖ * ‖D.dq (-1)‖

/-- The Lipschitz constant of `ψ ↦ P^s_ψ` (level `-1`), cf. `norm_pCLM_sub_le`. -/
def LPs : ℝ := ‖D.v0 2‖ * ‖D.dq (-1)‖ + ‖D.v0 1‖ * ‖D.dq 0‖

lemma CPs_nonneg : 0 ≤ D.CPs := by unfold CPs; positivity
lemma LPs_nonneg : 0 ≤ D.LPs := by unfold LPs; positivity

lemma norm_Ps_le (ψ : ℝ) (u : Hd P) : ‖D.Ps (-1) ψ u‖ ≤ D.CPs * ‖u‖ := by
  rw [Ps_apply]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_rotH, CPs]
  have := D.norm_pCLM_le ψ u
  have h2 : ‖D.pCLM (-1) ψ u‖ * ‖D.dq (-1)‖ ≤ ‖D.v0 1‖ * ‖u‖ * ‖D.dq (-1)‖ := by gcongr
  nlinarith

/-- Lipschitz dependence of `P^s_ψ` on `ψ` ("smoothness of `ψ ↦ P^s_ψ`"). -/
lemma norm_Ps_sub_le (ψ ψ' : ℝ) (u : Hd P) :
    ‖D.Ps (-1) ψ u - D.Ps (-1) ψ' u‖ ≤ D.LPs * |ψ - ψ'| * ‖u‖ := by
  have e : D.Ps (-1) ψ u - D.Ps (-1) ψ' u =
      -((D.pCLM (-1) ψ u - D.pCLM (-1) ψ' u) • rotH P ψ (D.dq (-1)) +
        D.pCLM (-1) ψ' u • (rotH P ψ (D.dq (-1)) - rotH P ψ' (D.dq (-1)))) := by
    rw [Ps_apply, Ps_apply, smul_sub, sub_smul]; abel
  rw [e, norm_neg]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, norm_rotH]
  have h1 : ‖D.pCLM (-1) ψ u - D.pCLM (-1) ψ' u‖ ≤ ‖D.v0 2‖ * |ψ - ψ'| * ‖u‖ := by
    have := (D.pCLM (-1) ψ - D.pCLM (-1) ψ').le_opNorm u
    have h2 := D.norm_pCLM_sub_le (-1) ψ ψ'
    simp only [ContinuousLinearMap.sub_apply] at this
    have e2 : (1 : ℝ) - -1 = 2 := by norm_num
    rw [e2] at h2
    exact this.trans (by gcongr)
  have h3 : ‖rotH P ψ (D.dq (-1)) - rotH P ψ' (D.dq (-1))‖ ≤ |ψ - ψ'| * ‖D.dq 0‖ :=
    norm_rotH_sub_le P ψ ψ' _ _ (fun k n => D.dq_coeff k n)
  have h4 := D.norm_pCLM_le ψ' u
  unfold LPs
  have hq := norm_nonneg (D.dq (-1))
  have hq0 := norm_nonneg (D.dq 0)
  have hv := norm_nonneg (D.v0 1)
  have hu := norm_nonneg u
  have hΔ := abs_nonneg (ψ - ψ')
  calc _ ≤ ‖D.v0 2‖ * |ψ - ψ'| * ‖u‖ * ‖D.dq (-1)‖ +
        ‖D.v0 1‖ * ‖u‖ * (|ψ - ψ'| * ‖D.dq 0‖) := by
        refine add_le_add (by gcongr) ?_
        calc _ ≤ ‖D.pCLM (-1) ψ' u‖ * (|ψ - ψ'| * ‖D.dq 0‖) := by gcongr
          _ ≤ _ := by gcongr
    _ = _ := by ring

end ProfileData

/-! ### `hrec`: the re-centring step -/

/-- The smooth manifold direction `q_ψ = R_ψ q_0`, as used in `decomp_nu0`: `q_0` with two more
derivatives, `∂_ψ q_0 = c · ∂_θ q_0` (`c = -1`). -/
structure SmoothQ (D : ProfileData P) where
  q0 : Hd P
  b0 : Hd P
  c0 : Hd P
  c : ℝ
  hb0 : ∀ k n, WithLp.ofLp b0 k n = (-(Complex.I * freq n)) * WithLp.ofLp q0 k n
  hc0 : ∀ k n, WithLp.ofLp c0 k n = (-(Complex.I * freq n)) * WithLp.ofLp b0 k n
  b0_eq : b0 = c • D.dq (-1)

lemma Ps_recentre (D : ProfileData P) (Q : SmoothQ D) (A B : ℝ) (ν : Hd P) :
    ‖D.Ps (-1) A (rotH P B Q.q0 + ν - rotH P A Q.q0)‖ ≤
      D.CPs * ‖ν‖ + D.LPs * |A - B| * ‖ν‖ + 3 * D.CPs * ‖Q.c0‖ * |A - B| ^ 2 := by
  have hk : D.Ps (-1) A (rotH P A Q.b0) = 0 := by
    have hX := D.pCLM_dq (s := -1) (by norm_num) A
    rw [Q.b0_eq, ContinuousLinearMap.map_smul_of_tower, ContinuousLinearMap.map_smul_of_tower,
      ProfileData.Ps_apply, hX, one_smul, sub_self, smul_zero]
  have e : D.Ps (-1) A (rotH P B Q.q0 + ν - rotH P A Q.q0) =
      D.Ps (-1) A (rotH P B Q.q0 - rotH P A Q.q0 - (B - A) • rotH P A Q.b0)
        + ((D.Ps (-1) A ν - D.Ps (-1) B ν) + D.Ps (-1) B ν) := by
    simp only [map_sub, map_add, ContinuousLinearMap.map_smul_of_tower, hk, smul_zero]; abel
  rw [e]
  have t1 := D.norm_Ps_le A (rotH P B Q.q0 - rotH P A Q.q0 - (B - A) • rotH P A Q.b0)
  have t2 := norm_rotH_taylor_le (P := P) B A Q.q0 Q.b0 Q.c0 Q.hb0 Q.hc0
  rw [Complex.coe_smul] at t2
  have t3 := D.norm_Ps_sub_le A B ν
  have t4 := D.norm_Ps_le B ν
  have hc := D.CPs_nonneg
  have : |B - A| = |A - B| := abs_sub_comm _ _
  rw [this] at t2
  have t5 : D.CPs * ‖rotH P B Q.q0 - rotH P A Q.q0 - (B - A) • rotH P A Q.b0‖ ≤
      D.CPs * (3 * |A - B| ^ 2 * ‖Q.c0‖) := mul_le_mul_of_nonneg_left t2 hc
  refine (norm_add_le _ _).trans ?_
  have := norm_add_le (D.Ps (-1) A ν - D.Ps (-1) B ν) (D.Ps (-1) B ν)
  nlinarith

namespace Scheme

variable {δ : ℝ} {D : ProfileData P} (I : LinearInputs P δ D) (Q : SmoothQ I.prof) (S : Scheme (Hd P))

/-- `ν_{n+1,0}` is the centred start of the next block (`μ_{T_n} - q_{ψ_n}`), for `n+1 ≤ n_τ`. -/
lemma nu_succ_zero {n : ℕ} (h1 : 1 ≤ n) (hn : n + 1 ≤ S.nτ) :
    S.nu (n + 1) 0 = S.μ (S.Tn n) - S.q (S.psi n) := by
  rw [nu_zero, min_eq_left hn]; rfl

lemma psi_eq_proj {n : ℕ} (h1 : 1 ≤ n) (hn : n + 1 ≤ S.nτ) : S.psi n = S.proj (S.gam (n - 1)) (S.μ (S.Tn n)) := by
  have := psi_pred_eq S (n := n + 1) (by omega) hn
  simp only [Nat.add_sub_cancel] at this
  rw [this, gam_eq_proj S h1]

/-- **Sign consistency.** With `q_ψ = R_ψ q_0`, tangent `d/dψ q_ψ = R_ψ b_0` where `b_0 = -∂_θ q_0`
(`Q.c = -1`), the scheme functional `p_ψ = -Re pCLM(-1) ψ` satisfies `p_ψ(R_ψ b_0) = 1`. -/
lemma p_tangent (hc : Q.c = -1) (hp : ∀ ψ u, S.p ψ u = -(I.prof.pCLM (-1) ψ u)) (ψ : ℝ) :
    S.p ψ (rotH P ψ Q.b0) = 1 := by
  have hX := I.prof.pCLM_dq (s := -1) (by norm_num) ψ
  rw [hp, Q.b0_eq, hc, ContinuousLinearMap.map_smul_of_tower, map_smul, hX]
  simp

/-- **`P_ψ ν_{n+1,0} = 0`**: from `proj_spec` (`p_{ψ_n}(μ_{T_n} - q_{ψ_n}) = 0`), `p = -p_ψ` (normalised against the tangent `∂_ψ q_ψ = R_ψ b_0`; `p_ψ` is the real functional `Re ⟪R_ψ v_0, ·⟫`) gives that `p_ψ` vanishes, hence
`P^s_{ψ_n} ν_{n+1,0} = ν_{n+1,0}`. -/
lemma Ps_nu_succ_zero (hp : ∀ ψ u, S.p ψ u = -(I.prof.pCLM (-1) ψ u))
    {n : ℕ} (h1 : 1 ≤ n)
    (hn : n + 1 ≤ S.nτ) (hT : ‖S.nu n S.T‖ ≤ S.σ) :
    I.prof.Ps (-1) (S.psi n) (S.nu (n + 1) 0) = S.nu (n + 1) 0 := by
  have hTm : S.T ∈ Icc (0 : ℝ) S.T := ⟨S.T_pos.le, le_rfl⟩
  have e2 : S.Tn (n - 1) + S.T = S.Tn n := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp [Tn_succ]
  have hA : S.nu n S.T = S.μ (S.Tn n) - S.q (S.gam (n - 1)) := by
    rw [nu_unstopped S h1 (by omega) hTm, e2]
  have hspec := S.proj_spec (S.gam (n - 1)) (S.μ (S.Tn n)) (by rw [← hA]; exact hT)
  rw [← psi_eq_proj S h1 hn, hp] at hspec
  have h0 : I.prof.pCLM (-1) (S.psi n) (S.μ (S.Tn n) - S.q (S.psi n)) = 0 :=
    neg_eq_zero.1 hspec
  rw [nu_succ_zero S h1 hn, ProfileData.Ps_apply, h0, zero_smul, sub_zero]

/-- **`hrec` of `scheme_bound`** (`decomp_nu0` + `eq:bound_delta_psi`), derived from
`nu_recentre`, `psi_jump_le`, the Lipschitz/second-order bounds on `ψ ↦ q_ψ = R_ψ q_0`,
`ψ ↦ P^s_ψ`, and `‖P^s‖ ≤ C_P`. Hypotheses: `hq`: `q_ψ = R_ψ q_0`; `hp`: `p = -Re p_ψ` (normalised against the tangent `∂_ψ q_ψ = R_ψ b_0`);
`hCP`, `hCrec`: the constants `C_P`, `C_rec` of
`BlockConsts` dominate the constants of the smoothness estimates. -/
theorem hrec_of_inputs (K : BlockConsts)
    (hq : ∀ ψ, S.q ψ = rotH P ψ Q.q0) (hp : ∀ ψ u, S.p ψ u = -(I.prof.pCLM (-1) ψ u))
    (hCP : I.prof.CPs ≤ K.CP)
    (hCrec : I.prof.LPs * S.Cproj + 3 * I.prof.CPs * ‖Q.c0‖ * S.Cproj ^ 2 ≤ K.Crec) :
    ∀ n, 1 ≤ n → n + 1 ≤ S.nτ → n + 1 ≤ S.nf → ‖S.nu (n + 1) 0‖ ≤
      K.CP * ‖S.nu n S.T‖ + K.Crec * (‖S.nu n S.T‖ + ‖S.nu n 0‖) ^ 2 := by
  intro n h1 hn hnf
  have hnτ : n < S.nτ := by omega
  have hTm : S.T ∈ Icc (0 : ℝ) S.T := ⟨S.T_pos.le, le_rfl⟩
  have h0m : (0 : ℝ) ∈ Icc (0 : ℝ) S.T := ⟨le_rfl, S.T_pos.le⟩
  have hT := (norm_nu_lt S h1 (by omega) hnτ hTm).le
  have h0 := (norm_nu_lt S h1 (by omega) hnτ h0m).le
  have hj := psi_jump_le S h1 hn h0 hT
  have hrc := nu_recentre S h1 hn
  have key := Ps_nu_succ_zero I S hp h1 hn hT
  rw [hq, hq] at hrc
  have hb := Ps_recentre I.prof Q (S.psi n) (S.psi (n - 1)) (S.nu n S.T)
  have hν' : S.nu (n + 1) 0 = I.prof.Ps (-1) (S.psi n)
      (rotH P (S.psi (n - 1)) Q.q0 + S.nu n S.T - rotH P (S.psi n) Q.q0) := by
    rw [← hrc, key]
  rw [hν']
  set a := ‖S.nu n 0‖
  set b := ‖S.nu n S.T‖
  have ha : 0 ≤ a := norm_nonneg _
  have hb0 : 0 ≤ b := norm_nonneg _
  have hΔ : |S.psi n - S.psi (n - 1)| ≤ S.Cproj * (b + a) := hj
  have hL := I.prof.LPs_nonneg
  have hc := I.prof.CPs_nonneg
  have hC := S.Cproj_nonneg
  have hD0 := abs_nonneg (S.psi n - S.psi (n - 1))
  have s1 : I.prof.LPs * |S.psi n - S.psi (n - 1)| * b ≤ I.prof.LPs * S.Cproj * (a + b) ^ 2 := by
    calc _ ≤ I.prof.LPs * (S.Cproj * (b + a)) * b := by gcongr
      _ ≤ I.prof.LPs * (S.Cproj * (b + a)) * (a + b) := by gcongr; linarith
      _ = _ := by ring
  have s2 : 3 * I.prof.CPs * ‖Q.c0‖ * |S.psi n - S.psi (n - 1)| ^ 2 ≤
      3 * I.prof.CPs * ‖Q.c0‖ * S.Cproj ^ 2 * (a + b) ^ 2 := by
    have : |S.psi n - S.psi (n - 1)| ^ 2 ≤ (S.Cproj * (b + a)) ^ 2 := pow_le_pow_left₀ hD0 hΔ 2
    calc _ ≤ 3 * I.prof.CPs * ‖Q.c0‖ * (S.Cproj * (b + a)) ^ 2 := by gcongr
      _ = _ := by ring
  have s3 : I.prof.CPs * b ≤ K.CP * b := by gcongr
  have s4 : K.Crec * (b + a) ^ 2 ≥ (I.prof.LPs * S.Cproj + 3 * I.prof.CPs * ‖Q.c0‖ * S.Cproj ^ 2) *
      (a + b) ^ 2 := by
    rw [add_comm b a]; gcongr
  nlinarith

/-- `p_{ψ_{n-1}}(ν_{n,0}) = 0` (from `proj_spec`; unstopped blocks). -/
lemma p_nu_zero {n : ℕ} (h1 : 1 ≤ n) (hn : n < S.nτ) (hnf : n ≤ S.nf) :
    S.p (S.psi (n - 1)) (S.nu n 0) = 0 := by
  have h0m : (0 : ℝ) ∈ Icc (0 : ℝ) S.T := ⟨le_rfl, S.T_pos.le⟩
  have hB : S.nu n 0 = S.μ (S.Tn (n - 1)) - S.q (S.gam (n - 1)) := by
    rw [nu_unstopped S h1 hn h0m, add_zero]
  have hlt := norm_nu_lt S h1 hnf hn h0m
  have hB' : ‖S.μ (S.Tn (n - 1)) - S.q (S.gam (n - 1))‖ ≤ S.σ := by rw [← hB]; exact hlt.le
  have := S.proj_spec (S.gam (n - 1)) (S.μ (S.Tn (n - 1))) hB'
  rw [S.gam_fix (n - 1) hB'] at this
  rw [psi_pred_eq S h1 hn.le, hB]
  exact this

/-- **`decom ppsinu`**: from the mild equation of an unstopped block,
`|p_{ψ_{n-1}}(ν_{n,T}) - T β - z_n| ≤ ‖v_0‖ C_L (T + 2√T) ρ` with `β = p_{ψ_{n-1}}(D)`,
`z_n = p_{ψ_{n-1}}(Z_{n,T})`, `ρ ≥ sup_s ‖R(ν_{n,s})‖`.
Ingredients: `p = -Re p_ψ` (normalised against the tangent `∂_ψ q_ψ = R_ψ b_0`) with `p_ψ` linear and continuous, `p ∘ e^{tL} = p` (`p_T`),
`p(ν_{n,0}) = 0`, (2.17), and integrability of `s ↦ e^{(T-s)L} D` (strong continuity). -/
theorem hdec_block (hp : ∀ ψ u, S.p ψ u = -(I.prof.pCLM (-1) ψ u)) {n : ℕ} (h1 : 1 ≤ n)
    (hn : n < S.nτ) (hnf : n ≤ S.nf) {S0 U W : ℝ → Hd P → Hd P} {D : Hd P} {R : Hd P → Hd P}
    {Z : ℝ → Hd P} (hmild : S.MildStopped n S0 U W D R Z)
    (hS0 : ∀ t ∈ Icc (0 : ℝ) S.T, ∀ u, S0 t u = I.T (-1) (S.psi (n - 1)) t u)
    (hU : ∀ τ ∈ Icc (0 : ℝ) S.T, ∀ u, U τ u = I.T (-1) (S.psi (n - 1)) τ u)
    (hUint : IntervalIntegrable (fun s => U (S.T - s) D) MeasureTheory.volume 0 S.T)
    {CL ρ : ℝ} (hCL : 0 ≤ CL)
    (hW : ∀ τ ∈ Ioc (0 : ℝ) S.T, ∀ u, ‖W τ u‖ ≤ CL * (1 + τ ^ (-(1/2:ℝ))) * ‖u‖)
    (hRb : ∀ s ∈ Ioc (0 : ℝ) S.T, ‖R (S.nu n s)‖ ≤ ρ) {β : ℝ}
    (hβ : S.p (S.psi (n - 1)) D = β) :
    |S.p (S.psi (n - 1)) (S.nu n S.T) - S.T * β - S.p (S.psi (n - 1)) (Z S.T)| ≤
      ‖I.prof.v0 1‖ * (CL * (S.T + 2 * Real.sqrt S.T) * ρ) := by
  set ψ := S.psi (n - 1) with hψ
  have hTm : S.T ∈ Icc (0 : ℝ) S.T := ⟨S.T_pos.le, le_rfl⟩
  let ℓ : Hd P →L[ℝ] ℝ := -(I.prof.pCLM (-1) ψ)
  have hℓ : ∀ u, S.p ψ u = ℓ u := fun u => by rw [hp ψ u]; simp [ℓ]
  have hτn : S.tauN n = S.T := by simp [tauN, hn]
  have hmT := mild_of_stopped_on hmild S.T ⟨S.T_pos.le, hτn.ge⟩
  have hpT : ∀ τ ∈ Icc (0 : ℝ) S.T, ∀ u, ℓ (I.T (-1) ψ τ u) = ℓ u := by
    intro τ hτ u
    rw [← hℓ, ← hℓ, hp, hp, I.p_T (-1) ψ τ u (by norm_num) hτ.1]
  have e1 : ℓ (S0 S.T (S.nu n 0)) = 0 := by
    rw [hS0 S.T hTm, hpT S.T hTm, ← hℓ]
    exact p_nu_zero S h1 hn hnf
  have e2 : ℓ (∫ s in (0 : ℝ)..S.T, U (S.T - s) D) = S.T * β := by
    rw [← ContinuousLinearMap.intervalIntegral_comp_comm ℓ hUint]
    have : ∫ s in (0 : ℝ)..S.T, ℓ (U (S.T - s) D) = ∫ s in (0 : ℝ)..S.T, ℓ D := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le S.T_pos.le] at hs
      rw [hU _ ⟨by linarith [hs.2], by linarith [hs.1]⟩, hpT _ ⟨by linarith [hs.2],
        by linarith [hs.1]⟩]
    rw [this, intervalIntegral.integral_const, ← hℓ, hβ]
    simp
  have h3 := norm_integral_smoothing_le W hCL S.T_pos.le hW (fun s => R (S.nu n s)) hRb
  have e3 : |ℓ (∫ s in (0 : ℝ)..S.T, W (S.T - s) (R (S.nu n s)))| ≤
      ‖I.prof.v0 1‖ * (CL * (S.T + 2 * Real.sqrt S.T) * ρ) := by
    have := I.prof.norm_pCLM_le ψ (∫ s in (0 : ℝ)..S.T, W (S.T - s) (R (S.nu n s)))
    calc _ = |(I.prof.pCLM (-1) ψ (∫ s in (0 : ℝ)..S.T, W (S.T - s) (R (S.nu n s))))| := by
          simp [ℓ]
      _ ≤ ‖I.prof.pCLM (-1) ψ (∫ s in (0 : ℝ)..S.T, W (S.T - s) (R (S.nu n s)))‖ :=
          (Real.norm_eq_abs _).ge
      _ ≤ _ := this.trans (by gcongr)
  have : S.p ψ (S.nu n S.T) - S.T * β - S.p ψ (Z S.T) =
      -ℓ (∫ s in (0 : ℝ)..S.T, W (S.T - s) (R (S.nu n s))) := by
    rw [hℓ, hℓ, hmT]
    simp only [map_add, map_sub, e1, e2]
    ring
  rw [this, abs_neg]
  exact e3

end Scheme

/-! ### The asymptotic assembly of Prop. 5.2 -/

section Assembly

lemma rpow_mono_exp {N x y : ℝ} (hN : 1 ≤ N) (h : x ≤ y) : N ^ x ≤ N ^ y :=
  Real.rpow_le_rpow_of_exponent_le hN h

/-- **Prop. 5.2 (`prop:expansion_psi`), asymptotic assembly**, pathwise on `Ω₂^N`.

Parameters: `N ≥ 1`, `0 ≤ ζ ≤ 1/8` (`ineq:choice zeta`), the block length `T`, the final time
`t_f`, `t_0 = N^{1/2} t_0^N` (`t0N = t_0^N ≥ 0`), `β = B / N^{1/2}` with `B = b(ξ_N)`.
Hypotheses:
* `hno`, `hν`, `hρ`: Prop. 5.1 (`‖ν_{n,T}‖ ≤ ρ ≤ σ`, no stopping), with `ρ² ≤ C_ρ N^{-1+4ζ}`;
* `hF`: `lem:first order projM`; `hdec`: `decom ppsinu` with `Er = C_er N^{-1+4ζ}`;
* `hDoob`: `eq:bound proba Omega 2` (Doob, event `Ω₂^N`) with `D_z = N^{-1/4+2ζ}`;
* `hnf`: `n_f T ≤ N^{1/2} t_f` (from `n_f = ⌊N^{1/2}(t_f - t_0^N)/T⌋`);
* `hB`: `|b(ξ_N)| ≤ C_b N^ζ`; `ht0`: `t_0^N ≤ C_0 N^{-1/2} log N`.
Conclusion: `|Ψ_t - ψ_0 - B t| ≤ C* N^{-1/4+2ζ}` with `Ψ_t = ψ_{n_t}`,
`n_t = ⌊N^{1/2}(t - t_0^N)/T⌋`, for every `t ≥ t_0^N` with `n_t ≤ n_f`. -/
theorem phase_expansion {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (S : Scheme E)
    {Cp ρ Cρ Cer Cb C0 tf N ζ B β t0N t : ℝ} (hCp : 0 ≤ Cp) (hF : Scheme.FirstOrder S.toProjData Cp)
    (hN : 1 ≤ N) (hζ0 : 0 ≤ ζ) (hζ : ζ ≤ 1 / 8)
    (hno : S.nτ = S.nf + 1) (hρσ : ρ ≤ S.σ)
    (hν : ∀ n, 1 ≤ n → n ≤ S.nf → ‖S.nu n S.T‖ ≤ ρ)
    (hρsq : ρ ^ 2 ≤ Cρ * N ^ (-1 + 4 * ζ)) (hCρ : 0 ≤ Cρ) (hCer : 0 ≤ Cer) (z : ℕ → ℝ)
    (hdec : ∀ n, 1 ≤ n → n ≤ S.nf →
      |S.p (S.psi (n - 1)) (S.nu n S.T) - S.T * β - z n| ≤ Cer * N ^ (-1 + 4 * ζ))
    (hDoob : ∀ m, m ≤ S.nf → |∑ i ∈ Finset.range m, z (i + 1)| ≤ N ^ (-1 / 4 + 2 * ζ))
    (hnf : (S.nf : ℝ) * S.T ≤ Real.sqrt N * tf) (htf : 0 ≤ tf)
    (hβ : β = B / Real.sqrt N) (hB : |B| ≤ Cb * N ^ ζ) (hCb : 0 ≤ Cb)
    (ht0N : 0 ≤ t0N) (ht0 : t0N ≤ C0 * N ^ (-1 / 2 : ℝ) * Real.log N) (hC0 : 0 ≤ C0)
    (ht : t0N ≤ t) (hm : ⌊Real.sqrt N * (t - t0N) / S.T⌋₊ ≤ S.nf) :
    |S.psi ⌊Real.sqrt N * (t - t0N) / S.T⌋₊ - S.psi 0 - B * t| ≤
      (1 + tf / S.T * (Cp * Cρ + Cer) + S.T * Cb + 4 * Cb * C0) * N ^ (-1 / 4 + 2 * ζ) := by
  set X : ℝ := N ^ (-1 / 4 + 2 * ζ) with hX
  set m := ⌊Real.sqrt N * (t - t0N) / S.T⌋₊ with hmdef
  have hN0 : 0 < N := by linarith
  have hT := S.T_pos
  have hsq : Real.sqrt N = N ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow N
  have hsqpos : 0 < Real.sqrt N := Real.sqrt_pos.2 hN0
  have hX0 : 0 ≤ X := by positivity
  -- Step 1: phase_sum
  have hps := Scheme.phase_sum hCp hF hno hρσ hν z (Er := Cer * N ^ (-1 + 4 * ζ))
    (Dz := X) (β := β) hdec hDoob m hm
  -- the block count
  have hmnf : (m : ℝ) ≤ Real.sqrt N * tf / S.T := by
    rw [le_div_iff₀ hT]
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) hT.le).trans hnf
  have hE : Cp * ρ ^ 2 + Cer * N ^ (-1 + 4 * ζ) ≤ (Cp * Cρ + Cer) * N ^ (-1 + 4 * ζ) := by
    nlinarith [mul_le_mul_of_nonneg_left hρsq hCp]
  have e1 : Real.sqrt N * N ^ (-1 + 4 * ζ) = N ^ (-1 / 2 + 4 * ζ) := by
    rw [hsq, ← Real.rpow_add hN0]; congr 1; ring
  have e2 : N ^ (-1 / 2 + 4 * ζ) ≤ X := rpow_mono_exp hN (by linarith)
  have hmid : (m : ℝ) * (Cp * ρ ^ 2 + Cer * N ^ (-1 + 4 * ζ)) ≤
      tf / S.T * (Cp * Cρ + Cer) * X := by
    have h0 : 0 ≤ (Cp * Cρ + Cer) * N ^ (-1 + 4 * ζ) := by positivity
    calc _ ≤ (Real.sqrt N * tf / S.T) * ((Cp * Cρ + Cer) * N ^ (-1 + 4 * ζ)) := by
          refine mul_le_mul hmnf hE (by positivity) (by positivity)
      _ = tf / S.T * (Cp * Cρ + Cer) * (Real.sqrt N * N ^ (-1 + 4 * ζ)) := by ring
      _ ≤ tf / S.T * (Cp * Cρ + Cer) * X := by
          rw [e1]; gcongr
  -- Step 2: from blocks to time
  have hs : 0 ≤ t - t0N := by linarith
  have hlin := phase_linear (B := B) hT hsqpos hs
  have e3 : N ^ ζ / Real.sqrt N = N ^ (ζ - 1 / 2) := by
    rw [hsq, ← Real.rpow_sub hN0]
  have e4 : N ^ (ζ - 1 / 2) ≤ X := rpow_mono_exp hN (by linarith)
  have hlin2 : |(m : ℝ) * S.T * (B / Real.sqrt N) - B * (t - t0N)| ≤ S.T * Cb * X := by
    refine hlin.trans ?_
    calc S.T * |B| / Real.sqrt N ≤ S.T * (Cb * N ^ ζ) / Real.sqrt N := by gcongr
      _ = S.T * Cb * N ^ (ζ - 1 / 2) := by rw [← e3]; ring
      _ ≤ _ := by gcongr
  -- Step 3: the initial time shift
  have hlog : Real.log N ≤ 4 * N ^ (1 / 4 : ℝ) := by
    have := Real.log_le_rpow_div hN0.le (show (0:ℝ) < 1 / 4 by norm_num)
    have e : N ^ (1 / 4 : ℝ) / (1 / 4) = 4 * N ^ (1 / 4 : ℝ) := by ring
    linarith
  have e5 : N ^ ζ * (N ^ (-1 / 2 : ℝ) * N ^ (1 / 4 : ℝ)) ≤ X := by
    rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]
    exact rpow_mono_exp hN (by linarith)
  have hshift : |B| * t0N ≤ 4 * Cb * C0 * X := by
    have h1 : t0N ≤ C0 * N ^ (-1 / 2 : ℝ) * (4 * N ^ (1 / 4 : ℝ)) :=
      ht0.trans (by gcongr)
    calc |B| * t0N ≤ (Cb * N ^ ζ) * (C0 * N ^ (-1 / 2 : ℝ) * (4 * N ^ (1 / 4 : ℝ))) := by
          gcongr
      _ = 4 * Cb * C0 * (N ^ ζ * (N ^ (-1 / 2 : ℝ) * N ^ (1 / 4 : ℝ))) := by ring
      _ ≤ 4 * Cb * C0 * X := by gcongr
  -- assemble
  have hsplit : S.psi m - S.psi 0 - B * t =
      (S.psi m - S.psi 0 - m * S.T * β) + ((m : ℝ) * S.T * (B / Real.sqrt N) - B * (t - t0N))
        - B * t0N := by rw [hβ]; ring
  rw [hsplit]
  have habs : |B * t0N| = |B| * t0N := by rw [abs_mul, abs_of_nonneg ht0N]
  have t1 := abs_sub (S.psi m - S.psi 0 - m * S.T * β +
    ((m : ℝ) * S.T * (B / Real.sqrt N) - B * (t - t0N))) (B * t0N)
  have t2 := abs_add_le (S.psi m - S.psi 0 - m * S.T * β)
    ((m : ℝ) * S.T * (B / Real.sqrt N) - B * (t - t0N))
  have hd : (1 + tf / S.T * (Cp * Cρ + Cer) + S.T * Cb + 4 * Cb * C0) * X =
      X + tf / S.T * (Cp * Cρ + Cer) * X + S.T * Cb * X + 4 * Cb * C0 * X := by ring
  rw [hd]
  linarith

/-- `eq:bound_R_psi_n`: with `ε = N^{-1/2+2ζ}`, `η = N^{-1/2+ζ}`, `ζ ≥ 0`, `N ≥ 1`:
`C_R ((2 C_L ε)² + η · 2 C_L ε) ≤ C_R (4 C_L² + 2 C_L) N^{-1+4ζ}`. -/
lemma rho_bound (K : BlockConsts) {N ζ ε η : ℝ} (hN : 1 ≤ N) (hζ0 : 0 ≤ ζ)
    (hε : ε = N ^ (-1 / 2 + 2 * ζ)) (hη : η = N ^ (-1 / 2 + ζ)) :
    K.CR * ((2 * K.CL * ε) ^ 2 + η * (2 * K.CL * ε)) ≤
      K.CR * (4 * K.CL ^ 2 + 2 * K.CL) * N ^ (-1 + 4 * ζ) := by
  have hN0 : 0 < N := by linarith
  have h1 : ε * ε = N ^ (-1 + 4 * ζ) := by
    rw [hε, ← Real.rpow_add hN0]; congr 1; ring
  have h2 : η * ε ≤ N ^ (-1 + 4 * ζ) := by
    rw [hη, hε, ← Real.rpow_add hN0]; exact rpow_mono_exp hN (by linarith)
  have hCL : 0 ≤ K.CL := by linarith [K.one_le_CL]
  have hCR := K.CR_nonneg
  have : (2 * K.CL * ε) ^ 2 + η * (2 * K.CL * ε) =
      4 * K.CL ^ 2 * (ε * ε) + 2 * K.CL * (η * ε) := by ring
  rw [this]
  have : 4 * K.CL ^ 2 * (ε * ε) + 2 * K.CL * (η * ε) ≤
      (4 * K.CL ^ 2 + 2 * K.CL) * N ^ (-1 + 4 * ζ) := by
    rw [h1]; nlinarith
  calc _ ≤ K.CR * ((4 * K.CL ^ 2 + 2 * K.CL) * N ^ (-1 + 4 * ζ)) := by gcongr
    _ = _ := by ring

end Assembly

/-! ### Prop. 5.2 from the basic inputs -/

open Scheme in
/-- **Prop. 5.2 (`prop:expansion_psi`) from the basic inputs**: `hdec` is discharged from the
mild equations of `StoppedData` (`hdec_block`) and the (2.17), `eq:bound_R_psi_n` bounds; the
assembly gives the single bound `|Ψ_t - ψ_0 - b(ξ_N) t| ≤ C* N^{-1/4+2ζ}`.

Conclusions of Prop. 5.1 (`scheme_bound`) are used as `hno`, `hν`. Remaining hypotheses:
`hF` (`lem:first order projM`), `hDoob` (`eq:bound proba Omega 2`, on `Ω₂^N`), the
identifications `hS0id`, `hUid` of the abstract propagators with `e^{tL_ψ}` (level `-1`),
`hUint` (strong continuity of the semigroup on `D`), `hβ` (`β = p_{ψ_{n-1}}(D_{ψ_{n-1}})
= N^{-1/2} b(ξ_N)` by rotation invariance, `eq:drift_b`), `hB` (`b(ξ_N) = O(N^ζ)`), `hnf`
(`n_f = ⌊N^{1/2}(t_f - t_0^N)/T⌋`), `ht0` (`t_0^N = O(N^{-1/2} log N)`). -/
theorem phase_expansion_of_inputs {P : Params} {δ : ℝ} {D : ProfileData P} (I : LinearInputs P δ D)
    (S : Scheme (Hd P)) (K : BlockConsts) {Cp Cb C0 tf N ζ B β t0N t ε η : ℝ}
    (hε : ε = N ^ (-1 / 2 + 2 * ζ)) (hη : η = N ^ (-1 / 2 + ζ))
    (hs : K.Small ε η) (hN : 1 ≤ N) (hζ0 : 0 ≤ ζ) (hζ : ζ ≤ 1 / 8)
    (Dt : StoppedData S K η) (hno : S.nτ = S.nf + 1) (hσ : 2 * K.CL * ε ≤ S.σ)
    (hν : ∀ n, 1 ≤ n → n ≤ S.nf → ∀ s ∈ Icc (0 : ℝ) S.T, ‖S.nu n s‖ < 2 * K.CL * ε)
    (hp : ∀ ψ u, S.p ψ u = -(I.prof.pCLM (-1) ψ u))
    (hS0id : ∀ n, 1 ≤ n → n ≤ S.nf → ∀ τ ∈ Icc (0 : ℝ) S.T, ∀ u,
      Dt.S0 n τ u = I.T (-1) (S.psi (n - 1)) τ u)
    (hUid : ∀ n, 1 ≤ n → n ≤ S.nf → ∀ τ ∈ Icc (0 : ℝ) S.T, ∀ u,
      Dt.U n τ u = I.T (-1) (S.psi (n - 1)) τ u)
    (hUint : ∀ n, 1 ≤ n → n ≤ S.nf →
      IntervalIntegrable (fun s => Dt.U n (S.T - s) (Dt.D n)) MeasureTheory.volume 0 S.T)
    (hβdef : ∀ n, 1 ≤ n → n ≤ S.nf → S.p (S.psi (n - 1)) (Dt.D n) = β)
    (hCp : 0 ≤ Cp) (hF : Scheme.FirstOrder S.toProjData Cp)
    (hDoob : S.nτ = S.nf + 1 → ∀ m, m ≤ S.nf →
      |∑ i ∈ Finset.range m, S.p (S.psi i) (Dt.Z (i + 1) S.T)| ≤ N ^ (-1 / 4 + 2 * ζ))
    (hnf : (S.nf : ℝ) * S.T ≤ Real.sqrt N * tf) (htf : 0 ≤ tf)
    (hβ : β = B / Real.sqrt N) (hB : |B| ≤ Cb * N ^ ζ) (hCb : 0 ≤ Cb)
    (ht0N : 0 ≤ t0N) (ht0 : t0N ≤ C0 * N ^ (-1 / 2 : ℝ) * Real.log N) (hC0 : 0 ≤ C0)
    (ht : t0N ≤ t) (hm : ⌊Real.sqrt N * (t - t0N) / S.T⌋₊ ≤ S.nf) :
    |S.psi ⌊Real.sqrt N * (t - t0N) / S.T⌋₊ - S.psi 0 - B * t| ≤
      (1 + tf / S.T * (Cp * (4 * K.CL ^ 2) +
        ‖I.prof.v0 1‖ * (K.CL * (S.T + 2 * Real.sqrt S.T) * (K.CR * (4 * K.CL ^ 2 + 2 * K.CL))))
        + S.T * Cb + 4 * Cb * C0) * N ^ (-1 / 4 + 2 * ζ) := by
  have hCL : 0 ≤ K.CL := by linarith [K.one_le_CL]
  have hρ := rho_bound K hN hζ0 hε hη
  have hεpos := hs.ε_pos
  have hsq : (2 * K.CL * ε) ^ 2 ≤ 4 * K.CL ^ 2 * N ^ (-1 + 4 * ζ) := by
    have hN0 : 0 < N := by linarith
    have : ε * ε = N ^ (-1 + 4 * ζ) := by rw [hε, ← Real.rpow_add hN0]; congr 1; ring
    nlinarith
  have hCer : 0 ≤ ‖I.prof.v0 1‖ * (K.CL * (S.T + 2 * Real.sqrt S.T) *
      (K.CR * (4 * K.CL ^ 2 + 2 * K.CL))) := by
    have := K.CR_nonneg; have := S.T_pos; positivity
  refine phase_expansion S (ρ := 2 * K.CL * ε) (Cρ := 4 * K.CL ^ 2)
    (Cer := ‖I.prof.v0 1‖ * (K.CL * (S.T + 2 * Real.sqrt S.T) * (K.CR * (4 * K.CL ^ 2 + 2 * K.CL))))
    hCp hF hN hζ0 hζ hno hσ (fun n h1 h2 => (hν n h1 h2 S.T ⟨S.T_pos.le, le_rfl⟩).le) hsq
    (by positivity) hCer (fun n => S.p (S.psi (n - 1)) (Dt.Z n S.T)) ?_ (hDoob hno) hnf htf hβ hB hCb
    ht0N ht0 hC0 ht hm
  intro n h1 hn
  have hnτ : n < S.nτ := by omega
  have hTcl := Dt.hT
  refine (hdec_block I S hp h1 hnτ hn (Dt.mild n h1 hn) (hS0id n h1 hn) (hUid n h1 hn)
    (hUint n h1 hn) hCL (fun τ hτ u => Dt.hW n h1 hn τ (by rwa [hTcl]) u)
    (ρ := K.CR * ((2 * K.CL * ε) ^ 2 + η * (2 * K.CL * ε))) (fun s hs' => ?_)
    (hβdef n h1 hn)).trans ?_
  · have hn1 := (hν n h1 hn s ⟨hs'.1.le, hs'.2⟩).le
    refine (Dt.hR n h1 hn _ (hn1.trans hs.r)).trans ?_
    have := K.CR_nonneg
    have := hs.η_nonneg
    have := norm_nonneg (S.nu n s)
    gcongr
  · have := K.CR_nonneg
    have h0 : 0 ≤ ‖I.prof.v0 1‖ * (K.CL * (S.T + 2 * Real.sqrt S.T)) := by
      have := S.T_pos; positivity
    have h1' : 0 ≤ K.CL * (S.T + 2 * Real.sqrt S.T) := by
      have := S.T_pos; positivity
    calc _ ≤ ‖I.prof.v0 1‖ * (K.CL * (S.T + 2 * Real.sqrt S.T) *
          (K.CR * (4 * K.CL ^ 2 + 2 * K.CL) * N ^ (-1 + 4 * ζ))) := by gcongr
      _ = _ := by ring

end Kuramoto
