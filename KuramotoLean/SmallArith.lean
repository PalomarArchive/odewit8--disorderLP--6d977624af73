module

public import KuramotoLean.Approach

/-!
# Pure arithmetic: the smallness conditions

Discharges the "`ε₀` small, `N` large" conditions used in MainTheorem.lean (formerly the field
`LinearAt.small`) from the
fields of `BlockConsts` alone.

* `eventually_halfSmall`-type content: for `ε ∈ [ρ/2, h₁]` with `η = ρ z`, `z = N^{-ζ}`,
  `Q ε η ≤ ε · min(C_L/2, 1/(8 C_P))` (`Q_le_mul`, `small_of_bounds`, `halfSmall_of_bounds`).
* `nfTilde` lower bound `ρ/2 < h_n` for `1 ≤ n ≤ ñ_f` (`halve_nfTilde_gt`).
* `small_of_consts`: the smallness statement with `bq = ‖b₀‖`, `Cproj`, `σ` as parameters.
-/

@[expose] public section

open Filter Topology

namespace Kuramoto

/-- The exponent `ζ = 1/16` (`ineq:choice zeta`: `0 < ζ < 1/8`). -/
noncomputable def zeta : ℝ := 1 / 16

/-- `ρ_N = N^{-1/2+2ζ}`. -/
noncomputable def rhoN (N : ℕ) : ℝ := (N : ℝ) ^ (-1 / 2 + 2 * zeta)

/-- `η_N = N^{-1/2+ζ}`. -/
noncomputable def etaN (N : ℕ) : ℝ := (N : ℝ) ^ (-1 / 2 + zeta)

/-- Coefficient `A = 2 T C_L C_D + √T` of `η` in `Q`. -/
noncomputable def Acf (K : BlockConsts) : ℝ := 2 * K.T * K.CL * K.CD + Real.sqrt K.T

/-- Coefficient `B = C_L (T + 2√T) C_R` of the `R`-term in `Q`. -/
noncomputable def Bcf (K : BlockConsts) : ℝ := K.CL * (K.T + 2 * Real.sqrt K.T) * K.CR

/-- `K₁ = 4 B C_L² + 4 B C_L`. -/
noncomputable def K1cf (K : BlockConsts) : ℝ := 4 * Bcf K * K.CL ^ 2 + 4 * Bcf K * K.CL

/-- `K₂ = C_rec (1 + 1/(2 C_P))²`. -/
noncomputable def K2cf (K : BlockConsts) : ℝ := K.Crec * (1 + 1 / (2 * K.CP)) ^ 2

/-- `M = min(C_L/2, 1/(8 C_P))`. -/
noncomputable def Mcf (K : BlockConsts) : ℝ := min (K.CL / 2) (1 / (8 * K.CP))

lemma real_bound {A B CL ε ρ z : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hCL : 0 ≤ CL) (hε : 0 ≤ ε)
    (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (hρε : ρ ≤ 2 * ε) :
    A * (ρ * z) + B * ((2 * CL * ε) ^ 2 + ρ * z * (2 * CL * ε)) ≤
      ε * (2 * (A * z) + (4 * B * CL ^ 2 + 4 * B * CL) * ε) := by
  have h1 : A * z * ρ ≤ A * z * (2 * ε) := mul_le_mul_of_nonneg_left hρε (mul_nonneg hA hz0)
  have h2 : ρ * z * ε ≤ 2 * ε * z * ε :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hρε hz0) hε
  have h3 : B * CL * (ρ * z * ε) ≤ B * CL * (2 * ε * z * ε) :=
    mul_le_mul_of_nonneg_left h2 (mul_nonneg hB hCL)
  have h4 : z * (ε * ε) ≤ 1 * (ε * ε) := mul_le_mul_of_nonneg_right hz1 (mul_nonneg hε hε)
  have h5 : B * CL * (z * (ε * ε)) ≤ B * CL * (1 * (ε * ε)) :=
    mul_le_mul_of_nonneg_left h4 (mul_nonneg hB hCL)
  nlinarith [h1, h3, h5]

lemma Q_le_mul (K : BlockConsts) {ε ρ z : ℝ} (hε : 0 ≤ ε) (hz0 : 0 ≤ z) (hz1 : z ≤ 1)
    (hρε : ρ ≤ 2 * ε) :
    K.Q ε (ρ * z) ≤ ε * (2 * (Acf K * z) + K1cf K * ε) := by
  have hT0 : 0 ≤ K.T := by linarith [K.one_le_T]
  have hCL : 0 ≤ K.CL := by linarith [K.one_le_CL]
  have hsq := Real.sqrt_nonneg K.T
  have hA : 0 ≤ Acf K := by
    unfold Acf
    have : 0 ≤ 2 * K.T * K.CL * K.CD :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hT0) hCL) K.CD_nonneg
    linarith
  have hB : 0 ≤ Bcf K := by
    unfold Bcf
    exact mul_nonneg (mul_nonneg hCL (by linarith)) K.CR_nonneg
  have e : K.Q ε (ρ * z) = Acf K * (ρ * z) +
      Bcf K * ((2 * K.CL * ε) ^ 2 + ρ * z * (2 * K.CL * ε)) := by
    unfold BlockConsts.Q Acf Bcf; ring
  have key := real_bound hA hB hCL hε hz0 hz1 hρε
  rw [e]
  unfold K1cf
  convert key using 2

lemma small_of_bounds (K : BlockConsts) {ε η : ℝ} (hε : 0 < ε) (hη : 0 ≤ η)
    (hr : 2 * K.CL * ε ≤ K.r0) (hQ : K.Q ε η ≤ ε * Mcf K) (hC : K2cf K * ε ≤ 1 / 8) :
    K.Small ε η := by
  have hCP := K.CP_pos
  have hCL : 0 < K.CL := by linarith [K.one_le_CL]
  have hm1 : ε * Mcf K ≤ ε * (K.CL / 2) := mul_le_mul_of_nonneg_left (min_le_left _ _) hε.le
  have hm2 : ε * Mcf K ≤ ε * (1 / (8 * K.CP)) :=
    mul_le_mul_of_nonneg_left (min_le_right _ _) hε.le
  have hrec : K.Crec * (ε + ε / (2 * K.CP)) ^ 2 ≤ ε / 2 := by
    have e : ε + ε / (2 * K.CP) = ε * (1 + 1 / (2 * K.CP)) := by ring
    have e2 : K.Crec * (ε * (1 + 1 / (2 * K.CP))) ^ 2 = (K2cf K * ε) * ε := by
      unfold K2cf; ring
    rw [e, e2]
    have := mul_le_mul_of_nonneg_right hC hε.le
    linarith
  have hQ3 : ε * Mcf K ≤ ε / (8 * K.CP) := by
    have : ε * (1 / (8 * K.CP)) = ε / (8 * K.CP) := by ring
    linarith
  have hQ2 : ε / (8 * K.CP) ≤ ε / (4 * K.CP) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  refine ⟨hε, hη, hr, ?_, ?_, hrec⟩
  · have : ε * (K.CL / 2) = K.CL * ε / 2 := by ring
    linarith
  · linarith

lemma halfSmall_of_bounds (K : BlockConsts) {ε η : ℝ} (hε : 0 < ε) (hη : 0 ≤ η)
    (hr : 2 * K.CL * ε ≤ K.r0) (hQ : K.Q ε η ≤ ε * Mcf K) (hC : K2cf K * ε ≤ 1 / 8) :
    K.HalfSmall ε η := by
  refine ⟨small_of_bounds K hε hη hr hQ hC, ?_, ?_⟩
  · have hCP := K.CP_pos
    have hQ3 : ε * Mcf K ≤ ε / (8 * K.CP) := by
      have : ε * (1 / (8 * K.CP)) = ε / (8 * K.CP) := by ring
      have hm2 : ε * Mcf K ≤ ε * (1 / (8 * K.CP)) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) hε.le
      linarith
    linarith [hQ]
  · have hCP := K.CP_pos
    have hX : 0 ≤ ε / K.CP := div_nonneg hε.le hCP.le
    have hle : 3 * ε / (8 * K.CP) + ε ≤ ε * (1 + 1 / (2 * K.CP)) := by
      have e1 : 3 * ε / (8 * K.CP) = (3 / 4) * (ε / (2 * K.CP)) := by ring
      have e2 : ε * (1 + 1 / (2 * K.CP)) = ε + ε / (2 * K.CP) := by ring
      have hY : 0 ≤ ε / (2 * K.CP) := div_nonneg hε.le (by linarith)
      rw [e2, e1]
      linarith
    have hx0 : 0 ≤ 3 * ε / (8 * K.CP) + ε := by
      have : 0 ≤ 3 * ε / (8 * K.CP) := div_nonneg (by linarith) (by linarith)
      linarith
    have hsq := pow_le_pow_left₀ hx0 hle 2
    have e3 : K.Crec * (ε * (1 + 1 / (2 * K.CP))) ^ 2 = (K2cf K * ε) * ε := by
      unfold K2cf; ring
    have := mul_le_mul_of_nonneg_left hsq K.Crec_nonneg
    have h4 := mul_le_mul_of_nonneg_right hC hε.le
    calc K.Crec * (3 * ε / (8 * K.CP) + ε) ^ 2
        ≤ K.Crec * (ε * (1 + 1 / (2 * K.CP))) ^ 2 := this
      _ = (K2cf K * ε) * ε := e3
      _ ≤ 1 / 8 * ε := h4
      _ = ε / 8 := by ring

lemma aux_Az {A M z : ℝ} (hA : 0 ≤ A) (hM : 0 < M) (hz : z ≤ M / (4 * (A + 1))) :
    A * z ≤ M / 4 := by
  have h := mul_le_mul_of_nonneg_left hz hA
  have h' : A * (M / (4 * (A + 1))) ≤ M / 4 := by
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg hA hM.le]
  linarith

lemma halve_nfTilde_gt {h1 ρ : ℝ} (hh : 0 < h1) (hρ : 0 < ρ) (hρh : ρ < h1) {n : ℕ}
    (hn : 1 ≤ n) (hnN : n ≤ nfTilde h1 ρ) : ρ / 2 < halve h1 n := by
  obtain ⟨-, hnf2⟩ := nfTilde_spec hh hρ
  rcases lt_or_eq_of_le hnN with hlt | heq
  · have hnot : n ∉ {n : ℕ | 1 ≤ n ∧ halve h1 n ≤ ρ} :=
      Nat.notMem_of_lt_sInf hlt
    have hk : ¬ halve h1 n ≤ ρ := fun h => hnot ⟨hn, h⟩
    have := not_le.1 hk
    linarith
  · subst heq
    obtain ⟨m, hm⟩ : ∃ m, nfTilde h1 ρ = m + 1 := ⟨nfTilde h1 ρ - 1, by
      have := (nfTilde_spec hh hρ).1; omega⟩
    have hm1 : 1 ≤ m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      rw [hm, hm0] at hnf2
      simp [halve] at hnf2
      linarith
    have hlt : m < sInf {n : ℕ | 1 ≤ n ∧ halve h1 n ≤ ρ} := by
      unfold nfTilde at hm; omega
    have hnot : m ∉ {n : ℕ | 1 ≤ n ∧ halve h1 n ≤ ρ} := Nat.notMem_of_lt_sInf hlt
    have hk : ¬ halve h1 m ≤ ρ := fun h => hnot ⟨hm1, h⟩
    have := not_le.1 hk
    rw [hm, halve_succ h1 hm1]
    linarith

lemma tendsto_rhoN : Tendsto (fun N : ℕ => rhoN N) atTop (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop (y := 1 / 2 - 2 * zeta) (by unfold zeta; norm_num)).comp
    tendsto_natCast_atTop_atTop
  refine h.congr (fun N => ?_)
  simp only [Function.comp_apply, rhoN]
  congr 1
  ring

lemma tendsto_zN : Tendsto (fun N : ℕ => (N : ℝ) ^ (-zeta)) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop (y := zeta) (by unfold zeta; norm_num)).comp tendsto_natCast_atTop_atTop

/-- **`small_of_consts`**: the field `small` of `LinearAt`, with `bq = ‖Q.b0‖`, `Cproj = pd.Cproj`,
`σ = pd.σ`. -/
theorem small_of_consts (K : BlockConsts) (bq Cproj σ : ℝ) (hbq : 0 ≤ bq) (hC : 0 ≤ Cproj)
    (hσ : 0 < σ) :
    ∃ ε₀max : ℝ, 0 < ε₀max ∧ ∀ ε₀ : ℝ, 0 < ε₀ → ε₀ ≤ ε₀max → ∀ᶠ N : ℕ in atTop,
    K.Small (rhoN N) (etaN N) ∧
    (∀ n, 1 ≤ n → n ≤ nfTilde ((1 + bq * Cproj) * ε₀) (rhoN N) →
      K.HalfSmall (halve ((1 + bq * Cproj) * ε₀) n) (etaN N)) ∧
    2 * K.CL * ((1 + bq * Cproj) * ε₀) ≤ σ ∧
    2 * K.CL * rhoN N ≤ σ := by
  have hCL : 0 < K.CL := by linarith [K.one_le_CL]
  have hCP := K.CP_pos
  have hr0 := K.r0_pos
  have hc0 : 0 < 1 + bq * Cproj := by
    have := mul_nonneg hbq hC; linarith
  have hA : 0 ≤ Acf K := by
    have hT0 : 0 ≤ K.T := by linarith [K.one_le_T]
    unfold Acf
    have : 0 ≤ 2 * K.T * K.CL * K.CD :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hT0) hCL.le) K.CD_nonneg
    linarith [Real.sqrt_nonneg K.T]
  have hK1 : 0 ≤ K1cf K := by
    have hT0 : 0 ≤ K.T := by linarith [K.one_le_T]
    have hB : 0 ≤ Bcf K := by
      unfold Bcf
      exact mul_nonneg (mul_nonneg hCL.le (by linarith [Real.sqrt_nonneg K.T])) K.CR_nonneg
    unfold K1cf
    have : 0 ≤ 4 * Bcf K * K.CL ^ 2 := by positivity
    have : 0 ≤ 4 * Bcf K * K.CL := by positivity
    linarith
  have hK2 : 0 ≤ K2cf K := by
    unfold K2cf
    have hq : 0 < 1 / (2 * K.CP) := by positivity
    have : 0 ≤ 1 + 1 / (2 * K.CP) := by linarith
    exact mul_nonneg K.Crec_nonneg (pow_nonneg this 2)
  have hM : 0 < Mcf K := lt_min (by linarith) (by positivity)
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = K1cf K + K2cf K + 2 * K.CL + 1 := ⟨_, rfl⟩
  obtain ⟨m₁, hm₁⟩ : ∃ m : ℝ, m = min (min (Mcf K / 2) (1 / 8)) (min K.r0 σ) := ⟨_, rfl⟩
  have hSpos : 0 < S := by rw [hS]; linarith
  have hm₁pos : 0 < m₁ := by
    rw [hm₁]
    exact lt_min (lt_min (by linarith) (by norm_num)) (lt_min hr0 hσ)
  refine ⟨m₁ / ((1 + bq * Cproj) * S), div_pos hm₁pos (mul_pos hc0 hSpos), ?_⟩
  intro ε₀ hε₀ hle
  have hh1 : 0 < (1 + bq * Cproj) * ε₀ := mul_pos hc0 hε₀
  have hkey : S * ((1 + bq * Cproj) * ε₀) ≤ m₁ := by
    calc S * ((1 + bq * Cproj) * ε₀)
        ≤ S * ((1 + bq * Cproj) * (m₁ / ((1 + bq * Cproj) * S))) := by gcongr
      _ = m₁ := by field_simp
  have hMin1 : m₁ ≤ Mcf K / 2 := by
    rw [hm₁]; exact le_trans (min_le_left _ _) (min_le_left _ _)
  have hMin2 : m₁ ≤ K.r0 := by
    rw [hm₁]; exact le_trans (min_le_right _ _) (min_le_left _ _)
  have hMin3 : m₁ ≤ σ := by
    rw [hm₁]; exact le_trans (min_le_right _ _) (min_le_right _ _)
  have hMin4 : m₁ ≤ 1 / 8 := by
    rw [hm₁]; exact le_trans (min_le_left _ _) (min_le_right _ _)
  have hSK1 : K1cf K ≤ S := by rw [hS]; linarith
  have hSK2 : K2cf K ≤ S := by rw [hS]; linarith
  have hS2 : 2 * K.CL ≤ S := by rw [hS]; linarith
  generalize hh : (1 + bq * Cproj) * ε₀ = h1 at hh1 hkey hle ⊢
  have hK1h : K1cf K * h1 ≤ Mcf K / 2 := by
    have := mul_le_mul_of_nonneg_right hSK1 hh1.le
    linarith
  have hK2h : K2cf K * h1 ≤ 1 / 8 := by
    have := mul_le_mul_of_nonneg_right hSK2 hh1.le
    linarith
  have hr1 : 2 * K.CL * h1 ≤ K.r0 := by
    have := mul_le_mul_of_nonneg_right hS2 hh1.le
    linarith
  have hσ1 : 2 * K.CL * h1 ≤ σ := by
    have := mul_le_mul_of_nonneg_right hS2 hh1.le
    linarith
  have hσ' : 0 < σ / (2 * K.CL) := div_pos hσ (by linarith)
  have hzM : 0 < Mcf K / (4 * (Acf K + 1)) := div_pos hM (by linarith)
  filter_upwards [(tendsto_order.1 (tendsto_rhoN)).2 h1 hh1,
    (tendsto_order.1 tendsto_rhoN).2 (σ / (2 * K.CL)) hσ',
    (tendsto_order.1 tendsto_zN).2 _ hzM, eventually_ge_atTop 1] with N hρh1 hρσ hzN hN1
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hρpos : 0 < rhoN N := by
    unfold rhoN; exact Real.rpow_pos_of_pos (by linarith) _
  have hz0 : 0 ≤ (N : ℝ) ^ (-zeta) := Real.rpow_nonneg (by linarith) _
  have hz1 : (N : ℝ) ^ (-zeta) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hNr (by unfold zeta; norm_num)
  have hηeq : etaN N = rhoN N * (N : ℝ) ^ (-zeta) := by
    unfold etaN rhoN
    rw [← Real.rpow_add (by linarith)]
    congr 1
    unfold zeta; ring
  have hAz : Acf K * (N : ℝ) ^ (-zeta) ≤ Mcf K / 4 := aux_Az hA hM hzN.le
  have hη0 : 0 ≤ etaN N := by rw [hηeq]; exact mul_nonneg hρpos.le hz0
  -- the Q-bound at any ε with ρ ≤ 2ε and K₁ ε ≤ M/2
  have hQb : ∀ ε : ℝ, 0 ≤ ε → rhoN N ≤ 2 * ε → K1cf K * ε ≤ Mcf K / 2 →
      K.Q ε (etaN N) ≤ ε * Mcf K := by
    intro ε hε hρε hK1ε
    rw [hηeq]
    have := Q_le_mul K hε hz0 hz1 hρε
    have h2 : 2 * (Acf K * (N : ℝ) ^ (-zeta)) + K1cf K * ε ≤ Mcf K := by linarith
    calc K.Q ε (rhoN N * (N : ℝ) ^ (-zeta)) ≤ ε * (2 * (Acf K * (N : ℝ) ^ (-zeta)) + K1cf K * ε) :=
          this
      _ ≤ ε * Mcf K := mul_le_mul_of_nonneg_left h2 hε
  refine ⟨?_, ?_, hσ1, ?_⟩
  · refine small_of_bounds K hρpos hη0 ?_ (hQb (rhoN N) hρpos.le (by linarith) ?_) ?_
    · nlinarith
    · nlinarith
    · have : K2cf K * rhoN N ≤ K2cf K * h1 := mul_le_mul_of_nonneg_left hρh1.le hK2
      linarith
  · intro n hn1 hnN
    have hpos : 0 < halve h1 n := halve_pos hh1 n
    have hle' : halve h1 n ≤ h1 := halve_le hh1.le hn1
    have hlow : rhoN N / 2 < halve h1 n := halve_nfTilde_gt hh1 hρpos hρh1 hn1 hnN
    refine halfSmall_of_bounds K hpos hη0 ?_ (hQb (halve h1 n) hpos.le (by linarith) ?_) ?_
    · nlinarith
    · nlinarith
    · have : K2cf K * halve h1 n ≤ K2cf K * h1 := mul_le_mul_of_nonneg_left hle' hK2
      linarith
  · have := (lt_div_iff₀ (by linarith : (0 : ℝ) < 2 * K.CL)).1 hρσ
    nlinarith

end Kuramoto
