module

public import KuramotoLean.T1.SmoothingAbs
public import KuramotoLean.T1.SemigroupFields

/-!
# Short-time smoothing `‖T(t)‖_{a → a+1} ≤ 2 t^{-1/2}` (T1-3)

`Tq_smooth_short`: for `t ≤ t₁(a)` and every `x` at level `a` there is `b` at level `a+1`
(`incl b = T^a(t) x`) with `‖b‖ ≤ 2 t^{-1/2} ‖x‖`. Regularise `x` by `S(ε)` (so that `N S(ε) x = K(ε) x`
is in `Hd`), apply the singular Gronwall bound `Volt.smooth_apriori` at level `a + 1`, and pass to the
limit `ε → 0` (the regularised solutions are Cauchy by the same bound applied to differences).
-/

@[expose] public section

noncomputable section

namespace Kuramoto
namespace T1

open Real Set Filter Topology MeasureTheory

variable {P : Params}

lemma kop_sop {t ε : ℝ} (ht : 0 < t) (hε : 0 < ε) (u : Hd P) :
    kop P t (sop P ε u) = kop P (ε + t) u := by
  ext k n
  have h1 : 0 < ε + t := by linarith
  rw [kop_apply ht, sop_apply, kop_apply h1, kMult, kMult, Heat.heatMult_add hε.le ht.le]
  ring

lemma inclH_kop {ε : ℝ} (hε : 0 < ε) (a : ℝ) (x : Hd P) :
    inclH P (a + 1) a (by linarith) (kop P ε x) = sop P ε x := by
  ext k n
  rw [inclH_apply, kop_apply hε, sop_apply, kMult]
  have : ((freq n ^ (a - (a + 1)) : ℝ) : ℂ) * (freq n : ℂ) = 1 := by
    rw [← Complex.ofReal_mul]
    have : freq n ^ (a - (a + 1)) * freq n = 1 := by
      have h := (Real.rpow_add (freq_pos n) (a - (a + 1)) 1).symm
      rw [Real.rpow_one] at h
      rw [h]; norm_num
    rw [this]; simp
  linear_combination (Heat.heatMult ε n * WithLp.ofLp x k n) * this


/-- Constant `t₁` of the short-time smoothing at level `a`. -/
def smT1 (δ r ψ a : ℝ) : ℝ :=
  1 / (12 * ‖(profRot (P := P) δ r ψ).Bop δ (a + 1)‖ + 1) ^ 2

lemma smT1_pos (δ r ψ a : ℝ) : 0 < smT1 (P := P) δ r ψ a := by
  unfold smT1; positivity

/-- **Short-time smoothing** `‖T(t)‖_{a→a+1} ≤ 2 t^{-1/2}`, `0 < t ≤ t₁`. -/
theorem Tq_smooth_short (δ r ψ a : ℝ) {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ smT1 (P := P) δ r ψ a)
    (x : Hd P) : ∃ b : Hd P, inclH P (a + 1) a (by linarith) b = Tq δ r ψ a τ x ∧
      ‖b‖ ≤ 2 * τ ^ (-(1 / 2 : ℝ)) * ‖x‖ := by
  set B := (profRot (P := P) δ r ψ).Bop δ (a + 1) with hB
  set D := semi P B with hD
  have hTq : ∀ y, Tq δ r ψ (a + 1) τ y = D.Tmap τ y := fun y => rfl
  have hτ1' : τ ≤ 1 / (12 * (D.c * ‖D.B‖) + 1) ^ 2 := by
    have : D.c = 1 := rfl
    have hDB : D.B = B := rfl
    rw [this, hDB, one_mul]; exact hτ1
  have hS : ∀ y, ∀ t : ℝ, 0 < t → ‖D.S t y‖ = ‖sop P t y‖ := fun y t _ => rfl
  -- the regularised solutions
  set w : ℕ → Hd P := fun n => sop P (1 / ((n : ℝ) + 1)) x with hw
  set b : ℕ → Hd P := fun n => D.Tmap τ (kop P (1 / ((n : ℝ) + 1)) x) with hb
  have hε : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 1) := fun n => by positivity
  have hSK : ∀ ε t : ℝ, 0 < ε → 0 < t → ∀ u : Hd P, D.S t (kop P ε u) = kop P (ε + t) u :=
    fun ε t he ht u => (congrArg (fun A => A u) (D.K_S ε t he ht.le)).symm
  have hbd : ∀ n, ‖b n‖ ≤ 2 * τ ^ (-(1 / 2 : ℝ)) * ‖x‖ := by
    intro n
    have := Volt.smooth_apriori D (kop P (1 / ((n : ℝ) + 1)) x) (norm_nonneg x) (fun t ht => by
      rw [hSK _ _ (hε n) ht]
      calc ‖kop P (1 / ((n : ℝ) + 1) + t) x‖ ≤ ‖kop P (1 / ((n : ℝ) + 1) + t)‖ * ‖x‖ :=
            (kop P _).le_opNorm x
        _ ≤ (1 / ((n : ℝ) + 1) + t) ^ (-(1 / 2 : ℝ)) * ‖x‖ :=
            mul_le_mul_of_nonneg_right (norm_kop_le (by linarith [hε n])) (norm_nonneg _)
        _ ≤ t ^ (-(1 / 2 : ℝ)) * ‖x‖ :=
            mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow_of_nonpos ht (by linarith [hε n]) (by norm_num)) (norm_nonneg _)
        _ = ‖x‖ * t ^ (-(1 / 2 : ℝ)) := by ring) hτ hτ1'
    calc ‖b n‖ ≤ 2 * ‖x‖ * τ ^ (-(1 / 2 : ℝ)) := this
      _ = _ := by ring
  have hdiff : ∀ n m, ‖b n - b m‖ ≤ 2 * τ ^ (-(1 / 2 : ℝ)) * ‖w n - w m‖ := by
    intro n m
    have := Volt.smooth_apriori D (kop P (1 / ((n : ℝ) + 1)) x - kop P (1 / ((m : ℝ) + 1)) x)
      (norm_nonneg (w n - w m)) (fun t ht => by
        have e1 : ∀ k : ℕ, D.S t (kop P (1 / ((k : ℝ) + 1)) x) = kop P t (w k) := fun k => by
          rw [hSK _ _ (hε k) ht]
          exact (kop_sop ht (hε k) x).symm
        rw [map_sub, e1, e1, ← map_sub]
        calc ‖kop P t (w n - w m)‖ ≤ ‖kop P t‖ * ‖w n - w m‖ := (kop P t).le_opNorm _
          _ ≤ t ^ (-(1 / 2 : ℝ)) * ‖w n - w m‖ :=
              mul_le_mul_of_nonneg_right (norm_kop_le ht) (norm_nonneg _)
          _ = _ := by ring) hτ hτ1'
    calc ‖b n - b m‖ = ‖D.Tmap τ (kop P (1 / ((n : ℝ) + 1)) x - kop P (1 / ((m : ℝ) + 1)) x)‖ := by
          rw [map_sub]
      _ ≤ 2 * ‖w n - w m‖ * τ ^ (-(1 / 2 : ℝ)) := this
      _ = _ := by ring
  -- convergence of the regularisations
  have hwlim : Tendsto w atTop (𝓝 x) := by
    have h1 := ((Heat.continuous_heat P x).tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
    rw [Heat.heat_zero] at h1
    exact h1
  have hwC : CauchySeq w := hwlim.cauchySeq
  have hbC : CauchySeq b := by
    rw [Metric.cauchySeq_iff'] at hwC ⊢
    intro e he
    have hk : 0 < 2 * τ ^ (-(1 / 2 : ℝ)) + 1 := by
      have := Real.rpow_nonneg hτ.le (-(1 / 2 : ℝ)); linarith
    obtain ⟨N, hN⟩ := hwC (e / (2 * τ ^ (-(1 / 2 : ℝ)) + 1)) (by positivity)
    refine ⟨N, fun n hn => ?_⟩
    have h1 := hN n hn
    rw [dist_eq_norm] at h1 ⊢
    have h2 := hdiff n N
    have h3 : 2 * τ ^ (-(1 / 2 : ℝ)) * ‖w n - w N‖ ≤ (2 * τ ^ (-(1 / 2 : ℝ)) + 1) * ‖w n - w N‖ := by
      gcongr; linarith
    calc ‖b n - b N‖ ≤ _ := h2
      _ ≤ _ := h3
      _ < (2 * τ ^ (-(1 / 2 : ℝ)) + 1) * (e / (2 * τ ^ (-(1 / 2 : ℝ)) + 1)) :=
          mul_lt_mul_of_pos_left h1 hk
      _ = e := by field_simp
  obtain ⟨b₀, hb₀⟩ := cauchySeq_tendsto_of_complete hbC
  refine ⟨b₀, ?_, ?_⟩
  · -- `incl b₀ = T x`
    have h1 : Tendsto (fun n => inclH P (a + 1) a (by linarith) (b n)) atTop
        (𝓝 (inclH P (a + 1) a (by linarith) b₀)) :=
      ((inclH P (a + 1) a (by linarith)).continuous.tendsto b₀).comp hb₀
    have h2 : Tendsto (fun n => inclH P (a + 1) a (by linarith) (b n)) atTop
        (𝓝 (Tq δ r ψ a τ x)) := by
      have e : ∀ n, inclH P (a + 1) a (by linarith) (b n) = Tq δ r ψ a τ (w n) := by
        intro n
        have := congrArg (fun A => A (kop P (1 / ((n : ℝ) + 1)) x))
          (Tq_incl (P := P) δ r ψ (s := a + 1) (t := a) (by linarith) τ)
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars'] at this
        rw [inclH_kop (hε n)] at this
        exact this
      simp only [e]
      exact ((Tq δ r ψ a τ).continuous.tendsto x).comp hwlim
    exact tendsto_nhds_unique h1 h2
  · exact le_of_tendsto (hb₀.norm) (Filter.Eventually.of_forall hbd)


/-- **Smoothing on `(0, 1]`** at every level: `‖T(t)‖_{a→a+1} ≤ C t^{-1/2}`. -/
theorem Tq_smooth_unit (δ r ψ a : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ τ : ℝ, 0 < τ → τ ≤ 1 → ∀ x : Hd P,
    ∃ b : Hd P, inclH P (a + 1) a (by linarith) b = Tq δ r ψ a τ x ∧
      ‖b‖ ≤ C * τ ^ (-(1 / 2 : ℝ)) * ‖x‖ := by
  set t1 := smT1 (P := P) δ r ψ a with ht1
  have ht1p : 0 < t1 := smT1_pos δ r ψ a
  have ht11 : t1 ≤ 1 := by
    rw [ht1]; unfold smT1
    rw [div_le_one (by positivity)]
    have := norm_nonneg ((profRot (P := P) δ r ψ).Bop δ (a + 1))
    nlinarith
  set ω := (semi P ((profRot (P := P) δ r ψ).Bop δ a)).lam with hω
  have hω0 : 0 < ω := Volt.Data.lam_pos _
  refine ⟨2 + 4 * t1 ^ (-(1 / 2 : ℝ)) * exp ω, by positivity, fun τ hτ hτ1 x => ?_⟩
  have hτp : 1 ≤ τ ^ (-(1 / 2 : ℝ)) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hτ hτ1 (by norm_num)
  have hτn : 0 ≤ τ ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hτ.le _
  have hk : 0 ≤ 4 * t1 ^ (-(1 / 2 : ℝ)) * exp ω := by positivity
  rcases le_or_gt τ t1 with h | h
  · obtain ⟨b, hb, hn⟩ := Tq_smooth_short δ r ψ a hτ h x
    refine ⟨b, hb, hn.trans ?_⟩
    have : 0 ≤ τ ^ (-(1 / 2 : ℝ)) * ‖x‖ := mul_nonneg hτn (norm_nonneg _)
    nlinarith
  · have hd : 0 ≤ τ - t1 := by linarith
    obtain ⟨b, hb, hn⟩ := Tq_smooth_short δ r ψ a ht1p le_rfl (Tq δ r ψ a (τ - t1) x)
    refine ⟨b, ?_, ?_⟩
    · rw [hb, ← ContinuousLinearMap.comp_apply, ← Tq_add δ r ψ a t1 (τ - t1) ht1p.le hd]
      congr 2; ring
    · have hy : ‖Tq δ r ψ a (τ - t1) x‖ ≤ 2 * exp ω * ‖x‖ := by
        calc _ ≤ ‖Tq δ r ψ a (τ - t1)‖ * ‖x‖ := (Tq δ r ψ a (τ - t1)).le_opNorm x
          _ ≤ (2 * exp (ω * (τ - t1))) * ‖x‖ :=
              mul_le_mul_of_nonneg_right (Tq_norm δ r ψ a hd) (norm_nonneg _)
          _ ≤ (2 * exp ω) * ‖x‖ := by
              gcongr
              nlinarith
      have hxn := norm_nonneg x
      calc ‖b‖ ≤ 2 * t1 ^ (-(1 / 2 : ℝ)) * ‖Tq δ r ψ a (τ - t1) x‖ := hn
        _ ≤ 2 * t1 ^ (-(1 / 2 : ℝ)) * (2 * exp ω * ‖x‖) :=
            mul_le_mul_of_nonneg_left hy (by positivity)
        _ = (4 * t1 ^ (-(1 / 2 : ℝ)) * exp ω) * ‖x‖ := by ring
        _ ≤ (4 * t1 ^ (-(1 / 2 : ℝ)) * exp ω) * (τ ^ (-(1 / 2 : ℝ)) * ‖x‖) := by
            apply mul_le_mul_of_nonneg_left _ hk
            nlinarith
        _ ≤ (2 + 4 * t1 ^ (-(1 / 2 : ℝ)) * exp ω) * τ ^ (-(1 / 2 : ℝ)) * ‖x‖ := by
            nlinarith [mul_nonneg hτn hxn]


lemma inclH_congr_src {s s' t : ℝ} (e : s = s') (h : t ≤ s) (h' : t ≤ s') (x : Hd P) :
    inclH P s t h x = inclH P s' t h' x := by subst e; rfl

/-- Short-time part of the `smoothing` field (levels `-2 → -1`): for `t ∈ (0, 1]`,
`‖e^{tL} h‖_{-1} ≤ C (1 + 1/√t) ‖h‖_{-2}`. The range `t > 1` needs the spectral gap. -/
theorem Tq_smoothing_short_field (δ r ψ : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ τ : ℝ, 0 < τ → τ ≤ 1 → ∀ h : Hd P,
    ∃ b : Hd P, inclH P (-1) (-2) (by norm_num) b = Tq δ r ψ (-2) τ h ∧
      ‖b‖ ≤ C * (1 + 1 / Real.sqrt τ) * ‖h‖ := by
  obtain ⟨C, hC, H⟩ := Tq_smooth_unit (P := P) δ r ψ (-2)
  refine ⟨C, hC, fun τ hτ hτ1 h => ?_⟩
  obtain ⟨b, hb, hn⟩ := H τ hτ hτ1 h
  refine ⟨b, ?_, ?_⟩
  · rw [← hb]; exact inclH_congr_src (by norm_num) _ _ b
  · have e : τ ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt τ := by
      rw [Real.rpow_neg hτ.le, Real.sqrt_eq_rpow]; simp
    rw [e] at hn
    refine hn.trans ?_
    have : 0 ≤ C * ‖h‖ := mul_nonneg hC.le (norm_nonneg _)
    nlinarith

end T1
end Kuramoto
