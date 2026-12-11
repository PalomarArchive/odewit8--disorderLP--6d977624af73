module

public import KuramotoLean.T1.SemigroupVolterra

/-!
# Singular Gronwall a priori bound for the Dyson-Duhamel semigroup (T1-3, smoothing)

If `‖S(t) y‖ ≤ a t^{-1/2}` then `‖T(t) y‖ ≤ 2 a t^{-1/2}` for `t ≤ t₁ = 1/(12 c‖B‖ + 1)²`.
The proof is the weighted-sup form of Henry's Lemma 7.1.1: with
`G = sup_{s ≤ t₁} s^{1/2} ‖T(s) y‖` (finite since `T` is bounded), Duhamel and the bound
`∫₀ˢ (s-r)^{-1/2} r^{-1/2} dr ≤ 6` give `G ≤ a + G/2`.
-/

@[expose] public section

noncomputable section

namespace Kuramoto
namespace Volt

open MeasureTheory intervalIntegral Set Real

lemma beta_bound {s : ℝ} (hs : 0 < s) :
    IntervalIntegrable (fun r : ℝ => (s / 2) ^ (-(1 / 2 : ℝ)) *
      (r ^ (-(1 / 2 : ℝ)) + (s - r) ^ (-(1 / 2 : ℝ)))) volume 0 s ∧
    ∫ r in (0 : ℝ)..s, (s / 2) ^ (-(1 / 2 : ℝ)) *
      (r ^ (-(1 / 2 : ℝ)) + (s - r) ^ (-(1 / 2 : ℝ))) ≤ 6 := by
  have h1 : IntervalIntegrable (fun r : ℝ => r ^ (-(1 / 2 : ℝ))) volume 0 s :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have h2 : IntervalIntegrable (fun r : ℝ => (s - r) ^ (-(1 / 2 : ℝ))) volume 0 s := by
    have := h1.comp_sub_left s
    simpa using this.symm
  refine ⟨(h1.add h2).const_mul _, ?_⟩
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add h1 h2]
  have i1 : ∫ r in (0 : ℝ)..s, r ^ (-(1 / 2 : ℝ)) = 2 * s ^ (1 / 2 : ℝ) := by
    rw [integral_rpow (Or.inl (by norm_num))]
    rw [show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, Real.zero_rpow (by norm_num)]
    ring
  have i2 : ∫ r in (0 : ℝ)..s, (s - r) ^ (-(1 / 2 : ℝ)) = 2 * s ^ (1 / 2 : ℝ) := by
    rw [intervalIntegral.integral_comp_sub_left (fun r : ℝ => r ^ (-(1 / 2 : ℝ))) s]
    simpa using i1
  rw [i1, i2]
  have hw : 0 < (s / 2) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
  have e1 : s ^ (1 / 2 : ℝ) = (2 : ℝ) ^ (1 / 2 : ℝ) * (s / 2) ^ (1 / 2 : ℝ) := by
    rw [← Real.mul_rpow (by norm_num) (by positivity)]; congr 1; ring
  have e2 : (s / 2) ^ (-(1 / 2 : ℝ)) = ((s / 2) ^ (1 / 2 : ℝ))⁻¹ := Real.rpow_neg (by positivity) _
  have hv : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 3 / 2 := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_le_left (by norm_num)]; norm_num
  rw [e2, e1]
  have : ((s / 2) ^ (1 / 2 : ℝ))⁻¹ * (2 * ((2 : ℝ) ^ (1 / 2 : ℝ) * (s / 2) ^ (1 / 2 : ℝ)) +
      2 * ((2 : ℝ) ^ (1 / 2 : ℝ) * (s / 2) ^ (1 / 2 : ℝ))) = 4 * (2 : ℝ) ^ (1 / 2 : ℝ) := by
    field_simp; ring
  rw [this]; linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem smooth_apriori (D : Data E) (y : E) {a : ℝ} (ha : 0 ≤ a)
    (hS : ∀ t, 0 < t → ‖D.S t y‖ ≤ a * t ^ (-(1 / 2 : ℝ))) {t : ℝ} (ht : 0 < t)
    (ht1 : t ≤ 1 / (12 * (D.c * ‖D.B‖) + 1) ^ 2) :
    ‖D.Tmap t y‖ ≤ 2 * a * t ^ (-(1 / 2 : ℝ)) := by
  set β := D.c * ‖D.B‖ with hβ
  have hβ0 : 0 ≤ β := mul_nonneg D.c_nonneg (norm_nonneg _)
  set t1 := 1 / (12 * β + 1) ^ 2 with ht1d
  have ht1pos : 0 < t1 := by positivity
  set val : ℝ → ℝ := fun s => s ^ (1 / 2 : ℝ) * ‖D.Tmap s y‖ with hval
  set G := sSup (val '' Ioc 0 t1) with hG
  have hbdd : BddAbove (val '' Ioc 0 t1) := by
    refine ⟨t1 ^ (1 / 2 : ℝ) * (2 * exp (D.lam * t1) * ‖y‖), ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    have hs0 : 0 ≤ s := hs.1.le
    have h1 : s ^ (1 / 2 : ℝ) ≤ t1 ^ (1 / 2 : ℝ) := Real.rpow_le_rpow hs0 hs.2 (by norm_num)
    have h2 : ‖D.Tmap s y‖ ≤ 2 * exp (D.lam * t1) * ‖y‖ := by
      calc ‖D.Tmap s y‖ ≤ ‖D.Tmap s‖ * ‖y‖ := (D.Tmap s).le_opNorm y
        _ ≤ (2 * exp (D.lam * s)) * ‖y‖ := by gcongr; exact D.Tmap_norm hs0
        _ ≤ (2 * exp (D.lam * t1)) * ‖y‖ := by
            gcongr; exact D.lam_pos.le
            exact hs.2
    exact mul_le_mul h1 h2 (norm_nonneg _) (Real.rpow_nonneg ht1pos.le _)
  have hG0 : ∀ r ∈ Ioc 0 t1, val r ≤ G := fun r hr => le_csSup hbdd ⟨r, hr, rfl⟩
  have hGnn : 0 ≤ G := by
    have := hG0 t1 ⟨ht1pos, le_rfl⟩
    exact le_trans (mul_nonneg (Real.rpow_nonneg ht1pos.le _) (norm_nonneg _)) this
  -- key inequality
  have key : ∀ s ∈ Ioc 0 t1, val s ≤ a + G / 2 := by
    intro s hs
    have hs0 : 0 < s := hs.1
    have hDu := D.Tmap_duhamel y hs0.le
    have hint : ‖∫ r in (0 : ℝ)..s, D.K (s - r) (D.B (D.Tmap r y))‖ ≤
        ∫ r in (0 : ℝ)..s, β * (G) * ((s / 2) ^ (-(1 / 2 : ℝ)) *
          (r ^ (-(1 / 2 : ℝ)) + (s - r) ^ (-(1 / 2 : ℝ)))) := by
      refine intervalIntegral.norm_integral_le_of_norm_le hs0.le ?_
        (((beta_bound hs0).1).const_mul _)
      have hae : ∀ᵐ r : ℝ, r ∉ ({s} : Set ℝ) := (Set.countable_singleton s).ae_notMem volume
      filter_upwards [hae] with r hrs hr
      have hrs' : r < s := lt_of_le_of_ne hr.2 (fun h => hrs (by simp [h]))
      have hr0 : 0 < r := hr.1
      have hrt1 : r ∈ Ioc 0 t1 := ⟨hr0, hr.2.trans hs.2⟩
      have hK := D.K_norm (s - r) (sub_pos.2 hrs')
      have hGr : ‖D.Tmap r y‖ ≤ G * r ^ (-(1 / 2 : ℝ)) := by
        have h1 : r ^ (1 / 2 : ℝ) * ‖D.Tmap r y‖ ≤ G := (hG0 r hrt1)
        have h2 : r ^ (-(1 / 2 : ℝ)) * r ^ (1 / 2 : ℝ) = 1 := by
          rw [← Real.rpow_add hr0]; norm_num
        calc ‖D.Tmap r y‖ = r ^ (-(1 / 2 : ℝ)) * (r ^ (1 / 2 : ℝ) * ‖D.Tmap r y‖) := by
              rw [← mul_assoc, h2, one_mul]
          _ ≤ r ^ (-(1 / 2 : ℝ)) * G :=
              mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hr0.le _)
          _ = _ := by ring
      have hmain : ‖D.K (s - r) (D.B (D.Tmap r y))‖ ≤
          β * (G) * ((s - r) ^ (-(1 / 2 : ℝ)) * r ^ (-(1 / 2 : ℝ))) := by
        calc _ ≤ ‖D.K (s - r)‖ * ‖D.B (D.Tmap r y)‖ := (D.K (s - r)).le_opNorm _
          _ ≤ (D.c * (s - r) ^ (-(1 / 2 : ℝ))) * (‖D.B‖ * ‖D.Tmap r y‖) :=
              mul_le_mul hK (D.B.le_opNorm _) (norm_nonneg _)
                (mul_nonneg D.c_nonneg (Real.rpow_nonneg (sub_pos.2 hrs').le _))
          _ ≤ (D.c * (s - r) ^ (-(1 / 2 : ℝ))) * (‖D.B‖ * (G * r ^ (-(1 / 2 : ℝ)))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hGr (norm_nonneg _))
                (mul_nonneg D.c_nonneg (Real.rpow_nonneg (sub_pos.2 hrs').le _))
          _ = _ := by rw [hβ]; ring
      refine hmain.trans ?_
      have hdom : (s - r) ^ (-(1 / 2 : ℝ)) * r ^ (-(1 / 2 : ℝ)) ≤
          (s / 2) ^ (-(1 / 2 : ℝ)) * (r ^ (-(1 / 2 : ℝ)) + (s - r) ^ (-(1 / 2 : ℝ))) := by
        have hp1 : 0 < r ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hr0 _
        have hp2 : 0 < (s - r) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos (sub_pos.2 hrs') _
        have hk : 0 < (s / 2) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos (by positivity) _
        rcases le_or_gt r (s / 2) with hh | hh
        · have : (s - r) ^ (-(1 / 2 : ℝ)) ≤ (s / 2) ^ (-(1 / 2 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
          nlinarith [mul_le_mul_of_nonneg_right this hp1.le]
        · have : r ^ (-(1 / 2 : ℝ)) ≤ (s / 2) ^ (-(1 / 2 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hh.le (by norm_num)
          nlinarith [mul_le_mul_of_nonneg_right this hp2.le]
      have hc : 0 ≤ β * G := mul_nonneg hβ0 hGnn
      calc β * G * ((s - r) ^ (-(1 / 2 : ℝ)) * r ^ (-(1 / 2 : ℝ)))
          ≤ β * G * ((s / 2) ^ (-(1 / 2 : ℝ)) * (r ^ (-(1 / 2 : ℝ)) + (s - r) ^ (-(1 / 2 : ℝ)))) :=
            mul_le_mul_of_nonneg_left hdom hc
        _ = _ := by ring
    rw [intervalIntegral.integral_const_mul] at hint
    have hB6 := (beta_bound hs0).2
    have hSy := hS s hs0
    have hnorm : ‖D.Tmap s y‖ ≤ a * s ^ (-(1 / 2 : ℝ)) + β * G * 6 := by
      rw [hDu]
      calc _ ≤ ‖D.S s y‖ + ‖∫ r in (0 : ℝ)..s, D.K (s - r) (D.B (D.Tmap r y))‖ := norm_add_le _ _
        _ ≤ a * s ^ (-(1 / 2 : ℝ)) + β * G * 6 := by
            gcongr
            exact hint.trans (mul_le_mul_of_nonneg_left hB6 (mul_nonneg hβ0 hGnn))
    have hsq : s ^ (1 / 2 : ℝ) * s ^ (-(1 / 2 : ℝ)) = 1 := by
      rw [← Real.rpow_add hs0]; norm_num
    have hsqle : s ^ (1 / 2 : ℝ) ≤ 1 / (12 * β + 1) := by
      have : s ≤ (1 / (12 * β + 1)) ^ 2 := by
        rw [div_pow, one_pow]
        exact hs.2
      calc s ^ (1 / 2 : ℝ) ≤ ((1 / (12 * β + 1)) ^ 2) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow hs0.le this (by norm_num)
        _ = 1 / (12 * β + 1) := by
            rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity)]
    have hGe : 0 ≤ G := hGnn
    calc val s = s ^ (1 / 2 : ℝ) * ‖D.Tmap s y‖ := rfl
      _ ≤ s ^ (1 / 2 : ℝ) * (a * s ^ (-(1 / 2 : ℝ)) + β * G * 6) :=
          mul_le_mul_of_nonneg_left hnorm (Real.rpow_nonneg hs0.le _)
      _ = a + 6 * β * G * s ^ (1 / 2 : ℝ) := by
          have : s ^ (1 / 2 : ℝ) * (a * s ^ (-(1 / 2 : ℝ))) = a := by
            calc _ = a * (s ^ (1 / 2 : ℝ) * s ^ (-(1 / 2 : ℝ))) := by ring
              _ = a := by rw [hsq, mul_one]
          rw [mul_add, this]; ring
      _ ≤ a + G / 2 := by
          have h12 : 6 * β * (1 / (12 * β + 1)) ≤ 1 / 2 := by
            rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
          have : 6 * β * G * s ^ (1 / 2 : ℝ) ≤ 6 * β * G * (1 / (12 * β + 1)) :=
            mul_le_mul_of_nonneg_left hsqle (by positivity)
          have h3 : 6 * β * G * (1 / (12 * β + 1)) ≤ G / 2 := by
            calc _ = G * (6 * β * (1 / (12 * β + 1))) := by ring
              _ ≤ G * (1 / 2) := mul_le_mul_of_nonneg_left h12 hGe
              _ = _ := by ring
          linarith
  have hne : (val '' Ioc 0 t1).Nonempty := ⟨_, ⟨t1, ⟨ht1pos, le_rfl⟩, rfl⟩⟩
  have hGle : G ≤ a + G / 2 := by
    refine csSup_le hne ?_
    rintro _ ⟨s, hs, rfl⟩
    exact key s hs
  have hG2 : G ≤ 2 * a := by linarith
  have hvt : val t ≤ 2 * a := (hG0 t ⟨ht, ht1⟩).trans hG2
  have h2 : t ^ (-(1 / 2 : ℝ)) * t ^ (1 / 2 : ℝ) = 1 := by
    rw [← Real.rpow_add ht]; norm_num
  calc ‖D.Tmap t y‖ = t ^ (-(1 / 2 : ℝ)) * val t := by
        simp only [hval]; rw [← mul_assoc, h2, one_mul]
    _ ≤ t ^ (-(1 / 2 : ℝ)) * (2 * a) := mul_le_mul_of_nonneg_left hvt (Real.rpow_nonneg ht.le _)
    _ = 2 * a * t ^ (-(1 / 2 : ℝ)) := by ring

end Volt
end Kuramoto
