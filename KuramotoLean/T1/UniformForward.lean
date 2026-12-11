module

public import KuramotoLean.T1.Smoothing
public import KuramotoLean.T1.UniformBase
public import KuramotoLean.T1.SemigroupIncrement

/-! # T1-5: forward smoothing and Hölder continuity at zero disorder -/

@[expose] public section

noncomputable section

open Real
namespace Kuramoto.T1

variable {P : Params}

private lemma Tq_apply_add (δ r ψ a : ℝ) {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) (x : Hd P) :
    Tq δ r ψ a (t + u) x = Tq δ r ψ a t (Tq δ r ψ a u x) :=
  DFunLike.congr_fun (Tq_add δ r ψ a t u ht hu) x

private lemma Tq_apply_incl (δ r ψ : ℝ) {s a : ℝ} (h : a ≤ s) (t : ℝ) (x : Hd P) :
    inclH P s a h (Tq δ r ψ s t x) = Tq δ r ψ a t (inclH P s a h x) :=
  DFunLike.congr_fun (Tq_incl δ r ψ h t) x

private lemma smooth_step (δ r ψ a b : ℝ) (hb : b = a + 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ t, 0 < t → t ≤ 1 → ∀ x : Hd P,
    ∃ y : Hd P, inclH P b a (by linarith) y = Tq δ r ψ a t x ∧
      ‖y‖ ≤ C * t ^ (-(1/2 : ℝ)) * ‖x‖ := by
  subst b
  exact Tq_smooth_unit δ r ψ a

/-- Two lifts for a short orbit, in levels minus one and one. Their bounds
are the endpoint estimates used in the time-increment calculation. -/
private lemma forward_short_lifts (δ r M : ℝ) (hM : 0 < M)
    (hbound : ∀ t : ℝ, 0 ≤ t → ∀ x : Hd P, ‖Tq δ r 0 (-1) t x‖ ≤ M * ‖x‖) :
    ∃ A : ℝ, 0 < A ∧ ∃ D : ℝ, 0 < D ∧ ∀ t, 0 < t → t ≤ 1 → ∀ x : Hd P,
    ∃ y z : Hd P, inclH P (-1) (-2) (by norm_num) y = Tq δ r 0 (-2) t x ∧
      inclH P 1 (-1) (by norm_num) z = y ∧
      ‖y‖ ≤ A * t ^ (-(1/2 : ℝ)) * ‖x‖ ∧ ‖z‖ ≤ D * t ^ (-(3/2 : ℝ)) * ‖x‖ := by
  obtain ⟨A, hA, H⟩ := smooth_step (P := P) δ r 0 (-2) (-1) (by norm_num)
  obtain ⟨B, hB, I⟩ := smooth_step (P := P) δ r 0 (-1) 0 (by norm_num)
  obtain ⟨C, hC, G⟩ := smooth_step (P := P) δ r 0 0 1 (by norm_num)
  let k := (1/3 : ℝ) ^ (-(1/2 : ℝ))
  have hk : 0 < k := Real.rpow_pos_of_pos (by norm_num) _
  refine ⟨M * A * k, by positivity, C * B * A * k ^ 3, by positivity, fun t ht ht1 x => ?_⟩
  let s := t / 3
  have hs : 0 < s := by dsimp [s]; positivity
  have hs1 : s ≤ 1 := by dsimp [s]; linarith
  obtain ⟨a, ha, hna⟩ := H s hs hs1 x
  obtain ⟨b, hb, hnb⟩ := I s hs hs1 a
  obtain ⟨z, hz, hnz⟩ := G s hs hs1 b
  let y := Tq δ r 0 (-1) (s+s) a
  refine ⟨y, z, ?_, ?_, ?_, ?_⟩
  · dsimp [y]
    rw [Tq_apply_incl, ha, ← Tq_apply_add δ r 0 (-2) (add_nonneg hs.le hs.le) hs.le,
      show s + s + s = t by dsimp [s]; ring]
  · rw [← inclH_trans P (m := 0) (by norm_num) (by norm_num), hz,
      Tq_apply_incl, hb, ← Tq_apply_add δ r 0 (-1) hs.le hs.le]
  all_goals
    have hpow : s ^ (-(1/2 : ℝ)) = k * t ^ (-(1/2 : ℝ)) := by
      rw [show s = (1/3 : ℝ) * t by dsimp [s]; ring, Real.mul_rpow (by norm_num) ht.le]
  · calc
      ‖y‖ ≤ M * ‖a‖ := hbound _ (add_nonneg hs.le hs.le) _
      _ ≤ M * (A * s ^ (-(1/2 : ℝ)) * ‖x‖) := by gcongr
      _ = _ := by rw [hpow]; ring
  · calc
      ‖z‖ ≤ C * s ^ (-(1/2 : ℝ)) * ‖b‖ := hnz
      _ ≤ C * s ^ (-(1/2 : ℝ)) * (B * s ^ (-(1/2 : ℝ)) * ‖a‖) := by gcongr
      _ ≤ C * s ^ (-(1/2 : ℝ)) * (B * s ^ (-(1/2 : ℝ)) * (A * s ^ (-(1/2 : ℝ)) * ‖x‖)) := by
        gcongr
      _ = (C * B * A * k ^ 3) * (t ^ (-(1/2 : ℝ))) ^ (3 : ℕ) * ‖x‖ := by rw [hpow]; ring
      _ = _ := by rw [← Real.rpow_mul_natCast ht.le]; norm_num


private lemma short_time_powers {u t ε : ℝ} (hu : 0 < u) (ht : 0 < t)
    (hu' : u ≤ t) (hε : ε ≤ 1) :
    u * t ^ (-(3/2 : ℝ)) ≤ u ^ ε * t ^ (-(1/2 + ε)) := by
  calc
    _ = u ^ ε * (u ^ (1-ε) * t ^ (-(3/2 : ℝ))) := by
      rw [← mul_assoc, ← Real.rpow_add hu]; simp
    _ ≤ u ^ ε * (t ^ (1-ε) * t ^ (-(3/2 : ℝ))) := by
      gcongr
    _ = _ := by rw [← Real.rpow_add ht]; congr 2; ring

private lemma long_time_powers {u t ε : ℝ} (ht : 0 < t) (hut : t ≤ u) (hε : 0 ≤ ε) :
    t ^ (-(1/2 : ℝ)) ≤ u ^ ε * t ^ (-(1/2 + ε)) := by
  calc
    _ = t ^ ε * t ^ (-(1/2 + ε)) := by rw [← Real.rpow_add ht]; congr 1; ring
    _ ≤ _ := by gcongr

/-- Smoothing and increment estimates at phase zero from one-step smoothing and
the level-one time derivative. The constants are uniform in the Hölder exponent. -/
private theorem forward_estimates_aux (δ r M N : ℝ) (hM : 0 < M) (hN : 0 < N)
    (hbound : ∀ t : ℝ, 0 ≤ t → ∀ x : Hd P, ‖Tq δ r 0 (-1) t x‖ ≤ M * ‖x‖)
    (hinc : ∀ u : ℝ, 0 < u → u ≤ 1 → ∀ z : Hd P,
      ‖inclH P 1 (-1) (by norm_num) (Tq δ r 0 1 u z - z)‖ ≤ N * u * ‖z‖) :
    ∃ C : ℝ, 0 < C ∧ ∀ t, 0 < t → ∀ x : Hd P, ∃ y : Hd P,
      inclH P (-1) (-2) (by norm_num) y = Tq δ r 0 (-2) t x ∧
      ‖y‖ ≤ C * (1 + 1 / sqrt t) * ‖x‖ ∧
      ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → ∀ u : ℝ, 0 ≤ u →
        ‖Tq δ r 0 (-1) u y - y‖ ≤ C * u ^ ε * (1 + t ^ (-(1/2 + ε))) * ‖x‖ := by
  obtain ⟨A, hA, D, hD, H⟩ := forward_short_lifts δ r M hM hbound
  let C := M * (A + (M + 1) * A + N * D)
  have hc : 0 < C := by dsimp [C]; positivity
  have hcA : M * A ≤ C := by dsimp [C]; gcongr; linarith [mul_pos (by linarith : 0 < M+1) hA, mul_pos hN hD]
  have hcL : M * ((M + 1) * A) ≤ C := by dsimp [C]; gcongr; linarith [mul_pos hN hD]
  have hcN : M * (N * D) ≤ C := by dsimp [C]; gcongr; linarith [mul_pos (by linarith : 0 < M+1) hA]
  refine ⟨C, hc, fun t ht x => ?_⟩
  let s := min t 1
  have hs : 0 < s := lt_min ht one_pos
  have hs1 : s ≤ 1 := min_le_right _ _
  have hv : 0 ≤ t - s := sub_nonneg.mpr (min_le_left _ _)
  obtain ⟨a, z, ha, hz, hna, hnz⟩ := H s hs hs1 x
  let y := Tq δ r 0 (-1) (t-s) a
  have hexp (α : ℝ) : s ^ α ≤ 1 + t ^ α := by
    rcases le_total t 1 with h | h
    · simp [s, min_eq_left h]
    · simp [s, min_eq_right h, Real.rpow_nonneg ht.le]
  refine ⟨y, ?_, ?_, fun ε hε hε1 u hu => ?_⟩
  · dsimp [y]
    rw [Tq_apply_incl, ha, ← Tq_apply_add δ r 0 (-2) hv hs.le, sub_add_cancel]
  · have hroot : t ^ (-(1/2 : ℝ)) = 1 / sqrt t := by rw [Real.rpow_neg ht.le, Real.sqrt_eq_rpow]; simp
    calc
      ‖y‖ ≤ M * ‖a‖ := hbound _ hv _
      _ ≤ M * (A * s ^ (-(1/2 : ℝ)) * ‖x‖) := by gcongr
      _ = (M * A) * s ^ (-(1/2 : ℝ)) * ‖x‖ := by ring
      _ ≤ C * (1 + t ^ (-(1/2 : ℝ))) * ‖x‖ := by gcongr; exact hexp _
      _ = _ := by rw [hroot]
  · rcases hu.eq_or_lt with rfl | hup
    · simp [Tq_zero, Real.zero_rpow hε.ne']
    have commute : Tq δ r 0 (-1) u y - y =
        Tq δ r 0 (-1) (t-s) (Tq δ r 0 (-1) u a - a) := by
      dsimp [y]
      rw [map_sub, ← Tq_apply_add δ r 0 (-1) hu hv, ← Tq_apply_add δ r 0 (-1) hv hu, add_comm u]
    rw [commute]
    apply (hbound _ hv _).trans
    rcases le_total u s with hus | hsu
    · have hdiff : Tq δ r 0 (-1) u a - a = inclH P 1 (-1) (by norm_num) (Tq δ r 0 1 u z - z) := by
        rw [map_sub, Tq_apply_incl, hz]
      rw [hdiff]
      calc
        _ ≤ M * (N * u * ‖z‖) := by gcongr; exact hinc u hup (hus.trans hs1) z
        _ ≤ M * (N * u * (D * s ^ (-(3/2 : ℝ)) * ‖x‖)) := by gcongr
        _ = (M * (N * D)) * (u * s ^ (-(3/2 : ℝ))) * ‖x‖ := by ring
        _ ≤ C * (u ^ ε * s ^ (-(1/2 + ε))) * ‖x‖ := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul hcN
            (short_time_powers (ε := ε) hup hs hus (by linarith)) (by positivity) hc.le) (norm_nonneg _)
        _ ≤ C * (u ^ ε * (1 + t ^ (-(1/2 + ε)))) * ‖x‖ := by gcongr; exact hexp _
        _ = _ := by ring
    · have hdiff : ‖Tq δ r 0 (-1) u a - a‖ ≤ (M+1) * ‖a‖ := by
        linarith [norm_sub_le (Tq δ r 0 (-1) u a) a, hbound u hu a]
      calc
        _ ≤ M * ((M+1) * ‖a‖) := by gcongr
        _ ≤ M * ((M+1) * (A * s ^ (-(1/2 : ℝ)) * ‖x‖)) := by gcongr
        _ = (M * ((M+1) * A)) * s ^ (-(1/2 : ℝ)) * ‖x‖ := by ring
        _ ≤ C * (u ^ ε * s ^ (-(1/2 + ε))) * ‖x‖ := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul hcL
            (long_time_powers hs hsu hε.le) (by positivity) hc.le) (norm_nonneg _)
        _ ≤ C * (u ^ ε * (1 + t ^ (-(1/2 + ε)))) * ‖x‖ := by gcongr; exact hexp _
        _ = _ := by ring


/-- Global smoothing and time increments from a uniform base-level bound. -/
theorem Tq_forward_fields_of_bound (P : Params) (δ r M : ℝ) (hM : 0 < M)
    (hbound : ∀ t : ℝ, 0 ≤ t → ∀ x : Hd P, ‖Tq δ r 0 (-1) t x‖ ≤ M*‖x‖) :
    ∃ C : ℝ, 0 < C ∧
      (∀ ψ t (x : Hd P), 0 < t → ∃ b : Hd P,
        inclH P (-1) (-2) (by norm_num) b = Tq δ r ψ (-2) t x ∧
        ‖b‖ ≤ C * (1 + 1 / sqrt t) * ‖x‖) ∧
      (∀ ε : ℝ, 0 < ε → ε < 1 / 2 → ∀ ψ t u (x : Hd P), 0 < t → 0 ≤ u → ∃ b : Hd P,
        inclH P (-1) (-2) (by norm_num) b = Tq δ r ψ (-2) (t+u) x - Tq δ r ψ (-2) t x ∧
        ‖b‖ ≤ C * u ^ ε * (1 + t ^ (-(1/2 + ε))) * ‖x‖) := by
  obtain ⟨N, hN, step⟩ := Tq_increment_unit P δ r 0 1 1 (by norm_num) le_rfl
  have hn (u : ℝ) (hu : 0 < u) (hu1 : u ≤ 1) (z : Hd P) :
      ‖inclH P 1 (-1) (by norm_num) (Tq δ r 0 1 u z - z)‖ ≤ N * u * ‖z‖ := by
    simpa only [Real.rpow_one, show (1 - 2 * 1 : ℝ) = -1 by norm_num] using step u hu hu1 z
  obtain ⟨C, hC, HC⟩ := forward_estimates_aux δ r M N hM hN hbound hn
  have hrot (ψ t : ℝ) (x : Hd P) :
      rotH P ψ (Tq δ r 0 (-2) t x) = Tq δ r ψ (-2) t (rotH P ψ x) :=
    (DFunLike.congr_fun (Tq_rot (P := P) δ r ψ (-2) t) x).symm
  refine ⟨C, hC, ?_, ?_⟩
  · intro ψ t x ht
    obtain ⟨y, hy, hny, _⟩ := HC t ht (rotH P (-ψ) x)
    refine ⟨rotH P ψ y, ?_, ?_⟩
    · rw [← ProfileData.rotH_inclH, hy, hrot, rotH_cancel']
    · rw [norm_rotH] at hny ⊢
      exact hny
  · intro ε hε hε1 ψ t u x ht hu
    obtain ⟨y, hy, _, H⟩ := HC t ht (rotH P (-ψ) x)
    refine ⟨rotH P ψ (Tq δ r 0 (-1) u y - y), ?_, ?_⟩
    · rw [← ProfileData.rotH_inclH, map_sub, Tq_apply_incl, hy, ← Tq_apply_add δ r 0 (-2) hu ht.le,
        add_comm u, map_sub, hrot, hrot, rotH_cancel']
    · have h := H ε hε hε1 u hu
      rw [norm_rotH] at h ⊢
      exact h

/-- The uniform `smoothing` and `cont` fields of the forward flow at zero disorder.
The same constant works for every phase and every exponent in `(0, 1/2)`. -/
theorem Tq_forward_zero_fields (P : Params) (hK : 1 < P.K) :
    let r := (stBranch P hK).r₀
    ∃ C : ℝ, 0 < C ∧
      (∀ ψ t (x : Hd P), 0 < t → ∃ b : Hd P,
        inclH P (-1) (-2) (by norm_num) b = Tq 0 r ψ (-2) t x ∧
        ‖b‖ ≤ C * (1 + 1 / sqrt t) * ‖x‖) ∧
      (∀ ε : ℝ, 0 < ε → ε < 1 / 2 → ∀ ψ t u (x : Hd P), 0 < t → 0 ≤ u → ∃ b : Hd P,
        inclH P (-1) (-2) (by norm_num) b = Tq 0 r ψ (-2) (t+u) x - Tq 0 r ψ (-2) t x ∧
        ‖b‖ ≤ C * u ^ ε * (1 + t ^ (-(1/2 + ε))) * ‖x‖) := by
  exact Tq_forward_fields_of_bound P 0 _ _ (exp_pos _) (fun _ ht x => Tq_norm_uniform_zero P hK ht x)

end Kuramoto.T1
