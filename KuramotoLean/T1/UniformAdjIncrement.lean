module

public import KuramotoLean.T1.UniformBase
public import KuramotoLean.T1.SemigroupIncrement
public import KuramotoLean.T1.UniformAdjRegularity

/-! # T1-5: the projected adjoint increment bound (B.12) at zero disorder -/

@[expose] public section

noncomputable section

open Real

namespace Kuramoto.T1

open SpecEnergy

/-- An increment on level `a` with input at level `s=a+2β`. At large times
the final unit of evolution regularizes a uniformly bounded level-one orbit. -/
private theorem adj_increment_base (P : Params) (δ r K : ℝ) (hK0 : 0 < K)
    (hb : ∀ t : ℝ, 0 ≤ t → ∀ u : Hd P, ‖Taq δ r 0 1 t u‖ ≤ K*‖u‖) (s a β : ℝ)
    (ha : 1 ≤ a) (ha3 : a ≤ 3) (hs : a = s-2*β) (hβ : 0 ≤ β) (hβ1 : β ≤ 1) :
    ∃ C > (0:ℝ), ∀ t, 0 < t → ∀ x : Hd P, ∃ b : Hd P,
      inclH P a 1 ha b = Taq δ r 0 1 t (inclH P s 1 (by linarith) x) -
        inclH P s 1 (by linarith) x ∧ ‖b‖ ≤ C * t^β * ‖x‖ := by
  obtain ⟨M, hM, hunit⟩ := Taq_increment_unit P δ r 0 s β hβ hβ1
  obtain ⟨D, hD, htwo⟩ := Taq_smooth_two_unit_at (P := P) δ r
  let C := M + D*K+1
  have hc : 0 < C := by dsimp [C]; positivity
  have has : a ≤ s := by linarith
  let J := inclH P s 1 (ha.trans has)
  refine ⟨C, hc, fun t ht x => ?_⟩
  by_cases ht1 : t ≤ 1
  · let z := Taq δ r 0 s t x - x
    refine ⟨inclH P s a has z, ?_, ?_⟩
    · rw [inclH_trans]
      change J (Taq δ r 0 s t x - x) = _
      rw [map_sub]
      exact congrArg (fun y => y - J x) (DFunLike.congr_fun (Taq_incl δ r 0 (ha.trans has) t) x)
    · have h := hunit t ht ht1 x
      have hi : ‖inclH P s a has z‖ ≤ M*t^β*‖x‖ := by subst a; exact h
      refine hi.trans ?_
      gcongr
      dsimp [C]; linarith [mul_nonneg hD.le hK0.le]
  · have h1t : 1 ≤ t := (lt_of_not_ge ht1).le
    let u := Taq δ r 0 1 (t-1) (J x)
    obtain ⟨w, hw, hnorm⟩ := htwo 1 one_pos le_rfl u
    simp only [inv_one, mul_one] at hnorm
    have hu : ‖u‖ ≤ K*‖x‖ :=
      (hb _ (sub_nonneg.mpr h1t) (J x)).trans
        (mul_le_mul_of_nonneg_left (norm_inclH_le P _ x) hK0.le)
    have hcomp : Taq δ r 0 1 1 u = Taq δ r 0 1 t (J x) := by
      have h := Taq_add (P := P) δ r 0 1 1 (t-1) zero_le_one (sub_nonneg.mpr h1t)
      rw [show 1+(t-1) = t by ring] at h
      exact (DFunLike.congr_fun h (J x)).symm
    refine ⟨inclH P 3 a ha3 w - inclH P s a has x, ?_, ?_⟩
    · rw [map_sub, inclH_trans, inclH_trans, hw, hcomp]
    · have hpre : ‖inclH P 3 a ha3 w - inclH P s a has x‖ ≤ (D*K+1)*‖x‖ := by
        calc
          _ ≤ ‖inclH P 3 a ha3 w‖ + ‖inclH P s a has x‖ := norm_sub_le _ _
          _ ≤ D*(K*‖x‖) + ‖x‖ := add_le_add
              ((norm_inclH_le P _ w).trans (hnorm.trans (mul_le_mul_of_nonneg_left hu hD.le)))
              (norm_inclH_le P _ x)
          _ = _ := by ring
      apply hpre.trans
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      calc D*K+1 ≤ C := by dsimp [C]; linarith
           _ ≤ C * t^β := le_mul_of_one_le_right hc.le (Real.one_le_rpow h1t hβ)

/-- Transport a level-one increment by rotation and remove the fixed neutral part
of the input at its original Sobolev level. -/
private theorem adj_increment_phase (P : Params) {δ r : ℝ} (V : V0Data P δ r) (K : ℝ) (hK0 : 0 < K)
    (hb : ∀ t : ℝ, 0 ≤ t → ∀ u : Hd P, ‖Taq δ r 0 1 t u‖ ≤ K*‖u‖) (β β' : ℝ)
    (hβ : 0 ≤ β) (hβ' : 0 ≤ β') (hβs : β+β' ≤ 1) :
    let D := V.prof
    ∃ C > (0:ℝ), ∀ ψ t, 0 < t → ∀ h : Hd P, ∃ b : Hd P,
      inclH P (1+2*β') 1 (by linarith) b =
        Taq δ r ψ 1 t (inclH P (1+2*β+2*β') 1 (by linarith) h) -
          inclH P (1+2*β+2*β') 1 (by linarith) h ∧
      ‖b‖ ≤ C * t^β * ‖h - D.P0adj (1+2*β+2*β') ψ h‖ := by
  let D := V.prof
  let a := 1+2*β'
  let s := 1+2*β+2*β'
  have ha : 1 ≤ a := by dsimp [a]; linarith
  have hs : 1 ≤ s := by dsimp [s]; linarith
  let J := inclH P s 1 hs
  obtain ⟨C,hC,hinc⟩ := adj_increment_base P δ r K hK0 hb s a β ha (by dsimp [a]; linarith)
    (by dsimp [a,s]; ring) hβ (by linarith)
  refine ⟨C,hC,fun ψ t ht h => ?_⟩
  let x := h - D.P0adj s ψ h
  let y := rotH P (-ψ) x
  have hy : rotH P ψ y = x := rotH_cancel' ψ x
  have hrot : rotH P ψ (J y) = J x := by rw [ProfileData.rotH_inclH, hy]
  obtain ⟨b,hb,hbnd⟩ := hinc t ht y
  refine ⟨rotH P ψ b, ?_, ?_⟩
  · change inclH P a 1 ha (rotH P ψ b) = Taq δ r ψ 1 t (J h) - J h
    rw [← ProfileData.rotH_inclH, hb, map_sub, ← Taq_rot_apply _ _ _ _ ht.le, hrot]
    have hJx : J x = J h - D.P0adj 1 ψ (J h) := by
      change J (h - D.P0adj s ψ h) = _
      rw [map_sub]; exact congrArg (fun v => J h - v) (D.P0adj_incl s 1 ψ hs h)
    rw [hJx, map_sub, Taq_P0adj_fixed_of_mode V 1 ψ ht.le]
    abel
  · rw [norm_rotH]
    simpa only [y, norm_rotH] using hbnd

/-- The `Cadj2` and `adj_incr` fields of `LinearInputs` for the concrete
stationary profile, with a common constant at all phases and all positive times. -/
theorem Taq_adj_incr_field_of_bound (P : Params) {δ r : ℝ} (V : V0Data P δ r) (K : ℝ) (hK0 : 0 < K)
    (hb : ∀ t : ℝ, 0 ≤ t → ∀ u : Hd P, ‖Taq δ r 0 1 t u‖ ≤ K*‖u‖) :
    let D := V.prof
    ∃ C : ℝ → ℝ → ℝ, (∀ β β', 0 < C β β') ∧
      ∀ β β' (hβ : 0 ≤ β) (hβ' : 0 ≤ β'), β+β' ≤ 1 → ∀ ψ t (h : Hd P), 0 < t →
        ∃ b : Hd P, inclH P (1+2*β') 1 (by linarith) b =
          Taq δ r ψ 1 t (inclH P (1+2*β+2*β') 1 (by linarith) h) -
            inclH P (1+2*β+2*β') 1 (by linarith) h ∧
          ‖b‖ ≤ C β β' * t^β * ‖h - D.P0adj (1+2*β+2*β') ψ h‖ := by
  classical
  let C (β β' : ℝ) := if H : 0 ≤ β ∧ 0 ≤ β' ∧ β+β' ≤ 1 then
    (adj_increment_phase P V K hK0 hb β β' H.1 H.2.1 H.2.2).choose else 1
  refine ⟨C, fun β β' => ?_, fun β β' hβ hβ' hsum ψ t h ht => ?_⟩
  · dsimp [C]; split
    · rename_i H
      exact (adj_increment_phase P V K hK0 hb β β' H.1 H.2.1 H.2.2).choose_spec.1
    · exact one_pos
  · have H : 0 ≤ β ∧ 0 ≤ β' ∧ β+β' ≤ 1 := ⟨hβ,hβ',hsum⟩
    simp only [C, dite_eq_left H]
    exact (adj_increment_phase P V K hK0 hb β β' hβ hβ' hsum).choose_spec.2 ψ t ht h

/-- The `Cadj2` and `adj_incr` fields of `LinearInputs` for the concrete
zero-disorder profile, with a common constant at all phases and all positive times. -/
theorem Taq_adj_incr_zero_field (P : Params) (hK : 1 < P.K) :
    let r := (stBranch P hK).r₀
    let D := (v0Data_zero P hK).prof
    ∃ C : ℝ → ℝ → ℝ, (∀ β β', 0 < C β β') ∧
      ∀ β β' (hβ : 0 ≤ β) (hβ' : 0 ≤ β'), β+β' ≤ 1 → ∀ ψ t (h : Hd P), 0 < t →
        ∃ b : Hd P, inclH P (1+2*β') 1 (by linarith) b =
          Taq 0 r ψ 1 t (inclH P (1+2*β+2*β') 1 (by linarith) h) -
            inclH P (1+2*β+2*β') 1 (by linarith) h ∧
          ‖b‖ ≤ C β β' * t^β * ‖h - D.P0adj (1+2*β+2*β') ψ h‖ := by
  exact Taq_adj_incr_field_of_bound P (v0Data_zero P hK) _ (exp_pos _)
    (fun _ ht x => Taq_norm_uniform_zero P hK ht x)

end Kuramoto.T1
