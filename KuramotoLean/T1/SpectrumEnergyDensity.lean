module

public import KuramotoLean.T1.SpectrumEnergyOrbit
public import KuramotoLean.T1.DualDensity
public import KuramotoLean.T1.SpectrumEnergyJensen

/-! # Density of smooth mean-zero profiles in the Dirichlet form domain -/

@[expose] public section

noncomputable section

open Real MeasureTheory intervalIntegral

namespace Kuramoto.SpecEnergy

/-- Smooth profiles with zero mean in each class are dense at every Sobolev level. -/
theorem dense_funH_mean_zero (P : Params) (s : ℝ) :
    Dense {v : Hd P | ∃ (u : Idx P.d → ℝ → ℝ) (hu : SmoothPer P u),
      (∀ k, ∫ θ in (0 : ℝ)..(2 * π), u k θ = 0) ∧ funH P s u hu = v} := by
  let S : Submodule ℝ (Hd P) := {
    carrier := {v | ∃ (u : Idx P.d → ℝ → ℝ) (hu : SmoothPer P u),
      (∀ k, ∫ θ in (0 : ℝ)..(2 * π), u k θ = 0) ∧ funH P s u hu = v}
    zero_mem' := ⟨_, fun _ => SPer.zero, by simp, funH_zero s _⟩
    add_mem' := by
      rintro _ _ ⟨u, hu, hmu, rfl⟩ ⟨v, hv, hmv, rfl⟩
      refine ⟨_, fun k => (hu k).add (hv k), ?_, funH_add hu hv s⟩
      intro k
      rw [intervalIntegral.integral_add ((hu k).cont.intervalIntegrable _ _)
        ((hv k).cont.intervalIntegrable _ _), hmu, hmv, add_zero]
    smul_mem' := by
      rintro c _ ⟨u, hu, hm, rfl⟩
      refine ⟨_, fun k => (hu k).const_mul c, ?_, ?_⟩
      · intro k
        rw [intervalIntegral.integral_const_mul, hm, mul_zero]
      · exact (funH_smul hu c s).trans (Complex.coe_smul c (funH P s u hu)) }
  change Dense (S : Set (Hd P))
  apply (T1.dense_funH_gBas (P := P) s).mono
  apply Submodule.span_le.mpr
  rintro _ ⟨p, rfl⟩
  exact ⟨_, smoothPer_gBas p, T1.gBas_mean p, rfl⟩

/-- The level-one Dirichlet form is nonnegative on the synchronized branch. -/
theorem Dh_nonneg_stBranch (P : Params) (hK : 1 < P.K) (v : Hd P) :
    0 ≤ Dh P (stBranch P hK).r₀ v := by
  obtain ⟨hδ, _, _, h0, hsc, _⟩ := stBranch_spec P hK
  have hs := hsc 0 ⟨by linarith, hδ⟩
  rw [h0] at hs
  apply (dense_funH_mean_zero P 1).induction (P := fun w => 0 ≤ Dh P (stBranch P hK).r₀ w)
    _ (isClosed_le continuous_const (continuous_Dh P _)) v
  rintro _ ⟨u, hu, hm, rfl⟩
  rw [Dh_funH hs.momC_qvec hu hm]
  exact Dfun_nonneg_stBranch P hK hu hm

/-- The BGP energy decreases for every initial datum in level minus one. -/
theorem formBGP_Tq_antitone_stBranch (P : Params) (hK : 1 < P.K) (w : Hd P) :
    let r := (stBranch P hK).r₀
    AntitoneOn (fun t => formBGP P.K r (T1.Tq 0 r 0 (-1) t w) (T1.Tq 0 r 0 (-1) t w))
      (Set.Ici 0) := by
  let r := (stBranch P hK).r₀
  let E (t : ℝ) (x : Hd P) := formBGP P.K r (T1.Tq 0 r 0 (-1) t x) (T1.Tq 0 r 0 (-1) t x)
  have hc (t : ℝ) : Continuous (E t) :=
    (formBGPCLM P.K r).continuous₂.comp
      ((T1.Tq 0 r 0 (-1) t).continuous.prodMk (T1.Tq 0 r 0 (-1) t).continuous)
  change AntitoneOn (fun t => E t w) (Set.Ici 0)
  intro a ha b _ hab
  apply (dense_funH_mean_zero P (-1)).induction (P := fun x => E b x ≤ E a x)
    _ (isClosed_le (hc b) (hc a)) w
  rintro _ ⟨u, hu, _, rfl⟩
  let v := funH P 1 u hu
  have he (t : ℝ) : inclH P 1 (-1) (by norm_num) (T1.Tq 0 r 0 1 t v) =
      T1.Tq 0 r 0 (-1) t (funH P (-1) u hu) := by
    have h := DFunLike.congr_fun (T1.Tq_incl (P := P) 0 r 0 (s := 1) (t := -1) (by norm_num) t) v
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars', v,
      funH_incl] using h
  have h := formBGP_Tq_sub_eq_integral_Dh r v ha hab
  dsimp only at h
  rw [he b, he a] at h
  have hnon := intervalIntegral.integral_nonneg_of_forall (μ := volume) hab
    (fun t => Dh_nonneg_stBranch P hK (T1.Tq 0 r 0 1 t v))
  exact sub_nonpos.mp (h.trans_le (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (inv_nonneg.mpr Real.pi_pos.le)) hnon))

end Kuramoto.SpecEnergy
