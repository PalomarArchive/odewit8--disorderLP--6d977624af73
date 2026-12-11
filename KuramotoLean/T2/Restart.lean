module

public import KuramotoLean.T2.AdaptedPhi
public import KuramotoLean.BlockNoise

/-!
# The restarted particle system (packet T2-5)

For `a ≥ 0` and an `ℱ_a`-measurable phase `ψ`, `restart S a ψ` is the particle system with
Brownian motions `B_j(a + t) - B_j(a)` (weak Markov property) and angles `xsh S a (ψ ω) ω t`
(shifted and rotated; the drift depends only on angle differences). All fields of
`ParticleSystem` are proved, and the shifted filtration `t ↦ ℱ_{a+t}` satisfies the three filtration
fields of `ItoInterface` for it.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Kuramoto
namespace Ito
namespace Aug

variable {P : Params} {δ : ℝ} {w : ℕ → Idx P.d} {N : ℕ} {Ω : Type*} [m : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

/-! ### Splitting independent `σ`-algebras -/

/-- If `G` is independent and `A i, B i ≤ G i` are independent, all the `A i, B i` are mutually
independent. -/
lemma iIndep_sum_elim {ι : Type*} [Fintype ι] {G A B : ι → MeasurableSpace Ω}
    (hG : iIndep G μ) (hA : ∀ i, A i ≤ G i) (hB : ∀ i, B i ≤ G i)
    (hAB : ∀ i, Indep (A i) (B i) μ) : iIndep (Sum.elim A B) μ := by
  classical
  rw [iIndep_iff]
  intro s f hf
  set a : ι → Set Ω := fun i => if Sum.inl i ∈ s then f (Sum.inl i) else univ with ha
  set b : ι → Set Ω := fun i => if Sum.inr i ∈ s then f (Sum.inr i) else univ with hb
  have ha_m : ∀ i, MeasurableSet[A i] (a i) := by
    intro i
    simp only [ha]
    split_ifs with h
    · exact hf _ h
    · exact @MeasurableSet.univ Ω (A i)
  have hb_m : ∀ i, MeasurableSet[B i] (b i) := by
    intro i
    simp only [hb]
    split_ifs with h
    · exact hf _ h
    · exact @MeasurableSet.univ Ω (B i)
  have hset : ⋂ x ∈ s, f x = ⋂ i, (a i ∩ b i) := by
    ext ω
    simp only [mem_iInter, mem_inter_iff, ha, hb]
    constructor
    · intro h i
      constructor
      · split_ifs with hi
        · exact h _ hi
        · trivial
      · split_ifs with hi
        · exact h _ hi
        · trivial
    · rintro h (i | i) hi
      · have := (h i).1
        simpa [hi] using this
      · have := (h i).2
        simpa [hi] using this
  have hmeas : ∀ i, MeasurableSet[G i] (a i ∩ b i) := fun i =>
    @MeasurableSet.inter Ω (G i) _ _ (hA i _ (ha_m i)) (hB i _ (hb_m i))
  have hμa : ∀ i, μ (a i) = if Sum.inl i ∈ s then μ (f (Sum.inl i)) else 1 := by
    intro i; simp only [ha]; split_ifs <;> simp
  have hμb : ∀ i, μ (b i) = if Sum.inr i ∈ s then μ (f (Sum.inr i)) else 1 := by
    intro i; simp only [hb]; split_ifs <;> simp
  have hprod : ∏ x ∈ s, μ (f x) =
      (∏ i, μ (a i)) * ∏ i, μ (b i) := by
    have h1 : ∏ x ∈ s, μ (f x) = ∏ x : ι ⊕ ι, if x ∈ s then μ (f x) else 1 := by
      rw [Finset.prod_ite_mem, Finset.univ_inter]
    rw [h1, Fintype.prod_sum_type]
    simp only [hμa, hμb]
  rw [hset, hG.meas_iInter hmeas, hprod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  exact (Indep_iff _ _ _).1 (hAB i) _ _ (ha_m i) (hb_m i)

/-! ### Independence of the shifted noise from `ℱ_a` -/

variable (S : ParticleSystem P δ w N μ)

/-- The shifted path `u ↦ B_j(a + u) - B_j(a)`. -/
def shiftPath (a : ℝ≥0) (j : Fin N) (ω : Ω) : ℝ≥0 → ℝ := fun u => S.B j (a + u) ω - S.B j a ω

lemma measurable_shiftPath (a : ℝ≥0) (j : Fin N) : Measurable (shiftPath S a j) :=
  measurable_pi_iff.2 fun u => (S.measurable_B j _).sub (S.measurable_B j a)

/-- The shifted Brownian paths of all rotators, jointly, are independent of `ℱ_a`. -/
theorem indep_shift_filtration (a : ℝ≥0) :
    Indep (⨆ j : Fin N, MeasurableSpace.comap (shiftPath S a j) inferInstance)
      ((filtration S) a) μ := by
  classical
  let Y : Fin N → Ω → Set.Iic a → ℝ := fun j ω u => S.B j u ω
  have hYm : ∀ j, Measurable (Y j) := fun j => measurable_pi_iff.2 fun u => S.measurable_B j _
  let A : Option (Fin N) → MeasurableSpace Ω
    | none => MeasurableSpace.comap (S.φ 0) inferInstance
    | some j => MeasurableSpace.comap (Y j) inferInstance
  let B : Option (Fin N) → MeasurableSpace Ω
    | none => ⊥
    | some j => MeasurableSpace.comap (shiftPath S a j) inferInstance
  have hA : ∀ i, A i ≤ fam S i := by
    intro i
    cases i with
    | none => exact le_rfl
    | some j =>
      show MeasurableSpace.comap (Y j) inferInstance ≤
        MeasurableSpace.comap (fun ω (t : ℝ≥0) => S.B j t ω) inferInstance
      exact comap_comp_le (g := fun (x : ℝ≥0 → ℝ) (u : Set.Iic a) => x u)
        (fun ω (t : ℝ≥0) => S.B j t ω) (measurable_pi_iff.2 fun u => measurable_pi_apply _)
  have hB : ∀ i, B i ≤ fam S i := by
    intro i
    cases i with
    | none => exact bot_le
    | some j =>
      show MeasurableSpace.comap (shiftPath S a j) inferInstance ≤
        MeasurableSpace.comap (fun ω (t : ℝ≥0) => S.B j t ω) inferInstance
      exact comap_comp_le (g := fun (x : ℝ≥0 → ℝ) (u : ℝ≥0) => x (a + u) - x a)
        (fun ω (t : ℝ≥0) => S.B j t ω)
        (measurable_pi_iff.2 fun u => (measurable_pi_apply _).sub (measurable_pi_apply _))
  have hAB : ∀ i, Indep (A i) (B i) μ := by
    intro i
    cases i with
    | none => exact indep_bot_right _
    | some j =>
      exact ((IndepFun_iff_Indep _ _ _).1
        ((S.brownian j).toIsPreBrownianReal.indepFun_shift a)).symm
  have hI := iIndep_sum_elim (iIndep_fam S) hA hB hAB
  have hle : ∀ i, Sum.elim A B i ≤ m := by
    rintro (i | i)
    · exact (hA i).trans (fam_le S i)
    · exact (hB i).trans (fam_le S i)
  have hdisj : Disjoint (Set.range (Sum.inr : Option (Fin N) → Option (Fin N) ⊕ Option (Fin N)))
      (Set.range (Sum.inl : Option (Fin N) → Option (Fin N) ⊕ Option (Fin N))) := by
    rw [Set.disjoint_left]
    rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
    exact Sum.inl_ne_inr hj
  have h1 := indep_iSup_of_disjoint hle hI hdisj
  have hX : (⨆ j : Fin N, MeasurableSpace.comap (shiftPath S a j) inferInstance) ≤
      ⨆ i ∈ Set.range (Sum.inr : Option (Fin N) → Option (Fin N) ⊕ Option (Fin N)),
        Sum.elim A B i :=
    iSup_le fun j => le_iSup₂_of_le (Sum.inr (some j)) ⟨_, rfl⟩ le_rfl
  have hR : rawσ S a ≤ ⨆ i ∈ Set.range (Sum.inl : Option (Fin N) → Option (Fin N) ⊕ Option (Fin N)),
        Sum.elim A B i := by
    refine sup_le (le_iSup₂_of_le (Sum.inl none) ⟨_, rfl⟩ le_rfl) ?_
    refine iSup_le fun j => iSup_le fun u => iSup_le fun hu => ?_
    refine le_trans ?_ (le_iSup₂_of_le (Sum.inl (some j)) ⟨_, rfl⟩ le_rfl)
    have : S.B j u = (fun (x : Set.Iic a → ℝ) => x ⟨u, hu⟩) ∘ Y j := rfl
    show MeasurableSpace.comap (S.B j u) inferInstance ≤ MeasurableSpace.comap (Y j) inferInstance
    rw [this]
    exact comap_comp_le _ (measurable_pi_apply _)
  have h2 := indep_of_indep_of_le_right (indep_of_indep_of_le_left h1 hX) hR
  have hXm : (⨆ j : Fin N, MeasurableSpace.comap (shiftPath S a j) inferInstance) ≤ m :=
    iSup_le fun j => (measurable_shiftPath S a j).comap_le
  exact indep_sup_of_indep_of_indep_sup hXm (rawσ_le S a) (nullSigma_le μ) h2
    (indep_nullSigma (sup_le hXm (rawσ_le S a)))

end Aug
end Ito

/-! ### The restarted system -/

section restart

variable {P : Params} {δ : ℝ} {w : ℕ → Idx P.d} {N : ℕ} {Ω : Type*} [m : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] (S : ParticleSystem P δ w N μ)

lemma drift_sub_const (x : Fin N → ℝ) (c : ℝ) (j : Fin N) :
    drift P δ w N (x - fun _ => c) j = drift P δ w N x j := by
  simp [drift]

lemma toNNReal_add_coe' {a : ℝ} (ha : 0 ≤ a) (t : ℝ≥0) :
    (a + (t : ℝ)).toNNReal = a.toNNReal + t := by
  rw [Real.toNNReal_add ha (NNReal.coe_nonneg t), Real.toNNReal_coe]

/-- The path equation for the restarted system. -/
lemma restart_isPathSolution {a : ℝ} (ha : 0 ≤ a) (c : ℝ) (ω : Ω)
    (hω : IsPathSolution P δ w N (fun j t => S.B j t ω) (S.φ 0 ω) (fun t => S.φ t ω)) :
    IsPathSolution P δ w N (fun j t => S.B j (a.toNNReal + t) ω - S.B j a.toNNReal ω)
      (xsh S a c ω 0) (fun t => xsh S a c ω t) := by
  have hcont : Continuous fun t : ℝ≥0 => S.φ t ω := hω.1
  refine ⟨?_, fun t j => ?_⟩
  · unfold xsh
    exact (hcont.comp (continuous_real_toNNReal.comp
      (continuous_const.add NNReal.continuous_coe))).sub continuous_const
  · set f : ℝ → ℝ := fun u => drift P δ w N (S.φ u.toNNReal ω) j with hf
    have hfc : Continuous f :=
      (continuous_apply j).comp ((drift_lipschitz P δ w N).continuous.comp
        (hcont.comp continuous_real_toNNReal))
    have ea : ((a.toNNReal : ℝ≥0) : ℝ) = a := Real.coe_toNNReal a ha
    have h1 : S.φ (a.toNNReal + t) ω j = S.φ 0 ω j + (∫ s in (0 : ℝ)..(a + t), f s) +
        S.B j (a.toNNReal + t) ω := by
      have := hω.2 (a.toNNReal + t) j
      simpa [hf, ea] using this
    have h2 : S.φ a.toNNReal ω j = S.φ 0 ω j + (∫ s in (0 : ℝ)..a, f s) + S.B j a.toNNReal ω := by
      have := hω.2 a.toNNReal j
      simpa [hf, ea] using this
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hfc.intervalIntegrable (μ := volume) 0 a) (hfc.intervalIntegrable (μ := volume) a (a + t))
    have hshift : ∫ s in (0 : ℝ)..t, f (a + s) = ∫ s in a..(a + t), f s := by
      simpa using intervalIntegral.integral_comp_add_left (f := f) (a := 0) (b := (t : ℝ)) a
    have hint : ∫ s in (0 : ℝ)..(t : ℝ),
        drift P δ w N (xsh S a c ω s.toNNReal) j = ∫ s in (0 : ℝ)..t, f (a + s) := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      have hs0 : 0 ≤ s := by
        rw [uIcc_of_le (NNReal.coe_nonneg t)] at hs; exact hs.1
      simp only [xsh, hf]
      rw [drift_sub_const, Real.coe_toNNReal s hs0]
    have et : xsh S a c ω t j = S.φ (a.toNNReal + t) ω j - c := by
      simp [xsh, toNNReal_add_coe' ha]
    have e0 : xsh S a c ω 0 j = S.φ a.toNNReal ω j - c := by simp [xsh]
    show xsh S a c ω t j = xsh S a c ω 0 j +
      (∫ s in (0 : ℝ)..(t : ℝ), drift P δ w N (xsh S a c ω s.toNNReal) j) +
        (S.B j (a.toNNReal + t) ω - S.B j a.toNNReal ω)
    rw [hint, hshift, et, e0]
    linarith

/-- **The restarted particle system.** For `a ≥ 0` and an `ℱ_a`-measurable phase `ψ`: Brownian
motions `B_j(a + t) - B_j(a)` and angles the shifted rotated ones `xsh S a ψ`. -/
def restart (a : ℝ) (ψ : Ω → ℝ) (ha : 0 ≤ a)
    (hψ : Measurable[Ito.Aug.filtration S a.toNNReal] ψ) : ParticleSystem P δ w N μ where
  B j t ω := S.B j (a.toNNReal + t) ω - S.B j a.toNNReal ω
  φ s ω := xsh S a (ψ ω) ω s
  brownian j := (S.brownian j).shift a.toNNReal
  iIndep_B := by
    have := S.iIndep_B.comp
      (fun _ => fun (x : ℝ≥0 → ℝ) (u : ℝ≥0) => x (a.toNNReal + u) - x a.toNNReal)
      (fun _ => measurable_pi_iff.2 fun u =>
        (measurable_pi_apply _).sub (measurable_pi_apply _))
    exact this
  measurable_B j t := (S.measurable_B j _).sub (S.measurable_B j _)
  measurable_φ t := by
    have hψm : Measurable ψ := hψ.mono ((Ito.Aug.filtration S).le _) le_rfl
    unfold xsh
    exact (S.measurable_φ _).sub (measurable_pi_iff.2 fun _ => hψm)
  continuous_φ ω := by
    unfold xsh
    exact ((S.continuous_φ ω).comp (continuous_real_toNNReal.comp
      (continuous_const.add NNReal.continuous_coe))).sub continuous_const
  indep_init := by
    have hψm : Measurable ψ := hψ.mono ((Ito.Aug.filtration S).le _) le_rfl
    have hφ0 : Measurable[Ito.Aug.filtration S a.toNNReal] (fun ω => xsh S a (ψ ω) ω 0) := by
      refine (@measurable_pi_iff Ω (Fin N) (fun _ => ℝ)
        (Ito.Aug.filtration S a.toNNReal : MeasurableSpace Ω) _ _).2 fun j => ?_
      have : ∀ ω, xsh S a (ψ ω) ω 0 j = S.φ a.toNNReal ω j - ψ ω := fun ω => by
        simp [xsh]
      simp only [this]
      exact (Ito.Aug.adapted_φ S j a.toNNReal).measurable.sub hψ
    have hind := Ito.Aug.indep_shift_filtration S a.toNNReal
    rw [IndepFun_iff_Indep]
    refine indep_of_indep_of_le_left (indep_of_indep_of_le_right hind.symm ?_) (measurable_iff_comap_le.1 hφ0)
    have hmeas : Measurable[⨆ j : Fin N, MeasurableSpace.comap
        (Ito.Aug.shiftPath S a.toNNReal j) inferInstance]
        (fun ω (j : Fin N) (t : ℝ≥0) => S.B j (a.toNNReal + t) ω - S.B j a.toNNReal ω) := by
      refine (@measurable_pi_iff Ω (Fin N) (fun _ => ℝ≥0 → ℝ)
        (⨆ j : Fin N, MeasurableSpace.comap
        (Ito.Aug.shiftPath S a.toNNReal j) inferInstance : MeasurableSpace Ω) _ _).2 fun j => ?_
      exact (comap_measurable (Ito.Aug.shiftPath S a.toNNReal j)).mono
        (le_iSup (fun j : Fin N => MeasurableSpace.comap (Ito.Aug.shiftPath S a.toNNReal j)
          inferInstance) j) le_rfl
    exact measurable_iff_comap_le.1 hmeas
  solves := by
    filter_upwards [S.solves] with ω hω
    exact restart_isPathSolution S ha (ψ ω) ω hω

variable {a : ℝ} {ψ : Ω → ℝ} {ha : 0 ≤ a} {hψ : Measurable[Ito.Aug.filtration S a.toNNReal] ψ}

/-- Matches `StochasticInputs.sysR_B`. -/
theorem restart_B (j : Fin N) (t : ℝ≥0) (ω : Ω) :
    (restart S a ψ ha hψ).B j t ω = S.B j ((a + (t : ℝ)).toNNReal) ω - S.B j a.toNNReal ω := by
  show S.B j (a.toNNReal + t) ω - S.B j a.toNNReal ω = _
  rw [toNNReal_add_coe' ha]

/-- Matches `StochasticInputs.sysR_φ`. -/
theorem restart_φ (s : ℝ≥0) (ω : Ω) :
    (restart S a ψ ha hψ).φ s ω = xsh S a (ψ ω) ω s := rfl

end restart

/-! ### The shifted filtration -/

namespace Ito
namespace Aug

variable {P : Params} {δ : ℝ} {w : ℕ → Idx P.d} {N : ℕ} {Ω : Type*} [m : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] (S : ParticleSystem P δ w N μ)

/-- The shifted filtration `ℱ^{(a)}_t = ℱ_{a+t}`. -/
def restartFiltration (a : ℝ) : Filtration ℝ≥0 m where
  seq t := filtration S ((a + (t : ℝ)).toNNReal)
  mono' s t hst := (filtration S).mono (Real.toNNReal_le_toNNReal (by
    have : (s : ℝ) ≤ t := hst
    linarith))
  le' t := (filtration S).le _

/-- The link `ℱ^{(a)}_t = ℱ_{a+t}` (cf. `StochasticInputs.itoR_ℱ`). -/
theorem restartFiltration_apply (a : ℝ) (t : ℝ≥0) :
    restartFiltration S a t = filtration S ((a + (t : ℝ)).toNNReal) := rfl

variable {a : ℝ} {ψ : Ω → ℝ} {ha : 0 ≤ a} {hψ : Measurable[filtration S a.toNNReal] ψ}

/-- `adapted_B` for the restarted system and the shifted filtration. -/
theorem restart_adapted_B (j : Fin N) (t : ℝ≥0) :
    StronglyMeasurable[restartFiltration S a t] ((restart S a ψ ha hψ).B j t) := by
  have hfun : (restart S a ψ ha hψ).B j t =
      fun ω => S.B j ((a + (t : ℝ)).toNNReal) ω - S.B j a.toNNReal ω :=
    funext fun ω => restart_B S j t ω
  rw [hfun]
  have hle : filtration S a.toNNReal ≤ restartFiltration S a t :=
    (filtration S).mono (Real.toNNReal_le_toNNReal (by
      have : (0 : ℝ) ≤ t := t.2
      linarith))
  exact (adapted_B S j _).sub ((adapted_B S j a.toNNReal).mono hle)

/-- `adapted_φ` for the restarted system and the shifted filtration. -/
theorem restart_adapted_φ (j : Fin N) (t : ℝ≥0) :
    StronglyMeasurable[restartFiltration S a t] (fun ω => (restart S a ψ ha hψ).φ t ω j) := by
  have hle : filtration S a.toNNReal ≤ restartFiltration S a t :=
    (filtration S).mono (Real.toNNReal_le_toNNReal (by
      have : (0 : ℝ) ≤ t := t.2
      linarith))
  have h1 : StronglyMeasurable[restartFiltration S a t] (fun ω => S.φ ((a + (t : ℝ)).toNNReal) ω j) :=
    adapted_φ S j _
  have h2 : StronglyMeasurable[restartFiltration S a t] ψ :=
    (hψ.mono hle le_rfl).stronglyMeasurable
  exact h1.sub h2

/-- `indep_incr` for the restarted system and the shifted filtration. -/
theorem restart_indep_incr (j : Fin N) (s t : ℝ≥0) (hst : s ≤ t) :
    Indep (MeasurableSpace.comap
      (fun ω => (restart S a ψ ha hψ).B j t ω - (restart S a ψ ha hψ).B j s ω) inferInstance)
      (restartFiltration S a s) μ := by
  have h := indep_incr S j (a.toNNReal + s) (a.toNNReal + t) (add_le_add_right hst _)
  have e : (fun ω => (restart S a ψ ha hψ).B j t ω - (restart S a ψ ha hψ).B j s ω) =
      fun ω => S.B j (a.toNNReal + t) ω - S.B j (a.toNNReal + s) ω := by
    funext ω
    show S.B j (a.toNNReal + t) ω - S.B j a.toNNReal ω -
      (S.B j (a.toNNReal + s) ω - S.B j a.toNNReal ω) = _
    exact by ring
  rw [e]
  have hs : restartFiltration S a s = filtration S (a.toNNReal + s) := by
    rw [restartFiltration_apply, toNNReal_add_coe' ha]
  rw [hs]
  exact h

end Aug
end Ito
end Kuramoto
