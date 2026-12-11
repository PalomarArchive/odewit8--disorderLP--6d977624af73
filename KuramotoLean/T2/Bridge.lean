module

public import KuramotoLean.ItoInterface
public import KuramotoLean.T2.Restart
public import KuramotoLean.T2.GMT
public import KuramotoLean.T2.Periodic

/-!
# T2-3, step 1: the bridge from a `ParticleSystem` with a filtration to `DriftBM` data
-/

@[expose] public section

noncomputable section

namespace Kuramoto.T2

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

section Filt

variable {P : Params} {δ : ℝ} {w : ℕ → Idx P.d} {N : ℕ} {Ω : Type*} [m : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- A filtration for a particle system: the three filtration fields of `ItoInterface`, with the
independence of increments in its joint (vector) form. -/
structure FiltData (S : ParticleSystem P δ w N μ) where
  ℱ : Filtration ℝ≥0 m
  adapted_B : ∀ (j : Fin N) (t : ℝ≥0), StronglyMeasurable[ℱ t] (S.B j t)
  adapted_φ : ∀ (j : Fin N) (t : ℝ≥0), StronglyMeasurable[ℱ t] (fun ω => S.φ t ω j)
  indep_vec : ∀ s t : ℝ≥0, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω (j : Fin N) => S.B j t ω - S.B j s ω) MeasurableSpace.pi)
      (ℱ s) μ

variable {S : ParticleSystem P δ w N μ}

/-- The Brownian filtration of a filtered particle system. -/
def FiltData.toBF (FD : FiltData S) : BrownianFiltration μ N where
  ℱ := FD.ℱ
  B := S.B
  isBM := S.brownian
  adapted := FD.adapted_B
  indep_vec := FD.indep_vec
  iIndep_inc := fun s t _ =>
    S.iIndep_B.comp (fun _ => fun (x : ℝ≥0 → ℝ) => x t - x s)
      (fun _ => (measurable_pi_apply t).sub (measurable_pi_apply s))

/-- The augmented natural filtration is a `FiltData`. -/
def FiltData.aug (S : ParticleSystem P δ w N μ) : FiltData S where
  ℱ := Ito.Aug.filtration S
  adapted_B := Ito.Aug.adapted_B S
  adapted_φ := Ito.Aug.adapted_φ S
  indep_vec s t hst := by
    have h := Ito.Aug.indep_shift_filtration S s
    refine indep_of_indep_of_le_left h ?_
    refine measurable_iff_comap_le.1 ?_
    refine (@measurable_pi_iff Ω (Fin N) (fun _ => ℝ)
      (⨆ j : Fin N, MeasurableSpace.comap (Ito.Aug.shiftPath S s j) inferInstance :
        MeasurableSpace Ω) _ _).2 fun j => ?_
    have e : (fun ω => S.B j t ω - S.B j s ω) = fun ω => Ito.Aug.shiftPath S s j ω (t - s) := by
      funext ω
      simp [Ito.Aug.shiftPath, add_tsub_cancel_of_le hst]
    rw [e]
    exact (measurable_pi_apply (t - s)).comp
      ((comap_measurable (Ito.Aug.shiftPath S s j)).mono
        (le_iSup (fun j : Fin N => MeasurableSpace.comap (Ito.Aug.shiftPath S s j)
          inferInstance) j) le_rfl)

end Filt

section PathInt

variable {Ω : Type*} {m : MeasurableSpace Ω} {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E]

/-- Riemann sums of `r ↦ f r (z r)` along the partitions `pt`. -/
lemma pathInt_tendsto (f : ℝ → E → ℝ) (hf : Continuous (Function.uncurry f)) (z : ℝ≥0 → E)
    (hz : Continuous z) {u v : ℝ≥0} (huv : u ≤ v) :
    Tendsto (fun m : ℕ => ∑ i ∈ Finset.range m,
      (((pt u v m (i + 1) : ℝ≥0) : ℝ) - (pt u v m i : ℝ≥0)) * f (pt u v m i : ℝ≥0)
        (z (pt u v m i))) atTop (𝓝 (∫ r in (u : ℝ)..v, f r (z r.toNNReal))) := by
  have hpath : Continuous fun x : ℝ => z x.toNNReal := hz.comp continuous_real_toNNReal
  set g : ℝ → ℝ → ℝ := fun x _ => f x (z x.toNNReal) with hg
  have hcont : Continuous (Function.uncurry g) :=
    hf.comp (continuous_fst.prodMk (hpath.comp continuous_fst))
  have := riemann2 hcont (a := (u : ℝ)) (b := v) (by exact_mod_cast huv)
  have e : (fun m : ℕ => ∑ i ∈ Finset.range m,
      (((pt u v m (i + 1) : ℝ≥0) : ℝ) - (pt u v m i : ℝ≥0)) * f (pt u v m i : ℝ≥0)
        (z (pt u v m i)))
      = fun m : ℕ => ∑ i ∈ Finset.range m,
        ∫ r in ((u : ℝ) + i * (((v : ℝ) - u) / m))..((u : ℝ) + (i + 1) * (((v : ℝ) - u) / m)),
          g ((u : ℝ) + i * (((v : ℝ) - u) / m)) r := by
    ext m
    refine Finset.sum_congr rfl fun i _ => ?_
    have ha0 : (u : ℝ) + i * (((v : ℝ) - u) / m) = (pt u v m i : ℝ) := (coe_pt huv m i).symm
    have ha1 : (u : ℝ) + (i + 1) * (((v : ℝ) - u) / m) = (pt u v m (i + 1) : ℝ) := by
      rw [coe_pt huv]; push_cast; ring
    rw [ha0, ha1]
    simp only [hg, Real.toNNReal_coe, intervalIntegral.integral_const, smul_eq_mul]
  rw [e]
  exact this

/-- The time integral of a continuous functional of an adapted continuous-path process is
adapted. -/
lemma sm_pathInt (ℱ : Filtration ℝ≥0 m) (Z : ℝ≥0 → Ω → E)
    (hZ : ∀ s, StronglyMeasurable[ℱ s] (Z s)) (hZc : ∀ ω, Continuous fun s => Z s ω)
    (f : ℝ → E → ℝ) (hf : Continuous (Function.uncurry f)) (u v : ℝ≥0) (huv : u ≤ v) :
    StronglyMeasurable[ℱ v] (fun ω => ∫ r in (u : ℝ)..v, f r (Z r.toNNReal ω)) := by
  refine stronglyMeasurable_of_tendsto (m := ℱ v) (atTop : Filter ℕ)
    (f := fun (m : ℕ) (ω : Ω) => ∑ i ∈ Finset.range m,
      (((pt u v m (i + 1) : ℝ≥0) : ℝ) - (pt u v m i : ℝ≥0)) * f (pt u v m i : ℝ≥0)
        (Z (pt u v m i) ω)) (fun m => ?_) ?_
  · refine Finset.stronglyMeasurable_fun_sum _ fun i hi => ?_
    have hi' : i < m := Finset.mem_range.1 hi
    have hle : pt u v m i ≤ v := pt_le huv (by omega) hi'.le
    have h1 : StronglyMeasurable[ℱ v] (Z (pt u v m i)) := (hZ _).mono (ℱ.mono hle)
    exact ((hf.comp (Continuous.prodMk_right (pt u v m i : ℝ))).comp_stronglyMeasurable h1).const_mul _
  · exact tendsto_pi_nhds.2 fun ω => pathInt_tendsto f hf (fun s => Z s ω) (hZc ω) huv

end PathInt

section State

variable {P : Params} {δ : ℝ} {w : ℕ → Idx P.d} {N : ℕ} {Ω : Type*} [m : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {k : ℕ}

/-- Time clamp to `[0,T]`. -/
def clampT (T : ℝ≥0) (r : ℝ) : ℝ := max 0 (min r T)

lemma continuous_clampT (T : ℝ≥0) : Continuous (clampT T) :=
  continuous_const.max (continuous_id.min continuous_const)

lemma clampT_mem (T : ℝ≥0) (r : ℝ) : clampT T r ∈ Icc (0 : ℝ) T :=
  ⟨le_max_left _ _, max_le T.coe_nonneg (min_le_right _ _)⟩

lemma clampT_of_mem {T : ℝ≥0} {r : ℝ} (hr : r ∈ Icc (0 : ℝ) T) : clampT T r = r := by
  unfold clampT; rw [min_eq_left hr.2, max_eq_right hr.1]

/-- The augmented state space `ℝᴺ × ℝᵏ`. -/
abbrev Est (N k : ℕ) := (Fin N → ℝ) × (Fin k → ℝ)

/-- The drift of the augmented state: the particle drift and the (time-clamped) integrands `h`. -/
def betaT (P : Params) (δ : ℝ) (w : ℕ → Idx P.d) (N : ℕ) (h : ℝ → (Fin N → ℝ) → Fin k → ℝ)
    (T : ℝ≥0) (r : ℝ) (y : Est N k) : Est N k :=
  (drift P δ w N y.1, h (clampT T r) y.1)

/-- The integral components `U_i(t) = c_i(φ 0) + ∫₀ᵗ h_i(clamp r, φ_r) dr`. -/
def Ust (S : ParticleSystem P δ w N μ) (c : (Fin N → ℝ) → Fin k → ℝ)
    (h : ℝ → (Fin N → ℝ) → Fin k → ℝ) (T : ℝ≥0) (t : ℝ≥0) (ω : Ω) : Fin k → ℝ :=
  fun i => c (S.φ 0 ω) i + ∫ r in (0 : ℝ)..t, h (clampT T r) (S.φ r.toNNReal ω) i

/-- The augmented state `(φ, U)`. -/
def Yst (S : ParticleSystem P δ w N μ) (c : (Fin N → ℝ) → Fin k → ℝ)
    (h : ℝ → (Fin N → ℝ) → Fin k → ℝ) (T : ℝ≥0) (t : ℝ≥0) (ω : Ω) : Est N k :=
  (S.φ t ω, Ust S c h T t ω)

variable {S : ParticleSystem P δ w N μ} (FD : FiltData S)
  {c : (Fin N → ℝ) → Fin k → ℝ} {h : ℝ → (Fin N → ℝ) → Fin k → ℝ}

lemma FiltData.sm_φ (t : ℝ≥0) : StronglyMeasurable[FD.ℱ t] (S.φ t) := by
  refine Measurable.stronglyMeasurable (mα := FD.ℱ t) ?_
  exact (@measurable_pi_iff Ω (Fin N) (fun _ => ℝ) (FD.ℱ t) _ _).2
    fun j => (FD.adapted_φ j t).measurable

lemma intervalIntegrable_h (hh : Continuous fun p : ℝ × (Fin N → ℝ) => h p.1 p.2) (T : ℝ≥0)
    (ω : Ω) (i : Fin k) (a b : ℝ) :
    IntervalIntegrable (fun r : ℝ => h (clampT T r) (S.φ r.toNNReal ω) i) volume a b := by
  have : Continuous fun r : ℝ => h (clampT T r) (S.φ r.toNNReal ω) i :=
    (continuous_apply i).comp (hh.comp ((continuous_clampT T).prodMk
      ((S.continuous_φ ω).comp continuous_real_toNNReal)))
  exact this.intervalIntegrable a b

lemma FiltData.adapted_Y (hc : Continuous c) (hh : Continuous fun p : ℝ × (Fin N → ℝ) => h p.1 p.2)
    (T t : ℝ≥0) : StronglyMeasurable[FD.ℱ t] (Yst S c h T t) := by
  refine (FD.sm_φ t).prodMk ?_
  refine Measurable.stronglyMeasurable (mα := FD.ℱ t) ?_
  refine (@measurable_pi_iff Ω (Fin k) (fun _ => ℝ) (FD.ℱ t) _ _).2 fun i => ?_
  have h0 : StronglyMeasurable[FD.ℱ t] (fun ω => c (S.φ 0 ω) i) :=
    ((continuous_apply i).comp hc).comp_stronglyMeasurable ((FD.sm_φ 0).mono (FD.ℱ.mono zero_le))
  have h1 := sm_pathInt FD.ℱ (fun s ω => S.φ s ω) FD.sm_φ S.continuous_φ
    (fun r x => h (clampT T r) x i)
    ((continuous_apply i).comp (hh.comp ((continuous_clampT T |>.comp continuous_fst).prodMk
      continuous_snd))) 0 t zero_le
  exact (h0.add h1).measurable

lemma Yst_cont (hh : Continuous fun p : ℝ × (Fin N → ℝ) => h p.1 p.2)
    (T : ℝ≥0) (ω : Ω) : Continuous fun t : ℝ≥0 => Yst S c h T t ω := by
  refine (S.continuous_φ ω).prodMk (continuous_pi fun i => ?_)
  refine continuous_const.add ?_
  have := intervalIntegral.continuous_primitive (a := (0 : ℝ)) (μ := volume)
    (fun a b => intervalIntegrable_h (S := S) hh T ω i a b)
  exact this.comp NNReal.continuous_coe

lemma continuous_beta_path (hh : Continuous fun p : ℝ × (Fin N → ℝ) => h p.1 p.2) (T : ℝ≥0)
    (ω : Ω) : Continuous fun r : ℝ => betaT P δ w N h T r (Yst S c h T r.toNNReal ω) := by
  have hφ : Continuous fun r : ℝ => S.φ r.toNNReal ω :=
    (S.continuous_φ ω).comp continuous_real_toNNReal
  exact ((drift_lipschitz P δ w N).continuous.comp hφ).prodMk
    (hh.comp ((continuous_clampT T).prodMk hφ))

theorem driftBM_Yst (hc : Continuous c) (hh : Continuous fun p : ℝ × (Fin N → ℝ) => h p.1 p.2)
    (T : ℝ≥0) (hbd : ∃ C, ∀ r ∈ Icc (0 : ℝ) T, ∀ x, ‖h r x‖ ≤ C) :
    DriftBM FD.toBF (Yst S c h T) (betaT P δ w N h T)
      (ContinuousLinearMap.inl ℝ (Fin N → ℝ) (Fin k → ℝ)) where
  adapted t := FD.adapted_Y hc hh T t
  cont ω := Yst_cont hh T ω
  eq := by
    filter_upwards [S.solves] with ω hω t
    have hB0 : ∀ j, S.B j 0 ω = 0 := fun j => by
      have := hω.2 0 j
      simp at this
      linarith
    have hcb := continuous_beta_path (S := S) (c := c) hh T ω
    have hI := hcb.intervalIntegrable (μ := volume) 0 t
    have hφd : Continuous fun r : ℝ => drift P δ w N (S.φ r.toNNReal ω) :=
      (drift_lipschitz P δ w N).continuous.comp ((S.continuous_φ ω).comp continuous_real_toNNReal)
    have hφ : Continuous fun r : ℝ => S.φ r.toNNReal ω :=
      (S.continuous_φ ω).comp continuous_real_toNNReal
    have hhv : Continuous fun r : ℝ => h (clampT T r) (S.φ r.toNNReal ω) :=
      hh.comp ((continuous_clampT T).prodMk hφ)
    have hfst : ∀ j, (∫ r in (0 : ℝ)..t, betaT P δ w N h T r (Yst S c h T r.toNNReal ω)).1 j =
        ∫ r in (0 : ℝ)..t, drift P δ w N (S.φ r.toNNReal ω) j := fun j => by
      have h1 := ContinuousLinearMap.intervalIntegral_comp_comm
        (ContinuousLinearMap.fst ℝ (Fin N → ℝ) (Fin k → ℝ)) hI
      have h2 := ContinuousLinearMap.intervalIntegral_comp_comm
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) j)
        ((hφd.intervalIntegrable (μ := volume) 0 t))
      simp only [ContinuousLinearMap.coe_fst', ContinuousLinearMap.proj_apply] at h1 h2
      rw [← h1]
      exact h2.symm
    have hsnd : ∀ i, (∫ r in (0 : ℝ)..t, betaT P δ w N h T r (Yst S c h T r.toNNReal ω)).2 i =
        ∫ r in (0 : ℝ)..t, h (clampT T r) (S.φ r.toNNReal ω) i := fun i => by
      have h1 := ContinuousLinearMap.intervalIntegral_comp_comm
        (ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin k → ℝ)) hI
      have h2 := ContinuousLinearMap.intervalIntegral_comp_comm
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) i)
        ((hhv.intervalIntegrable (μ := volume) 0 t))
      simp only [ContinuousLinearMap.coe_snd', ContinuousLinearMap.proj_apply] at h1 h2
      rw [← h1]
      exact h2.symm
    refine Prod.ext ?_ ?_
    · funext j
      simp only [Prod.fst_add, Pi.add_apply, ContinuousLinearMap.inl_apply]
      rw [hfst j]
      have := hω.2 t j
      simp only [Yst, BrownianFiltration.vec, hB0 j, FiltData.toBF]
      linarith
    · funext i
      simp only [Prod.snd_add, Pi.add_apply, ContinuousLinearMap.inl_apply]
      rw [hsnd i]
      simp [Yst, Ust]
  β_cont := by
    have : Continuous fun p : ℝ × Est N k => betaT P δ w N h T p.1 p.2 :=
      ((drift_lipschitz P δ w N).continuous.comp (continuous_fst.comp continuous_snd)).prodMk
        (hh.comp ((continuous_clampT T |>.comp continuous_fst).prodMk
          (continuous_fst.comp continuous_snd)))
    exact this
  β_bdd := by
    obtain ⟨C, hC⟩ := hbd
    refine ⟨max (|δ| * omegaMax P + |P.K|) C, fun r y => ?_⟩
    refine (max_le_iff.2 ⟨?_, ?_⟩)
    · exact le_trans (norm_drift_le P δ w N y.1) (le_max_left _ _)
    · exact le_trans (hC _ (clampT_mem T r) y.1) (le_max_right _ _)

end State

section Master

variable {P : Params} {δ : ℝ} {w : ℕ → Idx P.d} {N : ℕ} {Ω : Type*} [m : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {k : ℕ}

/-- Periodicity of `h` in `x`. -/
def PerX {G : Type*} (f : (Fin N → ℝ) → G) : Prop :=
  ∀ (x : Fin N → ℝ) (cc : Fin N → ℤ), f (x + fun i => 2 * Real.pi * (cc i)) = f x

lemma bdd_h_periodic {G : Type*} [NormedAddCommGroup G] (h : ℝ → (Fin N → ℝ) → G)
    (hc : Continuous fun p : ℝ × (Fin N → ℝ) => h p.1 p.2)
    (hper : ∀ r, PerX (h r)) (T : ℝ) : ∃ C, ∀ r ∈ Icc 0 T, ∀ x, ‖h r x‖ ≤ C := by
  obtain ⟨-, C, hC⟩ := periodic_unif (n := N) (k := 0)
    (fun p => h p.1 p.2.1) (hc.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))
    (fun p cc => by simpa [shiftX] using hper p.1 p.2.1 cc) T
    (K' := {0}) isCompact_singleton
  exact ⟨C, fun r hr x => hC (r, (x, 0)) ⟨hr, mem_univ _, rfl⟩⟩

lemma bdd_c_periodic {G : Type*} [NormedAddCommGroup G] (c : (Fin N → ℝ) → G)
    (hc : Continuous c) (hper : PerX c) : ∃ C, ∀ x, ‖c x‖ ≤ C := by
  obtain ⟨C, hC⟩ := bdd_h_periodic (fun _ x => c x) (hc.comp continuous_snd) (fun _ => hper) 0
  exact ⟨C, fun x => hC 0 ⟨le_rfl, le_rfl⟩ x⟩

variable {S : ParticleSystem P δ w N μ} (FD : FiltData S)
  {c : (Fin N → ℝ) → Fin k → ℝ} {h : ℝ → (Fin N → ℝ) → Fin k → ℝ}

/-- **Master bridge, general form.** `F(t, Y_t) - F(0, Y_0) - ∫₀ᵗ L F` is an `ℱ`-martingale. -/
theorem master_aux (hc : Continuous c) (hcp : PerX c)
    (hh : Continuous fun p : ℝ × (Fin N → ℝ) => h p.1 p.2) (hhp : ∀ r, PerX (h r))
    {F : ℝ → Est N k → ℝ} (hF : Smooth2 F) (hP : XPer F) (T : ℝ≥0) :
    ∃ G : ℝ≥0 → Ω → ℝ, Martingale G FD.ℱ μ ∧
      ∀ t : ℝ≥0, ∀ ω, G t ω = F t (Yst S c h T t ω) - F 0 (Yst S c h T 0 ω) -
        ∫ r in (0 : ℝ)..t, genF F (betaT P δ w N h T)
          (ContinuousLinearMap.inl ℝ (Fin N → ℝ) (Fin k → ℝ)) r (Yst S c h T r.toNNReal ω) := by
  obtain ⟨Ch, hCh⟩ := bdd_h_periodic h hh hhp T
  obtain ⟨Cc, hCc⟩ := bdd_c_periodic c hc hcp
  have hCh0 : 0 ≤ Ch := (norm_nonneg _).trans (hCh 0 ⟨le_rfl, T.coe_nonneg⟩ 0)
  have hCc0 : 0 ≤ Cc := (norm_nonneg _).trans (hCc 0)
  have hY := driftBM_Yst FD hc hh T ⟨Ch, hCh⟩
  refine ⟨genMart FD.toBF (Yst S c h T) (betaT P δ w N h T)
    (ContinuousLinearMap.inl ℝ (Fin N → ℝ) (Fin k → ℝ)) F, ?_, ?_⟩
  · refine generator_martingale_unif hY hF fun T' => ?_
    refine ⟨(univ : Set (Fin N → ℝ)) ×ˢ Metric.closedBall (0 : Fin k → ℝ) (Cc + Ch * T'),
      unif_of_periodic hF hP (isCompact_closedBall _ _),
      convex_univ.prod (convex_closedBall _ _), Filter.Eventually.of_forall fun ω t ht => ⟨mem_univ _, ?_⟩⟩
    rw [mem_closedBall_zero_iff]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    have h1 : ‖c (S.φ 0 ω) i‖ ≤ Cc := (norm_le_pi_norm (c (S.φ 0 ω)) i).trans (hCc _)
    have h2 : ‖∫ r in (0 : ℝ)..t, h (clampT T r) (S.φ r.toNNReal ω) i‖ ≤ Ch * |(t : ℝ) - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun r _ => ?_
      exact (norm_le_pi_norm (h (clampT T r) (S.φ r.toNNReal ω)) i).trans
        (hCh _ (clampT_mem T r) _)
    rw [sub_zero, abs_of_nonneg t.coe_nonneg] at h2
    have h3 : Ch * (t : ℝ) ≤ Ch * T' := mul_le_mul_of_nonneg_left (by exact_mod_cast ht) hCh0
    show ‖c (S.φ 0 ω) i + ∫ r in (0 : ℝ)..t, h (clampT T r) (S.φ r.toNNReal ω) i‖ ≤ _
    exact (norm_add_le _ _).trans (by linarith)
  · intro t ω
    rfl

/-- **Master bridge.** If `L F = 0` on `[0,T]` along the augmented dynamics, then
`F(t, Y_t) - F(0, Y_0)` agrees on `[0,T]` with an `ℱ`-martingale. -/
theorem master (hc : Continuous c) (hcp : PerX c)
    (hh : Continuous fun p : ℝ × (Fin N → ℝ) => h p.1 p.2) (hhp : ∀ r, PerX (h r))
    {F : ℝ → Est N k → ℝ} (hF : Smooth2 F) (hP : XPer F) (T : ℝ≥0)
    (hL : ∀ r ∈ Icc (0 : ℝ) T, ∀ y, genF F (betaT P δ w N h T)
      (ContinuousLinearMap.inl ℝ (Fin N → ℝ) (Fin k → ℝ)) r y = 0) :
    ∃ G : ℝ≥0 → Ω → ℝ, Martingale G FD.ℱ μ ∧
      ∀ t : ℝ≥0, t ≤ T → ∀ ω, G t ω = F t (Yst S c h T t ω) - F 0 (Yst S c h T 0 ω) := by
  obtain ⟨G, hG, hGt⟩ := master_aux FD hc hcp hh hhp hF hP T
  refine ⟨G, hG, fun t ht ω => ?_⟩
  rw [hGt t ω]
  have : ∫ r in (0 : ℝ)..t, genF F (betaT P δ w N h T)
        (ContinuousLinearMap.inl ℝ (Fin N → ℝ) (Fin k → ℝ)) r (Yst S c h T r.toNNReal ω) = 0 := by
    refine (intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun r hr => ?_).trans
      (by simp)
    rw [uIcc_of_le t.coe_nonneg] at hr
    exact hL r ⟨hr.1, hr.2.trans (by exact_mod_cast ht)⟩ _
  rw [this, sub_zero]

/-- **Master bridge, supermartingale form.** If `L F ≤ 0` on `[0,T]` then
`F(t, Y_t) - F(0, Y_0) ≤ G_t` on `[0,T]` for an `ℱ`-martingale `G` with `G_0 = 0`. -/
theorem master_le (hc : Continuous c) (hcp : PerX c)
    (hh : Continuous fun p : ℝ × (Fin N → ℝ) => h p.1 p.2) (hhp : ∀ r, PerX (h r))
    {F : ℝ → Est N k → ℝ} (hF : Smooth2 F) (hP : XPer F) (T : ℝ≥0)
    (hL : ∀ r ∈ Icc (0 : ℝ) T, ∀ y, genF F (betaT P δ w N h T)
      (ContinuousLinearMap.inl ℝ (Fin N → ℝ) (Fin k → ℝ)) r y ≤ 0) :
    ∃ G : ℝ≥0 → Ω → ℝ, Martingale G FD.ℱ μ ∧ (∀ ω, G 0 ω = 0) ∧
      ∀ t : ℝ≥0, t ≤ T → ∀ ω, F t (Yst S c h T t ω) - F 0 (Yst S c h T 0 ω) ≤ G t ω := by
  obtain ⟨G, hG, hGt⟩ := master_aux FD hc hcp hh hhp hF hP T
  refine ⟨G, hG, fun ω => ?_, fun t ht ω => ?_⟩
  · rw [hGt 0 ω]; simp
  · rw [hGt t ω]
    have : ∫ r in (0 : ℝ)..t, genF F (betaT P δ w N h T)
        (ContinuousLinearMap.inl ℝ (Fin N → ℝ) (Fin k → ℝ)) r (Yst S c h T r.toNNReal ω) ≤ 0 := by
      have h0 := intervalIntegral.integral_nonneg (μ := volume) (a := (0 : ℝ)) (b := t)
        (f := fun r => -genF F (betaT P δ w N h T)
          (ContinuousLinearMap.inl ℝ (Fin N → ℝ) (Fin k → ℝ)) r (Yst S c h T r.toNNReal ω))
        t.coe_nonneg fun r hr => neg_nonneg.2
          (hL r ⟨hr.1, hr.2.trans (by exact_mod_cast ht)⟩ _)
      rw [intervalIntegral.integral_neg] at h0
      linarith
    linarith

end Master

end Kuramoto.T2
