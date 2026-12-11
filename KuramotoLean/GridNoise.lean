module

public import KuramotoLean.MildEquation

/-!
# The block-noise event of a grid, bounded once (WP8b, step 2)

For a grid `(a0, Tst, nf, ψ)` (block `n` restarts at `a0 + (n-1) Tst` with phase `ψ (n-1)`, which must
be `ℱ_{a0 + (n-1) Tst}`-measurable) the event `gridA` of Luçon–Poquet's `Ã^N` is bounded by the
general restart (`sysR`, `itoR`), Prop. 4.1 (`prop41_Z`) and the union bound over the `nf` blocks.
It is used for the three schemes of §7 (steps 2, 3, and the main scheme).
-/

@[expose] public section

noncomputable section

namespace Kuramoto

open Set MeasureTheory Filter Topology
open scoped NNReal ENNReal

variable {P : Params}

section Grid

variable {Ω : Type*} [m : MeasurableSpace Ω] {δ r : ℝ} {hr : SelfCons P δ r} {w : ℕ → Idx P.d}
  {μ : Measure Ω} [IsProbabilityMeasure μ] {LA : LinearAt P δ r hr} {tf : ℝ} {t0 : ℕ → ℝ} {C0 : ℝ}
  (SI : StochasticInputs w μ LA tf t0 C0)

/-- The constant of Prop. 4.1 (`n = 17`) for blocks of length `Tst`. -/
def noiseCT (LA : LinearAt P δ r hr) (c Tst : ℝ) : ℝ :=
  |KuramotoLean.NoiseEvent.noiseConst 17 zeta
    (4 ^ 17 * (2 * (Real.exp (1 / 2) * (2 * 17).factorial * (Moments.momK LA.adj Tst / c) ^ 17)))|

/-- **Bad noise of one block of a grid** is contained, up to a null set, in the event of `prop41_Z`
for the restarted system (Parseval `lt_iSup_sq_noiseH`, the scalar noise being represented in `Hd`
by the mild equation `frame_pair`). -/
theorem gridBad_le {N : ℕ} (Dk : MildDict LA (SI.sys N)) {a0 : ℝ} (Tst : ℝ) (ha0 : 0 ≤ a0)
    (hT : 0 ≤ Tst) (ψ : ℕ → Ω → ℝ)
    (hψ : ∀ i : ℕ, Measurable[(SI.ito N).ℱ (a0 + (i : ℝ) * Tst).toNNReal] (ψ i)) (n : ℕ) :
    μ (SI.gridBad N a0 Tst ψ n) ≤ μ (noiseEv LA.adj
      (SI.sysR N (a0 + ((n - 1 : ℕ) : ℝ) * Tst) (ψ (n - 1))
        (by positivity) (hψ (n - 1))) stdBasis Tst) := by
  refine measure_mono_ae ?_
  filter_upwards [(SI.sys N).solves] with ω hω
  rintro ⟨t, ht, hlt⟩
  set ψ0 : ℝ := ψ (n - 1) ω with hψ0
  have hφ : Continuous fun s : ℝ≥0 => (SI.sys N).φ s ω := hω.1
  have hy : Continuous (ysh LA (SI.sys N) (a0 + ((n - 1 : ℕ) : ℝ) * Tst) ψ0 ω) := by
    have hc := continuous_muN_of_continuous_path (SI.sys N) ω Dk.hpos hφ
    exact (rotH P (-ψ0)).continuous.comp ((hc.comp (continuous_const.add continuous_id)).sub
      continuous_const)
  have hnorm : ‖SI.gridZ N a0 Tst ψ n t ω‖ = ‖noiseH (fun h => Moments.Zpath LA.adj.toAdjSmooth w h
      t.toNNReal (xsh (SI.sys N) (a0 + ((n - 1 : ℕ) : ℝ) * Tst) ψ0 ω))‖ :=
    norm_blockNoiseA LA.adj.toAdjSmooth (SI.sys N) (a0 + ((n - 1 : ℕ) : ℝ) * Tst) ψ0 ω t
  have hb : 0 ≤ Real.sqrt (Tst / N) * (N : ℝ) ^ zeta := by positivity
  have hlt' := lt_iSup_sq_noiseH stdBasis_hon stdBasis_htot
    ⟨_, frame_pair Dk ω (a0 + ((n - 1 : ℕ) : ℝ) * Tst) ψ0 hφ hy ht.1⟩ hb (hnorm ▸ hlt)
  have hfun : (fun s => (SI.sysR N (a0 + ((n - 1 : ℕ) : ℝ) * Tst) (ψ (n - 1)) (by positivity) (hψ (n - 1))).φ s ω) =
      xsh (SI.sys N) (a0 + ((n - 1 : ℕ) : ℝ) * Tst) ψ0 ω :=
    funext fun s => SI.sysR_φ N _ _ _ _ s ω
  have e : ∀ l, Moments.Zproc LA.adj.toAdjSmooth
      (SI.sysR N (a0 + ((n - 1 : ℕ) : ℝ) * Tst) (ψ (n - 1)) (by positivity) (hψ (n - 1))) (stdBasis l) t.toNNReal ω =
      Moments.Zpath LA.adj.toAdjSmooth w (stdBasis l) t.toNNReal (xsh (SI.sys N) (a0 + ((n - 1 : ℕ) : ℝ) * Tst) ψ0 ω) :=
    fun l => congrArg (Moments.Zpath LA.adj.toAdjSmooth w (stdBasis l) t.toNNReal) hfun
  refine ⟨t, ht, ?_⟩
  simp only [e]
  exact hlt'

/-- **`P((Ã^N)ᶜ) ≤ nf · C' N^{-34ζ}`**: union bound over the `nf` blocks of the grid, each bounded by
`prop41_Z` for the restarted system. -/
theorem measureReal_gridA_compl_le {N : ℕ} (Dk : MildDict LA (SI.sys N)) {a0 : ℝ} (Tst : ℝ)
    (ha0 : 0 ≤ a0) (hT : 1 ≤ Tst) (nf : ℕ) (ψ : ℕ → Ω → ℝ)
    (hψ : ∀ i : ℕ, Measurable[(SI.ito N).ℱ (a0 + (i : ℝ) * Tst).toNNReal] (ψ i))
    (hN : 0 < N) {c : ℝ} (hc : 0 < c) (hcls : ∀ k, c * N ≤ classCount P w N k) :
    μ.real (SI.gridA N a0 Tst nf ψ)ᶜ ≤
      (nf : ℝ) * (noiseCT LA c Tst * (N : ℝ) ^ (-(2 * ((17 : ℕ) : ℝ) * zeta))) := by
  have hT0 : 0 ≤ Tst := by linarith
  have hE : ∀ n, μ (noiseEv LA.adj (SI.sysR N (a0 + ((n - 1 : ℕ) : ℝ) * Tst) (ψ (n - 1))
      (by positivity) (hψ (n - 1))) stdBasis Tst) ≤
      ENNReal.ofReal (noiseCT LA c Tst * (N : ℝ) ^ (-(2 * ((17 : ℕ) : ℝ) * zeta))) := by
    intro n
    have h := Moments.prop41_Z (SI.itoR N (a0 + ((n - 1 : ℕ) : ℝ) * Tst) (ψ (n - 1))
      (by positivity) (hψ (n - 1)))
      (SI.itoVecR N (a0 + ((n - 1 : ℕ) : ℝ) * Tst) (ψ (n - 1)) (by positivity) (hψ (n - 1)))
      LA.adj (T := Tst) hT hc hN hcls stdBasis stdBasis_smooth stdBasis_hon (n := 17) (ζ := zeta)
      (by norm_num [zeta]) (by norm_num [zeta])
      (fun l => (Moments.ae_continuous_Zproc LA.adj.toAdjSmooth
        (SI.sysR N (a0 + ((n - 1 : ℕ) : ℝ) * Tst) (ψ (n - 1)) (by positivity) (hψ (n - 1)))
        (stdBasis_smooth l)).mono fun ω hω => hω.continuousOn)
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    have hX0 : 0 ≤ (N : ℝ) ^ (-(2 * ((17 : ℕ) : ℝ) * zeta)) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    exact mul_le_mul_of_nonneg_right (le_abs_self _) hX0
  have hsub : (SI.gridA N a0 Tst nf ψ)ᶜ ⊆ ⋃ n ∈ Finset.Icc 1 nf, SI.gridBad N a0 Tst ψ n := by
    intro ω hω
    simp only [StochasticInputs.gridA, mem_compl_iff, mem_setOf_eq, not_forall] at hω
    obtain ⟨n, h1, h2, t, ht, h3⟩ := hω
    simp only [mem_iUnion, Finset.mem_Icc, StochasticInputs.gridBad, mem_setOf_eq]
    exact ⟨n, ⟨h1, h2⟩, t, ht, not_le.1 h3⟩
  set X : ℝ := noiseCT LA c Tst * (N : ℝ) ^ (-(2 * ((17 : ℕ) : ℝ) * zeta)) with hX
  have hX0 : 0 ≤ X := mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have h1 : μ (SI.gridA N a0 Tst nf ψ)ᶜ ≤ nf • ENNReal.ofReal X := by
    refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
    refine (Finset.sum_le_card_nsmul _ _ (ENNReal.ofReal X) fun n hn => ?_).trans ?_
    · exact (gridBad_le SI Dk Tst ha0 hT0 ψ hψ n).trans (hE n)
    · simp
  have h2 := ENNReal.toReal_mono (by simp [ENNReal.mul_eq_top]) h1
  rw [nsmul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal hX0] at h2
  exact h2

end Grid

/-- The constant `noiseCT` is monotone in the block length (it grows with `momK`). -/
lemma noiseCT_mono {δ r : ℝ} {hr : SelfCons P δ r} (LA : LinearAt P δ r hr) {c : ℝ} (hc : 0 < c)
    {T1 T2 : ℝ} (hT1 : 0 < T1) (h12 : T1 ≤ T2) : noiseCT LA c T1 ≤ noiseCT LA c T2 := by
  have hm : Moments.momK LA.adj T1 ≤ Moments.momK LA.adj T2 := by
    unfold Moments.momK
    have h1 := LA.adj.toAdjSmooth.supC_pos
    have h2 := LA.adj.Cinc_pos
    have hT2 : 0 < T2 := lt_of_lt_of_le hT1 h12
    have a1 : T1 ^ ((1 : ℝ) - 1 / 4) ≤ T2 ^ ((1 : ℝ) - 1 / 4) :=
      Real.rpow_le_rpow hT1.le h12 (by norm_num)
    have a2 : T1 ^ ((3 / 8 : ℝ) - 1 / 4) ≤ T2 ^ ((3 / 8 : ℝ) - 1 / 4) :=
      Real.rpow_le_rpow hT1.le h12 (by norm_num)
    have a3 : T1 ^ (1 / 8 : ℝ) ≤ T2 ^ (1 / 8 : ℝ) := Real.rpow_le_rpow hT1.le h12 (by norm_num)
    gcongr
  have hm0 := Moments.momK_pos LA.adj hT1
  set C1 : ℝ := 4 ^ 17 * (2 * (Real.exp (1 / 2) * (2 * 17).factorial * (Moments.momK LA.adj T1 / c) ^ 17))
    with hC1
  set C2 : ℝ := 4 ^ 17 * (2 * (Real.exp (1 / 2) * (2 * 17).factorial * (Moments.momK LA.adj T2 / c) ^ 17))
    with hC2
  have hC12 : C1 ≤ C2 := by
    rw [hC1, hC2]
    gcongr
  have hC10 : 0 ≤ C1 := by rw [hC1]; positivity
  have hg : 0 < KuramotoLean.GRR.grrConst (2 * ((17 : ℕ) : ℝ)) zeta :=
    KuramotoLean.GRR.grrConst_pos (by norm_num) (by norm_num [zeta])
  have hk : 0 < 4 / (((17 : ℕ) : ℝ) / 4 - 1 - zeta) := by
    apply div_pos (by norm_num); norm_num [zeta]
  unfold noiseCT KuramotoLean.NoiseEvent.noiseConst
  rw [← hC1, ← hC2]
  have e1 : 0 ≤ KuramotoLean.GRR.grrConst (2 * ((17 : ℕ) : ℝ)) zeta * C1 * (4 / (((17 : ℕ) : ℝ) / 4 - 1 - zeta)) := by
    positivity
  rw [abs_of_nonneg e1, abs_of_nonneg (by have := hC10.trans hC12; positivity)]
  gcongr

lemma sqrt_div_mul_eq {T : ℝ} (hT : 0 ≤ T) {N : ℕ} (hN : 0 < N) :
    Real.sqrt (T / N) * (N : ℝ) ^ zeta = Real.sqrt T * etaN N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have e1 : Real.sqrt (T / N) = Real.sqrt T * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_div hT, Real.sqrt_eq_rpow (N : ℝ), Real.rpow_neg hN'.le]; rw [div_eq_mul_inv]
  rw [e1, mul_assoc, etaN, ← Real.rpow_add hN']
  congr 2; ring

section Grid2

variable {Ω : Type*} [m : MeasurableSpace Ω] {δ r : ℝ} {hr : SelfCons P δ r} {w : ℕ → Idx P.d}
  {μ : Measure Ω} [IsProbabilityMeasure μ] {LA : LinearAt P δ r hr} {tf : ℝ} {t0 : ℕ → ℝ} {C0 : ℝ}
  (SI : StochasticInputs w μ LA tf t0 C0)

/-- **`StopBounds.hZ` from the grid event**: on `Ã^N` for the grid of the scheme `S` (start `S.t0`, step
`S.T`, `S.nf` blocks, phases `ψ`, which are those of `S`), the stopped noise of `S` obeys the bound
of `hZ` (blocks after the stopping time repeat the block `n_τ`). -/
theorem blkZ_bound_of_gridA {N : ℕ} (hN : 0 < N) {ω : Ω} (S : Scheme (Hd P)) (ψ : ℕ → Ω → ℝ)
    (hψS : ∀ i, i < S.nf → ψ i ω = S.psi i) (hω : ω ∈ SI.gridA N S.t0 S.T S.nf ψ) :
    ∀ n, 1 ≤ n → n ≤ S.nf → ∀ t ∈ Icc (0 : ℝ) S.T,
      ‖blkZ (LA := LA) (sys := SI.sys N) S ω n t‖ ≤ Real.sqrt S.T * etaN N := by
  intro n hn1 hnf t ht
  have hT0 : 0 ≤ S.T := S.T_pos.le
  have hτ1 := Scheme.one_le_nτ S
  set n' := min n S.nτ with hn'
  have hn'1 : 1 ≤ n' := le_min hn1 hτ1
  have hn'f : n' ≤ S.nf := (min_le_left _ _).trans hnf
  have hn'τ : n' ≤ S.nτ := min_le_right _ _
  have hpsi : S.psi (n - 1) = S.psi (n' - 1) := by
    unfold Scheme.psi
    congr 2
    omega
  have e : blkZ (LA := LA) (sys := SI.sys N) S ω n t = SI.gridZ N S.t0 S.T ψ n' t ω := by
    unfold blkZ StochasticInputs.gridZ blockNoiseA
    have h1 : min n S.nτ - 1 = n' - 1 := rfl
    have h2 : ψ (n' - 1) ω = S.psi (n' - 1) := hψS _ (by omega)
    rw [h1, h2, hpsi]
    rfl
  rw [e]
  have := hω n' hn'1 hn'f t ht
  rwa [sqrt_div_mul_eq hT0 hN] at this

end Grid2

section Tendsto

variable {Ω : Type*} [m : MeasurableSpace Ω] {δ r : ℝ} {hr : SelfCons P δ r} {w : ℕ → Idx P.d}
  {μ : Measure Ω} [IsProbabilityMeasure μ] {LA : LinearAt P δ r hr} {tf : ℝ} {t0 : ℕ → ℝ} {C0 : ℝ}
  (SI : StochasticInputs w μ LA tf t0 C0)

/-- **`P((Ã^N)ᶜ) → 0`** for any family of grids with `1 ≤ Tst ≤ Tmax` and `nf ≤ A √N`
(the three schemes of §7 are of this kind). -/
theorem tendsto_gridA_compl (hw : Admissible P w) {A : ℝ} (hA : 0 ≤ A) {Tmax : ℝ}
    (a0 Tst : ℕ → ℝ) (nf : ℕ → ℕ) (ψ : ℕ → ℕ → Ω → ℝ) (ha0 : ∀ N, 0 ≤ a0 N)
    (hT : ∀ᶠ N : ℕ in atTop, 1 ≤ Tst N ∧ Tst N ≤ Tmax)
    (hnf : ∀ᶠ N : ℕ in atTop, (nf N : ℝ) ≤ A * Real.sqrt N)
    (hψ : ∀ N (i : ℕ), Measurable[(SI.ito N).ℱ (a0 N + (i : ℝ) * Tst N).toNNReal] (ψ N i)) :
    Tendsto (fun N : ℕ => μ.real (SI.gridA N (a0 N) (Tst N) (nf N) (ψ N))ᶜ) atTop (𝓝 0) := by
  obtain ⟨c, hc, hcls⟩ := exists_classCount_ge hw
  have h0 : Tendsto (fun N : ℕ => (A * noiseCT LA c Tmax) * (N : ℝ) ^ (-(13 / 8 : ℝ))) atTop
      (𝓝 0) := by
    simpa using (tendsto_natCast_rpow_neg (a := 13 / 8) (by norm_num)).const_mul
      (A * noiseCT LA c Tmax)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
    (Eventually.of_forall fun N => measureReal_nonneg) ?_
  filter_upwards [eventually_gt_atTop 0, hcls, hT, hnf, eventually_classCount_pos P w hw] with
    N hN hcl ⟨hT1, hT2⟩ hn hpos
  have hNp : (0 : ℝ) < N := by exact_mod_cast hN
  have hDk : MildDict LA (SI.sys N) := MildDict.of_pos hpos
  refine (measureReal_gridA_compl_le SI hDk (Tst N) (ha0 N) hT1 (nf N) (ψ N) (hψ N) hN hc hcl).trans ?_
  have hX : (N : ℝ) ^ (-(2 * ((17 : ℕ) : ℝ) * zeta)) * Real.sqrt N = (N : ℝ) ^ (-(13 / 8 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hNp]; congr 1; norm_num [zeta]
  have hX0 : 0 ≤ (N : ℝ) ^ (-(2 * ((17 : ℕ) : ℝ) * zeta)) := Real.rpow_nonneg hNp.le _
  have hC : noiseCT LA c (Tst N) ≤ noiseCT LA c Tmax :=
    noiseCT_mono LA hc (by linarith) hT2
  have hC0 : 0 ≤ noiseCT LA c (Tst N) := abs_nonneg _
  calc (nf N : ℝ) * (noiseCT LA c (Tst N) * (N : ℝ) ^ (-(2 * ((17 : ℕ) : ℝ) * zeta)))
      ≤ (A * Real.sqrt N) * (noiseCT LA c Tmax * (N : ℝ) ^ (-(2 * ((17 : ℕ) : ℝ) * zeta))) := by
        gcongr
    _ = (A * noiseCT LA c Tmax) * ((N : ℝ) ^ (-(2 * ((17 : ℕ) : ℝ) * zeta)) * Real.sqrt N) := by
        ring
    _ = _ := by rw [hX]

end Tendsto

end Kuramoto
