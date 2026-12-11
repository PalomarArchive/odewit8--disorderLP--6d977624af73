module

public import KuramotoLean.Final

@[expose] public section

noncomputable section

namespace Kuramoto

open Real Filter Topology MeasureTheory Set

/-- Fourier coordinates of the rotated synchronized profile in the weighted H⁻¹ norm. -/
def LPprofileCoeff (P : Params) (δ r ψ : ℝ) (k : Idx P.d) (n : ℕ) : ℂ :=
  Complex.exp (((-(freq n * ψ) : ℝ) : ℂ) * Complex.I) *
    ((Real.sqrt (P.lam k) : ℂ) * (((freq n ^ (-1 : ℝ) : ℝ) : ℂ) *
      fc (q δ (P.ω k) (2 * P.K * r)) ((n : ℤ) + 1)))

/-- Classwise square-summable representation of this smooth periodic density. -/
noncomputable def LPprofile (P : Params) (δ r ψ : ℝ) : Hd P := by
  classical
  exact WithLp.toLp 2 fun k =>
    if h : Memℓp (LPprofileCoeff P δ r ψ k) 2 then ofMem _ h else 0

theorem LPprofile_eq (P : Params) (δ r ψ : ℝ) :
    LPprofile P δ r ψ = rotH P ψ (T3.q0H P δ r) := by
  have hc (k : Idx P.d) (n : ℕ) :
      WithLp.ofLp (rotH P ψ (T3.q0H P δ r)) k n = LPprofileCoeff P δ r ψ k n := by
    rw [T1.rotH_apply']
    rfl
  ext k n
  have hm : Memℓp (LPprofileCoeff P δ r ψ k) 2 := by
    convert lp.memℓp (WithLp.ofLp (rotH P ψ (T3.q0H P δ r)) k) using 1
    exact funext fun n => (hc k n).symm
  simpa [LPprofile, hm, ofMem] using (hc k n).symm

open scoped NNReal ENNReal

/-- Luçon–Poquet, Theorem 2.3. On the local synchronized branch, the empirical
profile of the finite particle system follows a traveling wave on the square-root
time scale, uniformly after a logarithmic initial time. -/
theorem theorem_2_3.{u} (P : Params) (hK : 1 < P.K) :
    ∃ η : ℝ, 0 < η ∧ ∃ r : ℝ → ℝ, ∃ A C : ℝ, 0 ≤ A ∧ 0 ≤ C ∧
    ∀ δ : ℝ, |δ| ≤ η →
      0 < r δ ∧ r δ = Ψδ P δ (2 * P.K * r δ) ∧ |r δ - r 0| ≤ A * δ ^ 2 ∧
      ∃ b : (Idx P.d → ℝ) →ₗ[ℝ] ℝ,
      (∀ ξ, ∑ k, ξ k = 0 →
        |b ξ - δ * ∑ k, ξ k * P.ω k| ≤ C * δ ^ 2 * ∑ k, |ξ k|) ∧
      ∃ C0 : ℝ, 0 ≤ C0 ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ p0 : Hd P, ∃ θ0 : ℝ, ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (w : ℕ → Idx P.d), Admissible P w → ∀ tf : ℝ, 0 ≤ tf →
      ∀ (sys : ∀ N, ParticleSystem P δ w N μ),
        (∃ ψ, ‖p0 - LPprofile P δ (r δ) ψ‖ ≤ ε₀) →
        (∀ ε > 0, Tendsto (fun N => μ.real {ω | ε ≤ ‖muN (sys N) 0 ω - p0‖}) atTop (𝓝 0)) →
        ∀ ε > 0, Tendsto (fun N : ℕ => μ.real {ω | ENNReal.ofReal ε ≤
          ⨆ t : Icc (C0 * (N : ℝ) ^ (-1 / 2 : ℝ) * Real.log N) tf,
            ENNReal.ofReal ‖muN (sys N) (Real.sqrt N * (t : ℝ)) ω -
              LPprofile P δ (r δ) (θ0 + b (xi P w N) * (t : ℝ))‖}) atTop (𝓝 0) := by
  let L := T1.linearTheory_stBranch P hK
  let B := stBranch P hK
  obtain ⟨_, hr, _, hzero, hself, hquad⟩ := stBranch_spec P hK
  obtain ⟨η, hη, C, hC, hexp⟩ := b_expansion hK L
  let a := |B.C₀| + 1
  have ha : 0 < a := by dsimp [a]; positivity
  let radius := min (min η L.δ₁) (min 1 (B.r₀ / a))
  have hradius : 0 < radius :=
    lt_min (lt_min hη L.δ₁_pos) (lt_min one_pos (div_pos hr ha))
  refine ⟨radius / 2, half_pos hradius, B.rδ, |B.C₀|, C, abs_nonneg _, hC, ?_⟩
  intro δ hclosed
  have hδ : |δ| < min (min η L.δ₁) (min 1 (B.r₀ / a)) :=
    hclosed.trans_lt (half_lt_self hradius)
  obtain ⟨⟨hη', hL⟩, h1, hd⟩ := (lt_min_iff.mp hδ).imp lt_min_iff.mp lt_min_iff.mp
  have hB := abs_lt.mp (hL.trans_le L.δ₁_le)
  have he : |B.rδ δ - B.r₀| ≤ |B.C₀| * δ ^ 2 :=
    (hquad δ hB).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _))
  have hs : δ ^ 2 ≤ |δ| := by
    calc δ ^ 2 = |δ| * |δ| := by rw [← sq, sq_abs]
         _ ≤ |δ| * 1 := mul_le_mul_of_nonneg_left h1.le (abs_nonneg _)
         _ = _ := mul_one _
  have hs' : |B.C₀| * δ ^ 2 ≤ a * |δ| :=
    mul_le_mul (by dsimp [a]; linarith) hs (sq_nonneg _) ha.le
  have hlt : a * |δ| < B.r₀ := by simpa [mul_comm] using (lt_div_iff₀ ha).mp hd
  have hrδ : 0 < B.rδ δ := by linarith [neg_le_abs (B.rδ δ - B.r₀)]
  let LA := L.lin δ hL
  obtain ⟨hadd, hsmul⟩ := bFun_linear LA
  let b : (Idx P.d → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := bFun LA, map_add' := hadd, map_smul' := hsmul }
  let C0 := LA.K.T * (1 / 2 - 2 * zeta) / Real.log 2 + 1
  let D := T3.Asm.pdeTheory.{u} LA
  have hC0 : 0 ≤ C0 := by
    dsimp only [C0]
    have hT := LA.K.one_le_T
    have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
    have hz : 0 < 1 / 2 - 2 * zeta := by norm_num [zeta]
    positivity
  refine ⟨hrδ, hself δ hB, ?_, b, hexp δ hL hη' h1.le, C0, hC0, D.ε₀, D.ε₀_pos, ?_⟩
  · simpa only [show B.rδ 0 = B.r₀ from hzero] using he
  intro p0
  refine ⟨D.θ0 p0, ?_⟩
  intro Ω _ μ _ w hw tf htf sys hnear hconv ε hε
  let SI : StochasticInputs w μ LA tf (fun N : ℕ => C0 * Real.log N) C0 :=
    ⟨sys, fun _ => rfl, hC0, htf⟩
  obtain ⟨ψ,hψ⟩ := hnear
  rw [LPprofile_eq] at hψ
  let PI : PDEInput SI := ⟨D.θ0 p0, D.s₁ p0, D.s₁_nonneg p0,
    D.step1 μ w hw sys p0 ⟨ψ,hψ⟩ hconv⟩
  simp only [LPprofile_eq]
  have hC : LA.K.T * (1 / 2 - 2 * zeta) / Real.log 2 + 1 ≤ C0 := le_rfl
  have hgood := dynamics PI PI.ψn
    (fun ε₀ N => SI.Aev (PI.ψn ε₀) N ∩ PI.A2ev ε₀ N ∩ PI.A3ev ε₀ N)
    (fun ε₀ hε₀ => tendsto_noiseEvents PI hw (fun N => rfl) hC hε₀)
    (hw.2 zeta (by norm_num [zeta]))
    (fun ε₀ => Conditioning.tendsto_Ω2ev SI _ (PI.measurable_ψn ε₀) hw) (fun ε₀ hε₀ => by
      filter_upwards [hw.2 zeta (by norm_num [zeta]), eventually_gt_atTop 0,
        PI.eventually_large hε₀ hC (fun N => rfl), eventually_classCount_pos P w hw] with
        N hx hN0 hlarge hpos hS ω hω
      obtain ⟨hsm2, hH, hσ1, hσ2⟩ := hS
      have hφ : Continuous fun s : ℝ≥0 => (SI.sys N).φ s ω := hω.1.2
      obtain ⟨⟨hA, hA2⟩, hA3⟩ := hω.2
      exact ⟨(PathResidual.of_events PI hε₀ hN0 (MildDict.of_pos hpos) hφ hx hlarge hsm2 hH hσ1 hσ2
        hω.1.1.2 hA2 hA3 hA).toData hN0 hx hlarge⟩) (half_pos hε)
  obtain ⟨G, hG, hprob⟩ := hgood
  refine squeeze_zero' (.of_forall fun _ => measureReal_nonneg) ?_ hprob
  filter_upwards [hG] with N hN
  refine measureReal_mono ?_ (measure_ne_top μ _)
  intro ω hbad hgood
  change ENNReal.ofReal ε ≤ _ at hbad
  have ht := fun (t : Icc (C0 * (N : ℝ) ^ (-1 / 2 : ℝ) * Real.log N) tf) =>
    ENNReal.ofReal_le_ofReal (hN ω hgood t t.2)
  exact (not_le_of_gt ((iSup_le ht).trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff hε).2 (half_lt_self hε)))) hbad

end Kuramoto
