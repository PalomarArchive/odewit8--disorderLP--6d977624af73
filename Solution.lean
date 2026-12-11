module
public import KuramotoLean.SubmissionStatement
public import KuramotoLean.TravelingWave

@[expose] public section
noncomputable section
namespace KuramotoLP
open Real MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
def Params.toKuramoto (P : Params) : Kuramoto.Params where
  d := P.d
  K := P.K
  ω := P.ω
  lam := P.lam
  lam_pos := P.lam_pos
  sum_lam := P.sum_lam
  ω_neg := P.ω_neg
  lam_neg := P.lam_neg

theorem LPprofile_eq (P : Params) (δ r ψ : ℝ) :
    LPprofile P δ r ψ = Kuramoto.rotH P.toKuramoto ψ (Kuramoto.T3.q0H P.toKuramoto δ r) := by
  let Q := Kuramoto.rotH P.toKuramoto ψ (Kuramoto.T3.q0H P.toKuramoto δ r)
  have hc (k : Idx P.d) (n : ℕ) :
      WithLp.ofLp Q k n = LPprofileCoeff P δ r ψ k n := by
    dsimp only [Q]
    exact (Kuramoto.T1.rotH_apply' (P := P.toKuramoto) ψ (Kuramoto.T3.q0H P.toKuramoto δ r) k n).trans (by rfl)
  change LPprofile P δ r ψ = Q
  ext k n
  have hm : Memℓp (LPprofileCoeff P δ r ψ k) 2 := by
    convert lp.memℓp (WithLp.ofLp Q k) using 1
    exact funext fun n => (hc k n).symm
  simpa [LPprofile, hm, ofMem] using (hc k n).symm
section SolutionParticles

open MeasureTheory

variable {P : Params} {δ : ℝ} {w : ℕ → Idx P.d} {N : ℕ}
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- View the stated stochastic Kuramoto system in the proof library. -/
def ParticleSystem.toKuramoto (S : ParticleSystem P δ w N μ) :
    Kuramoto.ParticleSystem P.toKuramoto δ w N μ where
  B := S.B
  φ := S.φ
  brownian := S.brownian
  iIndep_B := S.iIndep_B
  measurable_B := S.measurable_B
  measurable_φ := S.measurable_φ
  continuous_φ := S.continuous_φ
  indep_init := S.indep_init
  solves := S.solves

/-- Both empirical profiles use the classwise empirical measures of the same angles. -/
theorem muN_toKuramoto (S : ParticleSystem P δ w N μ) (s : ℝ) (ω : Ω) :
    muN S s ω = Kuramoto.muN S.toKuramoto s ω := by
  rfl

end SolutionParticles

theorem theorem_2_3.{u} (P : Params) (hK : 1 < P.K) : TravelingWaveLimit.{u} P := by
  obtain ⟨η, hη, r, A, C, hA, hC, hδ⟩ := Kuramoto.theorem_2_3.{u} P.toKuramoto hK
  refine ⟨η, hη, r, A, C, hA, hC, ?_⟩
  intro δ hsmall
  obtain ⟨hr, hfix, hquad, b, hexp, C0, hC0, ε₀, hε₀, htraj⟩ := hδ δ hsmall
  refine ⟨hr, hfix, hquad, b, hexp, C0, hC0, ε₀, hε₀, ?_⟩
  intro p0
  obtain ⟨θ0, hphase⟩ := htraj p0
  refine ⟨θ0, ?_⟩
  intro Ω _ μ _ w hw tf htf sys hnear hconv ε hε
  obtain ⟨ψ, hψ⟩ := hnear
  have heq (ψ : ℝ) : LPprofile P δ (r δ) ψ = Kuramoto.LPprofile P.toKuramoto δ (r δ) ψ :=
    (LPprofile_eq _ _ _ _).trans (Kuramoto.LPprofile_eq _ _ _ _).symm
  rw [heq] at hψ
  simp only [muN_toKuramoto] at hconv
  have hxi (N : ℕ) : xi P w N = Kuramoto.xi P.toKuramoto w N := rfl
  have H := hphase μ w hw tf htf (fun N => (sys N).toKuramoto) ⟨ψ, hψ⟩ hconv ε hε
  simp only [muN_toKuramoto, heq, hxi]
  convert H using 1
  rfl

end KuramotoLP
