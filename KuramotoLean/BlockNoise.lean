module

public import KuramotoLean.NoiseHilbert
public import KuramotoLean.LinearInputs

/-!
# The block noise `Z_{n,t}` as an `H^{-1}` vector (block D5, WP5)

Luçon–Poquet, arXiv:1505.00497, §4 and §5.1 (`eq:noise_Znt`). The scalar noise
`Z_t(h) = M^{F^t}_t` (`Moments.Zpath`) of a path `x` is turned into the `Hd`-valued noise by its
Fourier coefficients (`noiseH`); the noise of the block `n` is that of the path restarted at
`T_{n-1}` and rotated by `-ψ_{n-1}`, rotated back (`blockNoiseA`).
-/

@[expose] public section

noncomputable section

namespace Kuramoto

open Set MeasureTheory Real
open scoped NNReal

variable {P : Params}

/-- cosine test function in class `k₀` and mode `n₀`. -/
def tC (k₀ : Idx P.d) (n₀ : ℕ) : Idx P.d → ℝ → ℝ :=
  fun k θ => if k = k₀ then Real.cos (freq n₀ * θ) else 0

/-- sine test function in class `k₀` and mode `n₀`. -/
def tS (k₀ : Idx P.d) (n₀ : ℕ) : Idx P.d → ℝ → ℝ :=
  fun k θ => if k = k₀ then Real.sin (freq n₀ * θ) else 0


/-- The level `-1` Fourier coefficient of the noise from the scalar values on the test functions
`cos(mθ) e_k`, `sin(mθ) e_k`: `ẑ_{k,n} = (z(cos) - i z(sin)) / (2π λᵏ)`
(this is the inverse of `inner_funH_tC`, `inner_funH_tS` with the factor `4π` of `funH_pairing`). -/
def noiseCoeff (z : (Idx P.d → ℝ → ℝ) → ℝ) (k : Idx P.d) (n : ℕ) : ℂ :=
  (((z (tC k n) : ℝ) : ℂ) - Complex.I * ((z (tS k n) : ℝ) : ℂ)) / ((2 * π * P.lam k : ℝ) : ℂ)

/-- The coordinate `n` of the component `k` of the noise. -/
def noiseVal (z : (Idx P.d → ℝ → ℝ) → ℝ) (k : Idx P.d) (n : ℕ) : ℂ :=
  ((Real.sqrt (P.lam k) : ℝ) : ℂ) * (((freq n)⁻¹ : ℝ) : ℂ) * noiseCoeff z k n

/-- The mode-`n` slice of the noise: the vector of `Hd` whose component `k` is the sequence with the
single nonzero entry `noiseVal z k n` at position `n`. -/
def noiseMode (z : (Idx P.d → ℝ → ℝ) → ℝ) (n : ℕ) : Hd P :=
  WithLp.toLp 2 fun k => lp.single 2 n (noiseVal z k n)

/-- **The `H^{-1}`-valued noise `Z_t ∈ Hd`** built from the scalar noise `z = Z_t(·)`: the sum
`∑ₙ` of its modes (the Fourier series of the noise). There is no case distinction: the sum is the
true element with the Fourier coefficients `noiseVal z` whenever the series converges, which is the
event of `prop41_Z` (`hasSum_noiseMode_iff`, `noiseH_eq_of_coord`); Mathlib's `tsum` convention
gives `0` off that event (`noiseH_of_not_mem`). -/
def noiseH (z : (Idx P.d → ℝ → ℝ) → ℝ) : Hd P := ∑' n, noiseMode z n

/-- The Fourier series of the noise converges to `u` iff `u` has the coordinates `noiseVal z`. -/
lemma hasSum_noiseMode_iff (z : (Idx P.d → ℝ → ℝ) → ℝ) (u : Hd P) :
    HasSum (noiseMode z) u ↔ ∀ k n, WithLp.ofLp u k n = noiseVal z k n := by
  have hce : HasSum (noiseMode z) u ↔ HasSum (fun n => WithLp.ofLp (noiseMode z n)) (WithLp.ofLp u) :=
    (ContinuousLinearEquiv.hasSum (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Idx P.d => L2))).symm
  rw [hce, Pi.hasSum]
  refine ⟨fun h k n => ?_, fun h k => ?_⟩
  · have hk : HasSum (fun m => lp.single 2 m (noiseVal z k m)) (WithLp.ofLp u k) := h k
    have hev := (hk.map (lp.evalCLM (E := fun _ : ℕ => ℂ) ℂ 2 n)
      (lp.evalCLM (E := fun _ : ℕ => ℂ) ℂ 2 n).continuous)
    have h2 : HasSum (fun m => lp.single 2 m (noiseVal z k m) n) (noiseVal z k n) := by
      convert hasSum_ite_eq n (noiseVal z k n) using 2 with m
      by_cases hm : n = m
      · subst hm; simp
      · rw [lp.single_apply_ne _ _ _ hm]; simp [Ne.symm hm]
    exact hev.unique h2
  · have hk : HasSum (fun m => lp.single 2 m (WithLp.ofLp u k m)) (WithLp.ofLp u k) :=
      lp.hasSum_single (p := 2) (by norm_num) _
    have e : (fun m => (noiseMode z m).ofLp k) = fun m => lp.single 2 m (WithLp.ofLp u k m) :=
      funext fun m => by simp [noiseMode, h k m]
    rw [e]; exact hk

/-- If `u ∈ Hd` has the Fourier coordinates `noiseVal z`, the noise is `u`. -/
lemma noiseH_eq_of_coord {z : (Idx P.d → ℝ → ℝ) → ℝ} {u : Hd P}
    (hu : ∀ k n, WithLp.ofLp u k n = noiseVal z k n) : noiseH z = u :=
  ((hasSum_noiseMode_iff z u).2 hu).tsum_eq

/-- If the Fourier series of the noise converges, its coefficient sequences are square summable. -/
lemma memℓp_noiseVal_of_summable {z : (Idx P.d → ℝ → ℝ) → ℝ} (hs : Summable (noiseMode z))
    (k : Idx P.d) : Memℓp (noiseVal z k) 2 := by
  have h := (hasSum_noiseMode_iff z hs.choose).1 hs.choose_spec k
  have : noiseVal z k = ⇑(WithLp.ofLp hs.choose k) := funext fun n => (h n).symm
  rw [this]; exact (WithLp.ofLp hs.choose k).2

/-- Conversely square-summable coefficient sequences give the element of `Hd` with these
coefficients, and it is the noise. -/
lemma noiseH_of_mem {z : (Idx P.d → ℝ → ℝ) → ℝ} (hz : ∀ k, Memℓp (noiseVal z k) 2) :
    noiseH z = WithLp.toLp 2 fun k => ofMem (noiseVal z k) (hz k) :=
  noiseH_eq_of_coord fun _ _ => rfl

/-- Off the event where the Fourier series converges, `noiseH` is `0` (Mathlib's `tsum`
convention; no case distinction in the definition). -/
lemma noiseH_of_not_mem {z : (Idx P.d → ℝ → ℝ) → ℝ} (hz : ¬ ∀ k, Memℓp (noiseVal z k) 2) :
    noiseH z = 0 :=
  tsum_eq_zero_of_not_summable fun hs => hz (memℓp_noiseVal_of_summable hs)

section block

variable {δ r : ℝ} {hr : SelfCons P δ r} {V : V0Data P δ r} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {w : ℕ → Idx P.d} {N : ℕ} {I : LinearInputsFor P δ r hr V} (A : Moments.AdjSmooth I)
  (sys : ParticleSystem P δ w N μ)

/-- The configuration path of the block starting at time `a`, rotated by `-ψ` (frame `ψ = 0`). -/
def xsh (a ψ : ℝ) (ω : Ω) : ℝ≥0 → Fin N → ℝ :=
  fun s => sys.φ ((a + (s : ℝ)).toNNReal) ω - fun _ => ψ

/-- The noise of the block starting at time `a` with phase `ψ`, in the frame `ψ = 0`, `Z_t ∈ Hd`,
from the scalar noise `Z_t(h)` of the shifted rotated path. -/
def frameNoiseA (a ψ : ℝ) (ω : Ω) (t : ℝ) : Hd P :=
  noiseH (fun h => Moments.Zpath A w h t.toNNReal (xsh sys a ψ ω))

/-- **The block noise** `Z_{n,t}` of [LP, `eq:noise_Znt`]: the noise of the block restarted at
time `a = T_{n-1}`, in the frame of the phase `ψ = ψ_{n-1}`, `Z_{n,t} = R_ψ Z^{(0)}_t`. -/
def blockNoiseA (a ψ : ℝ) (ω : Ω) (t : ℝ) : Hd P :=
  rotH P ψ (frameNoiseA A sys a ψ ω t)

lemma norm_blockNoiseA (a ψ : ℝ) (ω : Ω) (t : ℝ) :
    ‖blockNoiseA A sys a ψ ω t‖ = ‖frameNoiseA A sys a ψ ω t‖ :=
  norm_rotH (P := P) ψ _

end block

end Kuramoto
