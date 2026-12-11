module

public import KuramotoLean.Realisation
public import KuramotoLean.FourierBasis
public import KuramotoLean.BlockNoise
public import KuramotoLean.PathCont
public import KuramotoLean.RawScheme
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The mild equation in `Hd` (block D4)

Fourier test functions `cos(mθ) e_k`, `sin(mθ) e_k`; injectivity of `u ↦ (⟨u, funH h⟩)_h`.
-/

@[expose] public section

noncomputable section

namespace Kuramoto

open Set MeasureTheory Filter Topology Real
open scoped ComplexConjugate NNReal
open Weak

variable {P : Params}

/-! ## Duality against `funH` -/

section dual

variable {δ r : ℝ} {hr : SelfCons P δ r} (LA : LinearAt P δ r hr)

/-- `⟨e^{τL} u, h⟩ = ⟨u, e^{τL*} h⟩` for a smooth `h`, as real inner products at level `±1`. -/
lemma inner_T_funH (u : Hd P) {h : Idx P.d → ℝ → ℝ} (hh : SmoothPer P h) {τ : ℝ} (hτ : 0 ≤ τ) :
    inner ℝ (LA.I.T (-1) 0 τ u) (funH P 1 h hh) =
      inner ℝ u (funH P 1 (LA.adj.toAdjSmooth.adjFun h τ)
        (LA.adj.toAdjSmooth.smooth_adjFun hh τ)) := by
  have d := LA.I.dual 1 0 τ u (funH P 1 h hh) hτ
  rw [LA.adj.toAdjSmooth.funH_eq h hh 1 le_rfl τ hτ]
  have key : ∀ a b : Hd P, inner ℝ a b = (inner ℂ a b).re := inner_Hd_real_eq
  rw [key, key, ← inner_conj_symm, Complex.conj_re, d, ← inner_conj_symm u, Complex.conj_re]

/-- **Mild equation tested against smooth `h`, in the frame `ψ = 0`** (paper, lines 840–900):
from `Zpath_eq`, the duality of `T`, and the Hilbert dictionary of `D`, `R`, `W`. -/
theorem pairing_mild0 {w : ℕ → Idx P.d} {N : ℕ} (hpos : ∀ k, 0 < classCount P w N k)
    {x : ℝ≥0 → Fin N → ℝ} (hx : Continuous x) (y : ℝ → Hd P)
    (hy : ∀ s : ℝ, 0 ≤ s → ∀ f (hf : SmoothPer P f),
      4 * π * inner ℝ (y s) (funH P 1 f hf) = nuPair P w N (x s.toNNReal) (qvec P δ (2 * P.K * r)) f)
    (D : Hd P) (hD : ∀ f (hf : SmoothPer P f),
      4 * π * inner ℝ D (funH P 1 f hf) = Dpair P w N (qvec P δ (2 * P.K * r)) f)
    (R : Hd P → Hd P) (hR : ∀ s : ℝ, 0 ≤ s → ∀ f (hf : SmoothPer P f),
      4 * π * inner ℝ (R (y s)) (funH P 1 (fun k => _root_.deriv (f k)) (fun k => (hf k).deriv)) =
        Rpair P w N (x s.toNNReal) (qvec P δ (2 * P.K * r)) f)
    (W : ℝ → Hd P → Hd P) (hW : ∀ τ : ℝ, 0 < τ → ∀ u h (hh' : SmoothPer P h),
      inner ℝ (W τ u) (funH P 1 h hh') =
        -inner ℝ u (funH P 1 (fun k => _root_.deriv (LA.adj.toAdjSmooth.adjFun h τ k))
          (fun k => (LA.adj.toAdjSmooth.smooth_adjFun hh' τ k).deriv)))
    (t : ℝ≥0)
    (hi : IntervalIntegrable (fun s : ℝ => LA.I.T (-1) 0 ((t : ℝ) - s) D - W ((t : ℝ) - s) (R (y s)))
      volume 0 (t : ℝ))
    {h : Idx P.d → ℝ → ℝ} (hh : SmoothPer P h) :
    4 * π * inner ℝ (y t - LA.I.T (-1) 0 (t : ℝ) (y 0) -
        ∫ s in (0 : ℝ)..(t : ℝ), (LA.I.T (-1) 0 ((t : ℝ) - s) D - W ((t : ℝ) - s) (R (y s))))
      (funH P 1 h hh) = Moments.Zpath LA.adj.toAdjSmooth w h t x := by
  set A := LA.adj.toAdjSmooth with hA
  have hZ := Moments.Zpath_eq A hpos hr.momC_qvec hh hx t
  have ht0 : (0 : ℝ) ≤ t := t.2
  have e1 : nuPair P w N (x t) (qvec P δ (2 * P.K * r)) h = 4 * π * inner ℝ (y t) (funH P 1 h hh) := by
    have := hy t ht0 h hh
    rw [Real.toNNReal_coe] at this
    exact this.symm
  have e2 : nuPair P w N (x 0) (qvec P δ (2 * P.K * r)) (A.Fadj h t 0) =
      4 * π * inner ℝ (LA.I.T (-1) 0 (t : ℝ) (y 0)) (funH P 1 h hh) := by
    have hF : A.Fadj h t 0 = A.adjFun h t := by funext k θ; simp [Moments.AdjSmooth.Fadj]
    rw [hF, inner_T_funH LA (y 0) hh ht0]
    have := hy 0 le_rfl _ (A.smoothPer_adjFun hh t)
    simp at this; exact this.symm
  have hint : ∀ᵐ s : ℝ ∂volume, s ∈ Set.uIoc (0 : ℝ) t →
      Dpair P w N (qvec P δ (2 * P.K * r)) (A.Fadj h t s) +
        Rpair P w N (x s.toNNReal) (qvec P δ (2 * P.K * r)) (A.Fadj h t s) =
      4 * π * inner ℝ (LA.I.T (-1) 0 ((t : ℝ) - s) D - W ((t : ℝ) - s) (R (y s))) (funH P 1 h hh) := by
    have hne : ∀ᵐ s : ℝ ∂volume, s ≠ (t : ℝ) := by
      rw [ae_iff]; simpa using measure_singleton (μ := volume) (t : ℝ)
    filter_upwards [hne] with s hs hmem
    rw [Set.uIoc_of_le ht0] at hmem
    have hs0 : 0 ≤ s := hmem.1.le
    have hst : 0 < (t : ℝ) - s := sub_pos.2 (lt_of_le_of_ne hmem.2 hs)
    have hsm := A.smoothPer_adjFun hh ((t : ℝ) - s)
    have hFs : A.Fadj h t s = A.adjFun h ((t : ℝ) - s) := rfl
    rw [hFs, ← hD _ hsm, ← hR s hs0 _ hsm, inner_sub_left, inner_T_funH LA D hh hst.le,
      hW _ hst _ _ hh]
    ring
  have hint2 : ∫ s in (0 : ℝ)..(t : ℝ), (Dpair P w N (qvec P δ (2 * P.K * r)) (A.Fadj h t s) +
        Rpair P w N (x s.toNNReal) (qvec P δ (2 * P.K * r)) (A.Fadj h t s)) =
      4 * π * inner ℝ (∫ s in (0 : ℝ)..(t : ℝ),
        (LA.I.T (-1) 0 ((t : ℝ) - s) D - W ((t : ℝ) - s) (R (y s)))) (funH P 1 h hh) := by
    rw [intervalIntegral.integral_congr_ae hint]
    rw [intervalIntegral.integral_const_mul]
    congr 1
    have := (innerSL ℝ (funH P 1 h hh)).intervalIntegral_comp_comm hi
    have e : ∀ v : Hd P, inner ℝ v (funH P 1 h hh) = innerSL ℝ (funH P 1 h hh) v := fun v => by
      rw [innerSL_apply_apply, real_inner_comm]
    simp_rw [e]
    exact this
  rw [hZ, hint2, e1, e2, inner_sub_left, inner_sub_left]
  ring


end dual

/-! ## The `H^{-1}`-valued noise from the scalar noise -/

section noise



lemma coeff_eq_noiseCoeff {z : (Idx P.d → ℝ → ℝ) → ℝ} {u : Hd P}
    (hC : ∀ k n, 4 * π * inner ℝ u (funH P 1 (tC k n) (smoothPer_tC k n)) = z (tC k n))
    (hS : ∀ k n, 4 * π * inner ℝ u (funH P 1 (tS k n) (smoothPer_tS k n)) = z (tS k n)) (k : Idx P.d) (n : ℕ) :
    Hd.coeff P (-1) u k n = noiseCoeff z k n := by
  have hl := P.lam_pos k
  have h1 := hC k n
  have h2 := hS k n
  rw [inner_funH_tC] at h1
  rw [inner_funH_tS] at h2
  have hπ := Real.pi_pos
  unfold noiseCoeff
  rw [eq_div_iff (by exact_mod_cast (by positivity : (2 * π * P.lam k : ℝ) ≠ 0))]
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.sub_im]
    rw [← h1]; ring
  · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.sub_im]
    rw [← h2]; ring

/-- **Identification of the Fourier-defined noise**: if `u ∈ Hd` represents the scalar noise on the
basic test functions, then `noiseH z = u` (in particular the coefficient series is summable). -/
theorem noiseH_eq {z : (Idx P.d → ℝ → ℝ) → ℝ} {u : Hd P}
    (hC : ∀ k n, 4 * π * inner ℝ u (funH P 1 (tC k n) (smoothPer_tC k n)) = z (tC k n))
    (hS : ∀ k n, 4 * π * inner ℝ u (funH P 1 (tS k n) (smoothPer_tS k n)) = z (tS k n)) : noiseH z = u := by
  have hval : ∀ k n, noiseVal z k n = WithLp.ofLp u k n := by
    intro k n
    have hc := coeff_eq_noiseCoeff hC hS k n
    unfold Hd.coeff Kuramoto.coeff at hc
    have hl : (Real.sqrt (P.lam k) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (P.lam_pos k)).ne'
    have hf : (freq n : ℝ) ≠ 0 := (freq_pos n).ne'
    have hl' : ((Real.sqrt (P.lam k) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hl
    have hf' : ((freq n : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hf
    unfold noiseVal
    rw [← hc]
    simp only [neg_neg, Real.rpow_one]
    push_cast
    field_simp
  exact noiseH_eq_of_coord fun k n => (hval k n).symm

/-- **`⟨Z_t, funH h⟩_ℝ = (4π)⁻¹ Z_t(h)`** for smooth `h`, on the event where `Z_t(·)` is represented
by an element of `Hd` (equivalently where the coefficient series is summable). -/
theorem inner_noiseH {z : (Idx P.d → ℝ → ℝ) → ℝ} {u : Hd P}
    (hu : ∀ h (hh : SmoothPer P h), 4 * π * inner ℝ u (funH P 1 h hh) = z h)
    {h : Idx P.d → ℝ → ℝ} (hh : SmoothPer P h) : 4 * π * inner ℝ (noiseH z) (funH P 1 h hh) = z h := by
  rw [noiseH_eq (fun k n => hu _ (smoothPer_tC k n)) (fun k n => hu _ (smoothPer_tS k n))]
  exact hu h hh

/-- **Parseval for the noise** ([LP, §4]; `inner_funH_funH`/`inner_noiseH`): if the scalar noise
`z = Z_t(·)` is represented by an element of `Hd` (the pathwise mild equation, `pairing_mild0`) and
`funH P 1 (h_l)` is a Hilbert basis of `Hd` (real orthonormal with dense span), then
`∑_l z(h_l)² = (4π)² ‖Z_t‖²`: the `Zvec` coordinate sum is `4π` times the `H^{-1}` norm. -/
theorem hasSum_sq_noiseH {ι : Type*} {h : ι → Idx P.d → ℝ → ℝ} {hh : ∀ l, SmoothPer P (h l)}
    (hon : Orthonormal ℝ (fun l => funH P 1 (h l) (hh l)))
    (htot : ⊤ ≤ (Submodule.span ℝ (Set.range fun l => funH P 1 (h l) (hh l))).topologicalClosure)
    {z : (Idx P.d → ℝ → ℝ) → ℝ}
    (hrep : ∃ E : Hd P, ∀ f (hf : SmoothPer P f), 4 * π * inner ℝ E (funH P 1 f hf) = z f) :
    HasSum (fun l => z (h l) ^ 2) ((4 * π) ^ 2 * ‖noiseH z‖ ^ 2) := by
  obtain ⟨E, hE⟩ := hrep
  have hz : noiseH z = E := noiseH_eq (fun k n => hE _ (smoothPer_tC k n))
    (fun k n => hE _ (smoothPer_tS k n))
  rw [hz]
  let b : HilbertBasis ι ℝ (Hd P) := HilbertBasis.mk hon htot
  have h1 := (b.hasSum_inner_mul_inner E E).mul_left ((4 * π) ^ 2)
  rw [real_inner_self_eq_norm_sq] at h1
  convert h1 using 1
  ext l
  have hb : (b l) = funH P 1 (h l) (hh l) := by simp [b]
  rw [hb, ← hE (h l) (hh l), real_inner_comm (funH P 1 (h l) (hh l)) E]
  ring

/-- **The Parseval identity in the form used for the event of `prop41_Z`**: on the event where `Z_t`
is represented, `‖Z_t‖ > b ≥ 0` forces the partial sums `∑_{l<k} Z_t(h_l)²` of the `Zvec`
coordinates to exceed `b²`. -/
theorem lt_iSup_sq_noiseH {h : ℕ → Idx P.d → ℝ → ℝ} {hh : ∀ l, SmoothPer P (h l)}
    (hon : Orthonormal ℝ (fun l => funH P 1 (h l) (hh l)))
    (htot : ⊤ ≤ (Submodule.span ℝ (Set.range fun l => funH P 1 (h l) (hh l))).topologicalClosure)
    {z : (Idx P.d → ℝ → ℝ) → ℝ}
    (hrep : ∃ E : Hd P, ∀ f (hf : SmoothPer P f), 4 * π * inner ℝ E (funH P 1 f hf) = z f)
    {b : ℝ} (hb : 0 ≤ b) (hlt : b < ‖noiseH z‖) :
    ENNReal.ofReal (b ^ 2) <
      ⨆ k : ℕ, ENNReal.ofReal (∑ l ∈ Finset.range k, z (h l) ^ 2) := by
  have hs := hasSum_sq_noiseH hon htot hrep
  have hpi : 1 ≤ 4 * π := by linarith [Real.pi_gt_three]
  have hbn : b ^ 2 < ‖noiseH z‖ ^ 2 := by gcongr
  have hbn2 : b ^ 2 < (4 * π) ^ 2 * ‖noiseH z‖ ^ 2 := by
    nlinarith [sq_nonneg ‖noiseH z‖, sq_nonneg (4 * π - 1)]
  have ht := hs.tendsto_sum_nat
  obtain ⟨k, hk⟩ := (ht.eventually (lt_mem_nhds hbn2)).exists
  exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt (sq_nonneg b) hk)).2 hk)
    (le_iSup (fun k : ℕ => ENNReal.ofReal (∑ l ∈ Finset.range k, z (h l) ^ 2)) k)

end noise

/-! ## The frame `ψ = 0`: dictionary and mild equation -/

section frame

variable {δ r : ℝ} {hr : SelfCons P δ r} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  (LA : LinearAt P δ r hr) {w : ℕ → Idx P.d} {N : ℕ} (sys : ParticleSystem P δ w N μ)

/-- `ν` of the block in the frame `ψ = 0`: `R_{-ψ}(μ_{a+s} - q_ψ)`. -/
def ysh (a ψ : ℝ) (ω : Ω) : ℝ → Hd P :=
  fun s => rotH P (-ψ) (muN sys (a + s) ω - rotH P ψ LA.Q.q0)

/-- The noise of the block in the frame `ψ = 0`, `Z_t ∈ Hd`, from the scalar noise `Z_t(h)`
(`BlockNoise.frameNoiseA`). -/
def frameNoise (a ψ : ℝ) (ω : Ω) (t : ℝ) : Hd P :=
  frameNoiseA LA.adj.toAdjSmooth sys a ψ ω t

/-! ### The kernel `W0` of the paper, constructed from the adjoint regularity (B.11) -/

section W0

variable {δ r : ℝ} {hr : SelfCons P δ r} (LA : LinearAt P δ r hr)

lemma exists_adjB (τ : ℝ) (hτ : 0 < τ) (v : Hd P) :
    ∃ b : Hd P, inclH P (1 + 2 * (1 / 2 : ℝ)) 1 (by norm_num) b = LA.I.Tadj 1 0 τ v ∧
      ‖b‖ ≤ LA.I.Cadj (1 / 2) 0 * (1 + τ ^ (-(1 / 2 : ℝ))) * ‖v‖ := by
  obtain ⟨b, hb, hn⟩ := LA.I.adj_reg (1 / 2) (by norm_num) (by norm_num) 0 le_rfl
    LA.I.γadj_pos 0 τ v hτ
  exact ⟨b, hb, by simpa using hn⟩

/-- A level-`2` preimage of `e^{τL*} v` (unique by injectivity of `inclH`). -/
def adjB (τ : ℝ) (v : Hd P) : Hd P :=
  if hτ : 0 < τ then Classical.choose (exists_adjB LA τ hτ v) else 0

lemma adjB_spec {τ : ℝ} (hτ : 0 < τ) (v : Hd P) :
    inclH P (1 + 2 * (1 / 2 : ℝ)) 1 (by norm_num) (adjB LA τ v) = LA.I.Tadj 1 0 τ v ∧
      ‖adjB LA τ v‖ ≤ LA.I.Cadj (1 / 2) 0 * (1 + τ ^ (-(1 / 2 : ℝ))) * ‖v‖ := by
  unfold adjB; rw [dif_pos hτ]; exact Classical.choose_spec (exists_adjB LA τ hτ v)

lemma adjB_add {τ : ℝ} (hτ : 0 < τ) (v v' : Hd P) :
    adjB LA τ (v + v') = adjB LA τ v + adjB LA τ v' := by
  apply Moments.inclH_injective (P := P) (s := 1 + 2 * (1 / 2 : ℝ)) (t := 1) (by norm_num)
  rw [map_add, (adjB_spec LA hτ _).1, (adjB_spec LA hτ _).1, (adjB_spec LA hτ _).1, map_add]

lemma adjB_smul {τ : ℝ} (hτ : 0 < τ) (c : ℝ) (v : Hd P) :
    adjB LA τ (c • v) = c • adjB LA τ v := by
  apply Moments.inclH_injective (P := P) (s := 1 + 2 * (1 / 2 : ℝ)) (t := 1) (by norm_num)
  rw [ContinuousLinearMap.map_smul_of_tower, (adjB_spec LA hτ _).1, (adjB_spec LA hτ _).1, map_smul]

/-- The operator `v ↦ ∂_θ e^{τL*} v` (level `1 → 1`), for `τ > 0`. -/
def Dclm (τ : ℝ) (hτ : 0 < τ) : Hd P →L[ℝ] Hd P :=
  LinearMap.mkContinuous
    { toFun := fun v => mapH P Kuramoto.deriv (adjB LA τ v)
      map_add' := fun v v' => by rw [adjB_add LA hτ, map_add]
      map_smul' := fun c v => by
        simp only [adjB_smul LA hτ, RingHom.id_apply]
        rw [ContinuousLinearMap.map_smul_of_tower] }
    (LA.I.Cadj (1 / 2) 0 * (1 + τ ^ (-(1 / 2 : ℝ)))) (fun v => by
      show ‖mapH P Kuramoto.deriv (adjB LA τ v)‖ ≤ _
      refine (Nonlin.norm_mapH_le P _ 1 zero_le_one (fun x => by rw [Kuramoto.norm_deriv, one_mul])
        _).trans ?_
      rw [one_mul]
      exact (adjB_spec LA hτ v).2)

/-- **The kernel `W0(τ)`**: `W0(τ) u = -(∂_θ e^{τL*})^† u`, i.e. the Riesz representative of
`h ↦ -⟨u, ∂_θ e^{τL*} h⟩`. -/
def mildW0 (τ : ℝ) (u : Hd P) : Hd P :=
  if hτ : 0 < τ then -(ContinuousLinearMap.adjoint (Dclm LA τ hτ)) u else 0

lemma norm_mildW0_le {τ : ℝ} (hτ : 0 < τ) (u : Hd P) :
    ‖mildW0 LA τ u‖ ≤ LA.I.Cadj (1 / 2) 0 * (1 + τ ^ (-(1 / 2 : ℝ))) * ‖u‖ := by
  unfold mildW0; rw [dif_pos hτ, norm_neg]
  refine ((ContinuousLinearMap.adjoint (Dclm LA τ hτ)).le_opNorm u).trans ?_
  rw [LinearIsometryEquiv.norm_map]
  exact mul_le_mul_of_nonneg_right (LinearMap.mkContinuous_norm_le _ (by
    have := LA.I.Cadj_pos (1 / 2) 0
    have : 0 ≤ τ ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hτ.le _
    positivity) _) (norm_nonneg _)

lemma Dclm_funH {τ : ℝ} (hτ : 0 < τ) {h : Idx P.d → ℝ → ℝ} (hh : SmoothPer P h) :
    Dclm LA τ hτ (funH P 1 h hh) =
      funH P 1 (fun k => _root_.deriv (LA.adj.toAdjSmooth.adjFun h τ k))
        (fun k => (LA.adj.toAdjSmooth.smooth_adjFun hh τ k).deriv) := by
  set A := LA.adj.toAdjSmooth
  have hs := A.smooth_adjFun hh τ
  have e : adjB LA τ (funH P 1 h hh) = funH P (1 + 2 * (1 / 2 : ℝ)) (A.adjFun h τ) hs := by
    apply Moments.inclH_injective (P := P) (s := 1 + 2 * (1 / 2 : ℝ)) (t := 1) (by norm_num)
    rw [(adjB_spec LA hτ _).1, funH_incl hs, A.funH_eq h hh 1 le_rfl τ hτ.le]
  show mapH P Kuramoto.deriv (adjB LA τ (funH P 1 h hh)) = _
  rw [e, ← funH_deriv hs]
  rw [show (1 + 2 * (1 / 2 : ℝ)) - 1 = 1 by norm_num]

/-- `D_τ = ∂_θ e^{τL*}` as an operator for every real `τ` (zero for `τ ≤ 0`). -/
def Dfun (τ : ℝ) : Hd P →L[ℝ] Hd P := if hτ : 0 < τ then Dclm LA τ hτ else 0

lemma Dfun_apply {τ : ℝ} (hτ : 0 < τ) (v : Hd P) :
    Dfun LA τ v = mapH P Kuramoto.deriv (adjB LA τ v) := by
  unfold Dfun; rw [dif_pos hτ]; rfl

/-- `W0(τ)` as a continuous linear map. -/
def Wclm (τ : ℝ) : Hd P →L[ℝ] Hd P := -(ContinuousLinearMap.adjoint (Dfun LA τ))

lemma mildW0_eq (τ : ℝ) (u : Hd P) : mildW0 LA τ u = Wclm LA τ u := by
  unfold mildW0 Wclm Dfun
  by_cases hτ : 0 < τ
  · rw [dif_pos hτ, dif_pos hτ]; rfl
  · rw [dif_neg hτ, dif_neg hτ]; simp

lemma inclH_congr_level {s s' : ℝ} (e : s = s') (t : ℝ) (h : t ≤ s) (h' : t ≤ s') (x : Hd P) :
    inclH P s t h x = inclH P s' t h' x := by subst e; rfl

/-- The increment constant. -/
def Cinc : ℝ := LA.I.Cadj2 (1 / 2) (1 / 2) *
  (1 + ‖LA.I.prof.P0adj (1 + 2 * (1 / 2 : ℝ) + 2 * (1 / 2)) 0‖) * LA.I.Cadj 1 0

lemma Cinc_nonneg : 0 ≤ Cinc LA := by
  unfold Cinc
  have := LA.I.Cadj2_pos (1 / 2) (1 / 2)
  have := LA.I.Cadj_pos 1 0
  positivity

lemma adjB_incr {τ ρ : ℝ} (hτ : 0 < τ) (hρ : 0 < ρ) (v : Hd P) :
    ‖adjB LA (τ + ρ) v - adjB LA τ v‖ ≤
      Cinc LA * ρ ^ (1 / 2 : ℝ) * (1 + τ ^ (-(1 : ℝ))) * ‖v‖ := by
  obtain ⟨b3, hb3, hn3⟩ := LA.I.adj_reg 1 zero_le_one le_rfl 0 le_rfl LA.I.γadj_pos 0 τ v hτ
  obtain ⟨b2, hb2, hn2⟩ := LA.I.adj_incr (1 / 2) (1 / 2) (by norm_num) (by norm_num)
    (by norm_num) 0 ρ b3 hρ
  have hincl : inclH P (1 + 2 * (1 / 2 : ℝ) + 2 * (1 / 2)) 1 (by norm_num) b3 =
      LA.I.Tadj 1 0 τ v := by
    rw [← hb3]
    exact inclH_congr_level (by norm_num) 1 _ _ b3
  have hsub : adjB LA (τ + ρ) v - adjB LA τ v = b2 := by
    apply Moments.inclH_injective (P := P) (s := 1 + 2 * (1 / 2 : ℝ)) (t := 1) (by norm_num)
    rw [map_sub, (adjB_spec LA (by linarith) _).1, (adjB_spec LA hτ _).1, hb2, hincl,
      show τ + ρ = ρ + τ by ring, LA.I.Tadj_add 1 0 ρ τ hρ.le hτ.le]
    rfl
  rw [hsub]
  have hP : ‖b3 - LA.I.prof.P0adj (1 + 2 * (1 / 2 : ℝ) + 2 * (1 / 2)) 0 b3‖ ≤
      (1 + ‖LA.I.prof.P0adj (1 + 2 * (1 / 2 : ℝ) + 2 * (1 / 2)) 0‖) * ‖b3‖ := by
    refine (norm_sub_le _ _).trans ?_
    have := (LA.I.prof.P0adj (1 + 2 * (1 / 2 : ℝ) + 2 * (1 / 2)) 0).le_opNorm b3
    nlinarith
  have hn3' : ‖b3‖ ≤ LA.I.Cadj 1 0 * (1 + τ ^ (-(1 : ℝ))) * ‖v‖ := by simpa using hn3
  have h2 := hn2.trans (mul_le_mul_of_nonneg_left hP (by
    have := LA.I.Cadj2_pos (1 / 2) (1 / 2)
    positivity))
  refine h2.trans ?_
  unfold Cinc
  have hc2 := LA.I.Cadj2_pos (1 / 2) (1 / 2)
  have hρ' : 0 ≤ ρ ^ (1 / 2 : ℝ) := Real.rpow_nonneg hρ.le _
  calc LA.I.Cadj2 (1 / 2) (1 / 2) * ρ ^ (1 / 2 : ℝ) *
        ((1 + ‖LA.I.prof.P0adj (1 + 2 * (1 / 2 : ℝ) + 2 * (1 / 2)) 0‖) * ‖b3‖)
      ≤ LA.I.Cadj2 (1 / 2) (1 / 2) * ρ ^ (1 / 2 : ℝ) *
        ((1 + ‖LA.I.prof.P0adj (1 + 2 * (1 / 2 : ℝ) + 2 * (1 / 2)) 0‖) *
          (LA.I.Cadj 1 0 * (1 + τ ^ (-(1 : ℝ))) * ‖v‖)) := by
        gcongr
    _ = _ := by ring

lemma norm_Dfun_sub_le {τ ρ : ℝ} (hτ : 0 < τ) (hρ : 0 < ρ) :
    ‖Dfun LA (τ + ρ) - Dfun LA τ‖ ≤ Cinc LA * ρ ^ (1 / 2 : ℝ) * (1 + τ ^ (-(1 : ℝ))) := by
  have hρ' : 0 ≤ ρ ^ (1 / 2 : ℝ) := Real.rpow_nonneg hρ.le _
  have hτ' : 0 ≤ τ ^ (-(1 : ℝ)) := Real.rpow_nonneg hτ.le _
  refine ContinuousLinearMap.opNorm_le_bound _ (by have := Cinc_nonneg LA; positivity) fun v => ?_
  rw [ContinuousLinearMap.sub_apply, Dfun_apply LA (by linarith), Dfun_apply LA hτ, ← map_sub]
  exact (Nonlin.norm_mapH_le P _ 1 zero_le_one (fun x => by rw [Kuramoto.norm_deriv, one_mul])
    _).trans (by rw [one_mul]; exact adjB_incr LA hτ hρ v)

lemma continuousAt_Dfun {τ0 : ℝ} (h0 : 0 < τ0) : ContinuousAt (Dfun LA) τ0 := by
  set g : ℝ → ℝ := fun τ => Cinc LA * |τ - τ0| ^ (1 / 2 : ℝ) * (1 + 2 * τ0 ^ (-(1 : ℝ))) with hg
  have hτ0 : 0 ≤ τ0 ^ (-(1 : ℝ)) := Real.rpow_nonneg h0.le _
  have hgc : Continuous g := by
    have : Continuous fun τ : ℝ => |τ - τ0| ^ (1 / 2 : ℝ) :=
      (continuous_abs.comp (continuous_id.sub continuous_const)).rpow_const
        (fun _ => Or.inr (by norm_num))
    exact (continuous_const.mul this).mul continuous_const
  have hg0 : g τ0 = 0 := by simp [hg]
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ (by
    have := hgc.tendsto τ0
    rwa [hg0] at this)
  filter_upwards [Ioo_mem_nhds (show τ0 / 2 < τ0 by linarith) (show τ0 < 2 * τ0 by linarith)] with τ hτ
  have hτpos : 0 < τ := by linarith [hτ.1]
  have hinv : τ ^ (-(1 : ℝ)) ≤ 2 * τ0 ^ (-(1 : ℝ)) := by
    rw [Real.rpow_neg_one, Real.rpow_neg_one]
    have := inv_anti₀ (by positivity : 0 < τ0 / 2) hτ.1.le
    calc τ⁻¹ ≤ (τ0 / 2)⁻¹ := this
      _ = 2 * τ0⁻¹ := by field_simp
  rcases lt_trichotomy τ τ0 with hlt | heq | hgt
  · have := norm_Dfun_sub_le LA hτpos (sub_pos.2 hlt)
    rw [show τ + (τ0 - τ) = τ0 by ring] at this
    simp only [hg]
    rw [norm_sub_rev, abs_of_neg (sub_neg.2 hlt), neg_sub]
    refine this.trans ?_
    have hρ : 0 ≤ (τ0 - τ) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by linarith) _
    have := Cinc_nonneg LA
    gcongr
  · rw [heq, sub_self, norm_zero, hg0]
  · have := norm_Dfun_sub_le LA h0 (sub_pos.2 hgt)
    rw [show τ0 + (τ - τ0) = τ by ring] at this
    simp only [hg]
    rw [abs_of_pos (sub_pos.2 hgt)]
    refine this.trans ?_
    have hρ : 0 ≤ (τ - τ0) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by linarith) _
    have := Cinc_nonneg LA
    gcongr
    linarith

lemma continuousAt_Wclm {τ0 : ℝ} (h0 : 0 < τ0) : ContinuousAt (Wclm LA) τ0 := by
  unfold Wclm
  exact (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := Hd P) (F := Hd P)).continuous.continuousAt.comp
    (continuousAt_Dfun LA h0) |>.neg

/-- **Bochner integrability of the `W`-term**, from continuity and the bound (B.11). -/
theorem intInt_mildW0 {g : ℝ → Hd P} (hg : Continuous g) {m : ℝ} (hm : 0 ≤ m) :
    IntervalIntegrable (fun s : ℝ => mildW0 LA (m - s) (g s)) volume 0 m := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hg.continuousOn (s := Set.Icc 0 m))
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨le_rfl, hm⟩)
  have hA := LA.I.Cadj_pos (1 / 2) 0
  have hrp : IntervalIntegrable (fun s : ℝ => (m - s) ^ (-(1 / 2 : ℝ))) volume 0 m := by
    have := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := m)
      (r := -(1 / 2 : ℝ)) (by norm_num)).comp_sub_left m
    simpa using this.symm
  have hbnd : IntervalIntegrable
      (fun s : ℝ => LA.I.Cadj (1 / 2) 0 * (1 + (m - s) ^ (-(1 / 2 : ℝ))) * C) volume 0 m :=
    ((intervalIntegrable_const.add hrp).const_mul _).mul_const _
  refine hbnd.mono_fun' ?_ ?_
  · rw [Set.uIoc_of_le hm, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
    intro s hs
    have h1 : ContinuousAt (fun s : ℝ => Wclm LA (m - s)) s :=
      (continuousAt_Wclm LA (sub_pos.2 hs.2)).comp (continuousAt_const.sub continuousAt_id)
    have := (h1.clm_apply hg.continuousAt).continuousWithinAt (s := Set.Ioo 0 m)
    simpa only [mildW0_eq] using this
  · rw [Set.uIoc_of_le hm]
    refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun s hs => ?_)
    have hgs := hC s ⟨hs.1.le, hs.2⟩
    have hrp0 : 0 ≤ (m - s) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (by linarith [hs.2]) _
    rcases hs.2.lt_or_eq with hlt | heq
    · refine (norm_mildW0_le LA (sub_pos.2 hlt) _).trans ?_
      exact mul_le_mul_of_nonneg_left hgs (by positivity)
    · have : mildW0 LA (m - s) (g s) = 0 := by
        unfold mildW0; rw [dif_neg (not_lt.2 (by linarith [heq]))]
      simp only [this, norm_zero]
      positivity

end W0

/-- **`hD`**: `4π ⟨D_N, funH f⟩ = ⟨D_N, f⟩_d` (`Weak.Dpair`), from Parseval and integration by parts. -/
theorem DN_pair (δ x : ℝ) {f : Idx P.d → ℝ → ℝ} (hf : SmoothPer P f) :
    4 * π * inner ℝ (Nonlin.DN P w N δ x 0) (funH P 1 f hf) =
      Weak.Dpair P w N (qvec P δ x) f := by
  have e0 : rotv P 0 (qvec P δ x) = qvec P δ x := by funext k t; simp [rotv]
  unfold Nonlin.DN
  rw [Nonlin.inner_DNof]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  unfold Weak.qK
  refine intervalIntegral.integral_congr fun θ _ => ?_
  simp only [e0, Nonlin.Jw, Weak.Aq, Nonlin.epsW]
  ring

lemma rotH_cancel (ψ : ℝ) (v : Hd P) : rotH P (-ψ) (rotH P ψ v) = v := by
  have := rotH_add P (-ψ) ψ
  rw [neg_add_cancel, rotH_zero] at this
  exact (congrArg (fun L => L v) this).symm

lemma rotH_cancel' (ψ : ℝ) (v : Hd P) : rotH P ψ (rotH P (-ψ) v) = v := by
  simpa using rotH_cancel (-ψ) v


lemma integral_circFun_empirical (φ : Fin N → ℝ) (k : Idx P.d) {g : ℝ → ℝ} (hg : SPer g) :
    ∫ x, circFun hg x ∂(empirical P w N φ k) = muK P w N φ k g := by
  unfold empirical muK
  rw [integral_smul_measure, integral_finsetSum_measure]
  · simp only [integral_dirac, circFun_coe, cls]
    rw [ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]
  · intro j _
    exact (continuous_circFun hg).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma muK_sub_const (y : Fin N → ℝ) (k : Idx P.d) (hk : 0 < classCount P w N k) (g : ℝ → ℝ)
    (c : ℝ) : muK P w N y k (fun t => g t - c) = muK P w N y k g - c := by
  unfold muK
  rw [Finset.sum_sub_distrib, Finset.sum_const, cls, card_filter_fin_eq_classCount, nsmul_eq_mul]
  have : (classCount P w N k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  field_simp


lemma fc_sub_const {u : ℝ → ℝ} (hu : SPer u) (c : ℝ) (m : ℤ) (hm : m ≠ 0) :
    fc (fun θ => u θ - c) m = fc u m := by
  have h := fc_sub hu.cont (continuous_const : Continuous fun _ : ℝ => c) m
  have h1 : fc (fun _ : ℝ => c) m = 0 := by
    have := fc_const_mul c (fun _ => (1:ℝ)) m
    simp only [mul_one] at this
    rw [this, Nonlin.fc_const_one]; simp [hm]
  rw [h, h1, sub_zero]

lemma funH_sub_const {u : Idx P.d → ℝ → ℝ} (hu : SmoothPer P u) (c : Idx P.d → ℝ) (s : ℝ) :
    funH P s (fun k θ => u k θ - c k) (fun k => (hu k).sub (SPer.const _)) = funH P s u hu := by
  ext k n
  rw [funH_apply (fun k => (hu k).sub (SPer.const _)), funH_apply hu,
    fc_sub_const (hu k) (c k) _ (by omega)]


/-- mean-zero part of a smooth periodic vector -/
def meanZero (f : Idx P.d → ℝ → ℝ) : Idx P.d → ℝ → ℝ :=
  fun k θ => f k θ - (2 * π)⁻¹ * ∫ t in (0 : ℝ)..(2 * π), f k t

lemma meanZero_smooth {f : Idx P.d → ℝ → ℝ} (hf : SmoothPer P f) : SmoothPer P (meanZero f) :=
  fun k => (hf k).sub (SPer.const _)

lemma meanZero_integral {f : Idx P.d → ℝ → ℝ} (hf : SmoothPer P f) (k : Idx P.d) :
    ∫ θ in (0 : ℝ)..(2 * π), meanZero f k θ = 0 := by
  unfold meanZero
  rw [intervalIntegral.integral_sub ((hf k).cont.intervalIntegrable _ _)
    intervalIntegrable_const, intervalIntegral.integral_const]
  simp only [sub_zero, smul_eq_mul]
  field_simp
  ring

lemma funH_meanZero {f : Idx P.d → ℝ → ℝ} (hf : SmoothPer P f) (s : ℝ) :
    funH P s (meanZero f) (meanZero_smooth hf) = funH P s f hf :=
  funH_sub_const hf _ s

lemma real_inner_rotH (ψ : ℝ) (x y : Hd P) :
    inner ℝ (rotH P (-ψ) x) y = inner ℝ x (rotH P ψ y) := by
  have h := LinearIsometry.inner_map_map
    (⟨((rotH P ψ).restrictScalars ℝ).toLinearMap, norm_rotH P ψ⟩ : Hd P →ₗᵢ[ℝ] Hd P)
    (rotH P (-ψ) x) y
  refine h.symm.trans ?_
  show inner ℝ (rotH P ψ (rotH P (-ψ) x)) (rotH P ψ y) = _
  rw [rotH_cancel']


lemma integral_rot_zero {f : ℝ → ℝ} (hf : SPer f) (ψ : ℝ)
    (h : ∫ θ in (0 : ℝ)..(2 * π), f θ = 0) :
    ∫ θ in (0 : ℝ)..(2 * π), f (θ - ψ) = 0 := by
  rw [intervalIntegral.integral_comp_sub_right (fun t => f t) ψ, zero_sub, sub_eq_add_neg,
    add_comm (2 * π) (-ψ), hf.per.intervalIntegral_add_eq (-ψ) 0, zero_add]
  exact h

lemma real_inner_rot_rot (ψ : ℝ) (x y : Hd P) :
    inner ℝ (rotH P ψ x) (rotH P ψ y) = inner ℝ x y :=
  LinearIsometry.inner_map_map
    (⟨((rotH P ψ).restrictScalars ℝ).toLinearMap, norm_rotH P ψ⟩ : Hd P →ₗᵢ[ℝ] Hd P) x y

lemma nuPair_meanZero (hpos : ∀ k, 0 < classCount P w N k) (y : Fin N → ℝ) (δ x : ℝ)
    {f : Idx P.d → ℝ → ℝ} (hf : SmoothPer P f) :
    nuPair P w N y (qvec P δ x) f = nuPair P w N y (qvec P δ x) (meanZero f) := by
  unfold nuPair
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  unfold nuK meanZero qK
  rw [show (fun t => f k t - (2 * π)⁻¹ * ∫ t in (0 : ℝ)..(2 * π), f k t) =
    fun t => f k t - (2 * π)⁻¹ * ∫ t in (0 : ℝ)..(2 * π), f k t from rfl,
    muK_sub_const y k (hpos k)]
  have hq : Continuous (qvec P δ x k) := (smoothPer_qvec δ x k).cont
  have h1 : ∫ θ in (0 : ℝ)..(2 * π), qvec P δ x k θ * (f k θ - (2 * π)⁻¹ * ∫ t in (0 : ℝ)..(2 * π), f k t) =
      (∫ θ in (0 : ℝ)..(2 * π), qvec P δ x k θ * f k θ) -
        (2 * π)⁻¹ * (∫ t in (0 : ℝ)..(2 * π), f k t) := by
    simp_rw [mul_sub]
    have i1 : IntervalIntegrable (fun θ => qvec P δ x k θ * f k θ) volume 0 (2 * π) :=
      (hq.mul (hf k).cont).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun θ => qvec P δ x k θ *
        ((2 * π)⁻¹ * ∫ t in (0 : ℝ)..(2 * π), f k t)) volume 0 (2 * π) :=
      (hq.mul continuous_const).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_mul_const]
    have : ∫ θ in (0 : ℝ)..(2 * π), qvec P δ x k θ = 1 := q_integral δ _ x
    rw [this]; ring
  rw [h1]; ring


theorem nu_pair_eq (hpos : ∀ k, 0 < classCount P w N k) (ω : Ω) (a ψ s : ℝ) (hs : 0 ≤ s)
    {f : Idx P.d → ℝ → ℝ} (hf : SmoothPer P f) :
    4 * π * inner ℝ (ysh LA sys a ψ ω s) (funH P 1 f hf) =
      Weak.nuPair P w N (xsh sys a ψ ω s.toNNReal) (qvec P δ (2 * P.K * r)) f := by
  have hf0 := meanZero_smooth hf
  have hm0 := meanZero_integral hf
  have hf0k : ∀ k, SPer (meanZero f k) := hf0
  rw [nuPair_meanZero hpos _ δ _ hf, ← funH_meanZero hf 1]
  set f0 := meanZero f with hf0def
  set q := qvec P δ (2 * P.K * r) with hqdef
  have hq : SmoothPer P q := smoothPer_qvec δ _
  -- split the inner product
  have e1 : inner ℝ (ysh LA sys a ψ ω s) (funH P 1 f0 hf0) =
      inner ℝ (muN sys (a + s) ω) (funH P 1 (rotv P ψ f0) (fun k => SPer.rot ψ (hf0k k))) -
        inner ℝ LA.Q.q0 (funH P 1 f0 hf0) := by
    unfold ysh
    rw [real_inner_rotH, inner_sub_left, funH_rot hf0, real_inner_rot_rot]
  rw [e1, mul_sub]
  -- the empirical part
  have e2 : 4 * π * inner ℝ (muN sys (a + s) ω) (funH P 1 (rotv P ψ f0) (fun k => SPer.rot ψ (hf0k k))) =
      ∑ k, P.lam k * muK P w N (xsh sys a ψ ω s.toNNReal) k (f0 k) := by
    unfold muN
    rw [dif_pos hpos]
    have hrot : SmoothPer P (rotv P ψ f0) := fun k => SPer.rot ψ (hf0k k)
    have h := funH_pairing (empiricalVec (sys.φ (a + s).toNNReal ω) hpos)
      (by norm_num : (1 / 2 : ℝ) < 1) hrot (fun k => integral_rot_zero (hf0k k) ψ (hm0 k))
    refine h.symm.trans ?_
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    rw [show (empiricalVec (P := P) (w := w) (N := N) _ hpos).μ k = empirical P w N _ k from rfl,
      integral_circFun_empirical]
    unfold muK
    simp only [xsh, rotv, Real.coe_toNNReal _ hs]
    rfl
  have e3 : 4 * π * inner ℝ LA.Q.q0 (funH P 1 f0 hf0) =
      ∑ k, P.lam k * qK P q k (f0 k) := by
    have hqa : SmoothPer P (fun k θ => q k θ - (2 * π)⁻¹) := fun k => (hq k).sub (SPer.const _)
    have hmq : ∀ k, ∫ θ in (0 : ℝ)..(2 * π), (q k θ - (2 * π)⁻¹) = 0 := fun k => by
      rw [intervalIntegral.integral_sub ((hq k).cont.intervalIntegrable _ _)
        intervalIntegrable_const, intervalIntegral.integral_const]
      have : ∫ θ in (0 : ℝ)..(2 * π), q k θ = 1 := q_integral δ _ _
      rw [this]; simp only [smul_eq_mul, sub_zero]; field_simp; ring
    have e : LA.Q.q0 = funH P (-1) (fun k θ => q k θ - (2 * π)⁻¹) hqa :=
      (funH_sub_const hq (fun _ => (2 * π)⁻¹) (-1)).symm
    rw [e, inner_funH_funH hqa hf0 hmq]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    unfold qK
    have i1 : IntervalIntegrable (fun θ => q k θ * f0 k θ) volume 0 (2 * π) :=
      ((hq k).cont.mul (hf0k k).cont).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun θ => (2 * π)⁻¹ * f0 k θ) volume 0 (2 * π) :=
      (continuous_const.mul (hf0k k).cont).intervalIntegrable _ _
    simp_rw [sub_mul]
    rw [intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_const_mul, hm0 k]
    ring
  have e4 : Weak.nuPair P w N (xsh sys a ψ ω s.toNNReal) q f0 =
      ∑ k, P.lam k * muK P w N (xsh sys a ψ ω s.toNNReal) k (f0 k) -
        ∑ k, P.lam k * qK P q k (f0 k) := by
    rw [nuPair_eq, ← Finset.sum_sub_distrib]
    unfold muPair qPair
    rw [← Finset.sum_sub_distrib]
  rw [e2, e3, e4]


/-- **The Hilbert dictionary** (new fields; everything else in the mild equation is proved).
* `hpos` — all classes are nonempty;
* (`hnu` is now the theorem `nu_pair_eq`, from `funH_pairing`, Parseval and `Q.q0 = funH (-1) q`);
* (`hD`, `hR` are now `DN_pair`, `RN_pair`: Parseval, integration by parts, and the adjoint of `mulTrigH`);
* `Tcont` — T1 trust boundary ([21]): **strong continuity** of `τ ↦ e^{τL_0}u` on `[0,∞)`.
Derived (no longer fields): `W0 = mildW0 LA` (Riesz representative of `h ↦ -⟨u, ∂_θ e^{τL*}h⟩`,
built from `adj_reg`), `hW0`, `hW0bd` (`MildDict.hW0`, `MildDict.hW0bd`), `Wint`
(`intInt_mildW0`, using `continuous_RN`). -/
structure MildDict (LA : LinearAt P δ r hr) (sys : ParticleSystem P δ w N μ) : Prop where
  hpos : ∀ k, 0 < classCount P w N k
  /-- T1 trust boundary ([21]): strong continuity of the semigroup. -/
  Tcont : ∀ u : Hd P, ContinuousOn (fun τ : ℝ => LA.I.T (-1) 0 τ u) (Ici 0)

variable {LA sys}

/-- The Hilbert dictionary exists as soon as all classes are nonempty (`Tcont` is the T1 field of
`LinearAt`). -/
theorem MildDict.of_pos (hpos : ∀ k, 0 < classCount P w N k) : MildDict LA sys :=
  ⟨hpos, LA.Tcont⟩

theorem MildDict.Wint (_ : MildDict LA sys) (y : ℝ → Hd P) (hy : Continuous y) (m : ℝ)
    (hm : 0 ≤ m) :
    IntervalIntegrable (fun s : ℝ => mildW0 LA (m - s)
      (Nonlin.RN P w N δ (2 * P.K * r) 0 (y s))) volume 0 m :=
  intInt_mildW0 LA ((Nonlin.continuous_RN w N δ (2 * P.K * r) 0).comp hy) hm

theorem MildDict.hW0 (_ : MildDict LA sys) : ∀ τ : ℝ, 0 < τ → ∀ u h (hh' : SmoothPer P h),
    inner ℝ (mildW0 LA τ u) (funH P 1 h hh') =
      -inner ℝ u (funH P 1 (fun k => _root_.deriv (LA.adj.toAdjSmooth.adjFun h τ k))
        (fun k => (LA.adj.toAdjSmooth.smooth_adjFun hh' τ k).deriv)) := by
  intro τ hτ u h hh'
  unfold mildW0
  rw [dif_pos hτ, inner_neg_left, ContinuousLinearMap.adjoint_inner_left, Dclm_funH LA hτ hh']

theorem MildDict.hW0bd (Dk : MildDict LA sys) :
    ∀ τ : ℝ, 0 < τ → ∀ u, ‖mildW0 LA τ u‖ ≤ LA.K.CL * (1 + τ ^ (-(1 / 2 : ℝ))) * ‖u‖ := by
  intro τ hτ u
  refine (norm_mildW0_le LA hτ u).trans ?_
  have : 0 ≤ (1 + τ ^ (-(1 / 2 : ℝ))) * ‖u‖ :=
    mul_nonneg (by have := Real.rpow_nonneg hτ.le (-(1 / 2 : ℝ)); linarith) (norm_nonneg _)
  nlinarith [LA.hCL]

/-- **The scalar noise of the block is represented in `Hd`**: `Z_t(f)` of the restarted path is
`4π ⟨E, funH f⟩` with `E = y_t - e^{tL} y_0 - ∫ ⋯` the right side of the mild equation. -/
theorem frame_pair (Dk : MildDict LA sys) (ω : Ω) (a ψ : ℝ)
    (hφ : Continuous fun s : ℝ≥0 => sys.φ s ω) (hy : Continuous (ysh LA sys a ψ ω))
    {t : ℝ} (ht : 0 ≤ t) :
    ∀ h (hh : SmoothPer P h),
      4 * π * inner ℝ (ysh LA sys a ψ ω t - LA.I.T (-1) 0 t (ysh LA sys a ψ ω 0) -
        ∫ s in (0 : ℝ)..t, (LA.I.T (-1) 0 (t - s) (Nonlin.DN P w N δ (2 * P.K * r) 0) -
          mildW0 LA (t - s) (Nonlin.RN P w N δ (2 * P.K * r) 0 (ysh LA sys a ψ ω s))))
        (funH P 1 h hh) =
        Moments.Zpath LA.adj.toAdjSmooth w h t.toNNReal (xsh sys a ψ ω) := by
  set y := ysh LA sys a ψ ω with hydef
  set D0 := Nonlin.DN P w N δ (2 * P.K * r) 0 with hD0
  have hx : Continuous (xsh sys a ψ ω) := by
    unfold xsh
    refine Continuous.sub (hφ.comp ?_) continuous_const
    exact continuous_real_toNNReal.comp (continuous_const.add NNReal.continuous_coe)
  have hi1 : IntervalIntegrable (fun s : ℝ => LA.I.T (-1) 0 (t - s) D0) volume 0 t := by
    refine ContinuousOn.intervalIntegrable ?_
    refine (Dk.Tcont D0).comp (continuous_const.sub continuous_id).continuousOn ?_
    intro s hs
    rw [Set.uIcc_of_le ht] at hs
    exact sub_nonneg.2 hs.2
  have hi2 := Dk.Wint y hy t ht
  intro h hh
  have := pairing_mild0 LA Dk.hpos hx y (fun s hs f hf => nu_pair_eq LA sys Dk.hpos ω a ψ s hs hf) D0 (fun f hf => DN_pair δ _ hf)
    (Nonlin.RN P w N δ (2 * P.K * r) 0) (fun s hs f hf => Nonlin.RN_pair P δ _ (fun h hh => nu_pair_eq LA sys Dk.hpos ω a ψ s hs hh) hf) (mildW0 LA) Dk.hW0
    t.toNNReal (by simpa [Real.coe_toNNReal _ ht] using hi1.sub hi2) hh
  simpa [Real.coe_toNNReal _ ht] using this

/-- **The mild equation in the frame `ψ = 0`, in `Hd`** (the paper's argument, lines 840–900,
then injectivity). -/
theorem mild_frame0 (Dk : MildDict LA sys) (ω : Ω) (a ψ : ℝ)
    (hφ : Continuous fun s : ℝ≥0 => sys.φ s ω) (hy : Continuous (ysh LA sys a ψ ω))
    {t : ℝ} (ht : 0 ≤ t) :
    ysh LA sys a ψ ω t = LA.I.T (-1) 0 t (ysh LA sys a ψ ω 0) +
      (∫ s in (0 : ℝ)..t, LA.I.T (-1) 0 (t - s) (Nonlin.DN P w N δ (2 * P.K * r) 0)) -
      (∫ s in (0 : ℝ)..t, mildW0 LA (t - s)
        (Nonlin.RN P w N δ (2 * P.K * r) 0 (ysh LA sys a ψ ω s))) +
      frameNoise LA sys a ψ ω t := by
  set y := ysh LA sys a ψ ω with hydef
  set D0 := Nonlin.DN P w N δ (2 * P.K * r) 0 with hD0
  have hi1 : IntervalIntegrable (fun s : ℝ => LA.I.T (-1) 0 (t - s) D0) volume 0 t := by
    refine ContinuousOn.intervalIntegrable ?_
    refine (Dk.Tcont D0).comp (continuous_const.sub continuous_id).continuousOn ?_
    intro s hs
    rw [Set.uIcc_of_le ht] at hs
    exact sub_nonneg.2 hs.2
  have hi2 := Dk.Wint y hy t ht
  set E : Hd P := y t - LA.I.T (-1) 0 t (y 0) -
      ∫ s in (0 : ℝ)..t, (LA.I.T (-1) 0 (t - s) D0 -
        mildW0 LA (t - s) (Nonlin.RN P w N δ (2 * P.K * r) 0 (y s))) with hE
  have hpair := frame_pair Dk ω a ψ hφ hy ht
  have hz : frameNoise LA sys a ψ ω t = E := noiseH_eq (fun k n => hpair _ (smoothPer_tC k n))
    (fun k n => hpair _ (smoothPer_tS k n))
  rw [hz, hE, intervalIntegral.integral_sub hi1 hi2]
  abel

lemma intInt_T (Dk : MildDict LA sys) (u : Hd P) {m : ℝ} (hm : 0 ≤ m) :
    IntervalIntegrable (fun s : ℝ => LA.I.T (-1) 0 (m - s) u) volume 0 m := by
  refine ContinuousOn.intervalIntegrable ?_
  refine (Dk.Tcont u).comp (continuous_const.sub continuous_id).continuousOn ?_
  intro s hs
  rw [Set.uIcc_of_le hm] at hs
  exact sub_nonneg.2 hs.2

/-- The kernel `W` of the block with phase `ψ`: `W_ψ(τ) = R_ψ W_0(τ) R_{-ψ}`. -/
def blkW (Dk : MildDict LA sys) (ψ : ℝ) : ℝ → Hd P → Hd P :=
  fun τ u => rotH P ψ (mildW0 LA τ (rotH P (-ψ) u))

/-- The noise of block `n` of the scheme `S`: `Z_{n,t} = R_ψ Z^{(0)}_t`, `ψ = ψ_{n-1}`. -/
def blkZ (S : Scheme (Hd P)) (ω : Ω) (n : ℕ) (t : ℝ) : Hd P :=
  rotH P (S.psi (n - 1)) (frameNoise LA sys (S.Tn (min n S.nτ - 1)) (S.psi (n - 1)) ω t)

/-- **The stopped mild equation `MildStopped` for block `n`**, in `Hd` (D4). -/
theorem mild_block (Dk : MildDict LA sys) (S : Scheme (Hd P)) (ω : Ω)
    (hSμ : ∀ s, S.μ s = muN sys s ω) (hSq : ∀ ψ, S.q ψ = rotH P ψ LA.Q.q0)
    (hφ : Continuous fun s : ℝ≥0 => sys.φ s ω) (n : ℕ) :
    S.MildStopped n (fun τ u => LA.I.T (-1) (S.psi (n - 1)) τ u)
      (fun τ u => LA.I.T (-1) (S.psi (n - 1)) τ u) (blkW Dk (S.psi (n - 1)))
      (Nonlin.DN P w N δ (2 * P.K * r) (S.psi (n - 1)))
      (Nonlin.RN P w N δ (2 * P.K * r) (S.psi (n - 1))) (blkZ (LA := LA) (sys := sys) S ω n) := by
  intro t ht
  set ψ := S.psi (n - 1) with hψ
  set a := S.Tn (min n S.nτ - 1) with ha
  set m := min t (S.tauN n) with hm
  have hm0 : 0 ≤ m := le_min ht.1 (S.tauN_nonneg n)
  have hmτ : m ≤ S.tauN n := min_le_right _ _
  have hnu : ∀ s, 0 ≤ s → s ≤ S.tauN n →
      S.nu n s = rotH P ψ (ysh LA sys a ψ ω s) := by
    intro s hs0 hs
    unfold Scheme.nu ysh
    rw [min_eq_left hs, rotH_cancel', hSμ, hSq]
  have hnum : S.nu n t = S.nu n m := by
    unfold Scheme.nu; rw [hm, min_assoc, min_self]
  have hy : Continuous (ysh LA sys a ψ ω) := by
    have hc : Continuous fun s : ℝ => muN sys s ω := by
      have := S.μ_cont
      have e : S.μ = fun s => muN sys s ω := funext hSμ
      rwa [e] at this
    exact (rotH P (-ψ)).continuous.comp ((hc.comp (continuous_const.add continuous_id)).sub
      continuous_const)
  have hF := mild_frame0 Dk ω a ψ hφ hy hm0
  have hR : ∀ L : Hd P →L[ℝ] Hd P, True := fun _ => trivial
  set Lr : Hd P →L[ℝ] Hd P := (rotH P ψ).restrictScalars ℝ with hLr
  have hLr' : ∀ v, Lr v = rotH P ψ v := fun v => rfl
  have e0 : S.nu n 0 = rotH P ψ (ysh LA sys a ψ ω 0) := hnu 0 le_rfl (S.tauN_nonneg n)
  have e1 : rotH P ψ (LA.I.T (-1) 0 m (ysh LA sys a ψ ω 0)) =
      LA.I.T (-1) ψ m (S.nu n 0) := by
    rw [e0]
    exact (congrArg (fun L => L (ysh LA sys a ψ ω 0)) (LA.I.T_rot (-1) ψ m)).symm
  have hi1 := intInt_T Dk (Nonlin.DN P w N δ (2 * P.K * r) 0) hm0
  have hi2 := Dk.Wint (ysh LA sys a ψ ω) hy m hm0
  have e2 : rotH P ψ (∫ s in (0 : ℝ)..m, LA.I.T (-1) 0 (m - s) (Nonlin.DN P w N δ (2 * P.K * r) 0)) =
      ∫ s in (0 : ℝ)..m, LA.I.T (-1) ψ (m - s) (Nonlin.DN P w N δ (2 * P.K * r) ψ) := by
    rw [← hLr', ← ContinuousLinearMap.intervalIntegral_comp_comm Lr hi1]
    refine intervalIntegral.integral_congr fun s _ => ?_
    rw [hLr', Nonlin.DN_rot P w N δ (2 * P.K * r) ψ]
    exact (congrArg (fun L => L (Nonlin.DN P w N δ (2 * P.K * r) 0)) (LA.I.T_rot (-1) ψ (m - s))).symm
  have e3 : rotH P ψ (∫ s in (0 : ℝ)..m, mildW0 LA (m - s)
        (Nonlin.RN P w N δ (2 * P.K * r) 0 (ysh LA sys a ψ ω s))) =
      ∫ s in (0 : ℝ)..m, blkW Dk ψ (m - s) (Nonlin.RN P w N δ (2 * P.K * r) ψ (S.nu n s)) := by
    rw [← hLr', ← ContinuousLinearMap.intervalIntegral_comp_comm Lr hi2]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le hm0] at hs
    rw [hLr', hnu s hs.1 (hs.2.trans hmτ), Nonlin.RN_rot, blkW, rotH_cancel]
  have := congrArg (rotH P ψ) hF
  rw [hnum, hnu m hm0 hmτ]
  simp only [map_add, map_sub] at this
  rw [this, e1, e2, e3]
  rfl

end frame

/-! ## The reduced residual -/

section reduced

variable {δ r : ℝ} {hr : SelfCons P δ r} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {LA : LinearAt P δ r hr} {w : ℕ → Idx P.d} {N : ℕ} {sys : ParticleSystem P δ w N μ}

/-- **`eq:bound_D`** for the paper's `D_{N,ψ,δ}`, from the admissibility `|ξ_N^k| ≤ N^ζ` and the
constant `C_D` of `LinearAt`. -/
theorem DN_bound_eta (hN : 0 < N)
    (hxi : ∀ k, |xi P w N k| ≤ (N : ℝ) ^ zeta) (ψ : ℝ) :
    ‖Nonlin.DN P w N δ (2 * P.K * r) ψ‖ ≤ LA.K.CD * etaN N := by
  have h := Nonlin.norm_DN_le_xi P w N hN δ (2 * P.K * r) ψ hxi
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have he : (N : ℝ) ^ (-(1 / 2 : ℝ)) * (N : ℝ) ^ zeta = etaN N := by
    unfold etaN; rw [← Real.rpow_add hN']; congr 1; ring
  rw [he] at h
  refine h.trans (mul_le_mul_of_nonneg_right LA.hCD ?_)
  unfold etaN; positivity

/-- **`eq:bound_R_psi_n`** for the paper's `R_{N,ψ,δ}`, with the constant `C_R` of `LinearAt`. -/
theorem RN_bound_eta (hN : 0 < N)
    (hxi : ∀ k, |xi P w N k| ≤ (N : ℝ) ^ zeta) (ψ : ℝ) (u : Hd P) :
    ‖Nonlin.RN P w N δ (2 * P.K * r) ψ u‖ ≤ LA.K.CR * (‖u‖ ^ 2 + etaN N * ‖u‖) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hs : Real.sqrt N ≠ 0 := (Real.sqrt_pos.mpr hN').ne'
  have hM : ∀ k, |propN P w N k - P.lam k| ≤ etaN N := by
    intro k
    have e : propN P w N k - P.lam k = xi P w N k / Real.sqrt N := by
      unfold xi; field_simp
    have he : etaN N = (N : ℝ) ^ (-(1 / 2 : ℝ)) * (N : ℝ) ^ zeta := by
      unfold etaN; rw [← Real.rpow_add hN']; congr 1; ring
    have hrp : (N : ℝ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt N)⁻¹ := by
      rw [Real.sqrt_eq_rpow, Real.rpow_neg hN'.le]
    rw [e, abs_div, abs_of_pos (Real.sqrt_pos.mpr hN'), he, hrp, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (hxi k) (by positivity)
  have h := Nonlin.norm_RN_le P w N δ (2 * P.K * r) ψ hM u
  refine h.trans (mul_le_mul_of_nonneg_right LA.hCR ?_)
  have : 0 ≤ etaN N := by unfold etaN; positivity
  positivity

section linbd

variable (LA : LinearAt P δ r hr)

lemma norm_P0_le (ψ : ℝ) (u : Hd P) : ‖LA.I.prof.P0 (-1) ψ u‖ ≤ (LA.I.prof.CPs - 1) * ‖u‖ := by
  rw [ProfileData.P0_apply, norm_smul, norm_rotH, Real.norm_eq_abs]
  have h := LA.I.prof.norm_pCLM_le ψ u
  have h2 : |LA.I.prof.pCLM (-1) ψ u| = ‖LA.I.prof.pCLM (-1) ψ u‖ := (Real.norm_eq_abs _).symm
  unfold ProfileData.CPs
  rw [h2]
  calc ‖LA.I.prof.pCLM (-1) ψ u‖ * ‖LA.I.prof.dq (-1)‖ ≤ (‖LA.I.prof.v0 1‖ * ‖u‖) * ‖LA.I.prof.dq (-1)‖ := by
        gcongr
    _ = _ := by ring

/-- **(2.16) on the range of `P^s`**, with the constants of `K`: if `p_ψ(u) = 0` then
`‖e^{tL_ψ} u‖ ≤ C_L e^{-γt} ‖u‖`. -/
lemma norm_T_le_of_p {ψ : ℝ} {u : Hd P} (hu : LA.I.prof.pCLM (-1) ψ u = 0) {t : ℝ} (ht : 0 ≤ t) :
    ‖LA.I.T (-1) ψ t u‖ ≤ LA.K.CL * Real.exp (-(LA.K.γ * t)) * ‖u‖ := by
  have hPs : LA.I.prof.Ps (-1) ψ u = u := by
    simp [ProfileData.Ps, ProfileData.P0_apply, hu]
  rcases ht.eq_or_lt with h0 | hpos
  · subst h0
    rw [LA.I.T_zero]
    simp only [mul_zero, neg_zero, Real.exp_zero, mul_one, ContinuousLinearMap.id_apply]
    nlinarith [norm_nonneg u, LA.K.one_le_CL]
  · have h := LA.I.decay ψ t u hpos
    rw [hPs] at h
    refine h.trans ?_
    have h1 : Real.exp (-LA.I.γL * t) ≤ Real.exp (-(LA.K.γ * t)) := by
      apply Real.exp_le_exp.2; nlinarith [LA.hγ1]
    have := norm_nonneg u
    have hc := LA.I.CL_pos
    calc LA.I.CL * Real.exp (-LA.I.γL * t) * ‖u‖ ≤ LA.K.CL * Real.exp (-(LA.K.γ * t)) * ‖u‖ := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul LA.hCL1 h1 (Real.exp_nonneg _) (by linarith [LA.K.one_le_CL])) this

/-- **`hU`**: `‖e^{tL_ψ}‖ ≤ 2 C_L` on `[0,T]` (indeed for all `t ≥ 0`). -/
lemma norm_T_le (ψ : ℝ) (u : Hd P) {t : ℝ} (ht : 0 ≤ t) :
    ‖LA.I.T (-1) ψ t u‖ ≤ 2 * LA.K.CL * ‖u‖ := by
  set a := LA.I.prof.CPs with ha
  have hP0 := norm_P0_le LA ψ u
  have hPs : ‖LA.I.prof.Ps (-1) ψ u‖ ≤ a * ‖u‖ := by
    have e : LA.I.prof.Ps (-1) ψ u = u - LA.I.prof.P0 (-1) ψ u := by simp [ProfileData.Ps]
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    nlinarith
  have hd : u = LA.I.prof.Ps (-1) ψ u + LA.I.prof.P0 (-1) ψ u := by simp [ProfileData.Ps]
  have hfix : LA.I.T (-1) ψ t (LA.I.prof.P0 (-1) ψ u) = LA.I.prof.P0 (-1) ψ u := by
    rw [ProfileData.P0_apply, map_smul, LA.I.T_dq (-1) ψ t ht]
  have hs : ‖LA.I.T (-1) ψ t (LA.I.prof.Ps (-1) ψ u)‖ ≤ max 1 LA.I.CL * ‖LA.I.prof.Ps (-1) ψ u‖ := by
    rcases ht.eq_or_lt with h0 | hpos
    · subst h0
      rw [LA.I.T_zero]
      simp only [ContinuousLinearMap.id_apply]
      nlinarith [norm_nonneg (LA.I.prof.Ps (-1) ψ u), le_max_left 1 LA.I.CL]
    · refine (LA.I.decay ψ t u hpos).trans ?_
      have h1 : Real.exp (-LA.I.γL * t) ≤ 1 := by
        rw [Real.exp_le_one_iff]; nlinarith [LA.I.γL_pos]
      have := norm_nonneg (LA.I.prof.Ps (-1) ψ u)
      have := LA.I.CL_pos
      calc LA.I.CL * Real.exp (-LA.I.γL * t) * ‖LA.I.prof.Ps (-1) ψ u‖
          ≤ LA.I.CL * 1 * ‖LA.I.prof.Ps (-1) ψ u‖ := by gcongr
        _ ≤ _ := by nlinarith [le_max_right 1 LA.I.CL]
  have hc := LA.hCU
  have hCPs : 1 ≤ a := by
    rw [ha]; unfold ProfileData.CPs
    have := mul_nonneg (norm_nonneg (LA.I.prof.v0 1)) (norm_nonneg (LA.I.prof.dq (-1)))
    linarith
  calc ‖LA.I.T (-1) ψ t u‖
      = ‖LA.I.T (-1) ψ t (LA.I.prof.Ps (-1) ψ u) + LA.I.prof.P0 (-1) ψ u‖ := by
        conv_lhs => rw [hd, map_add, hfix]
    _ ≤ ‖LA.I.T (-1) ψ t (LA.I.prof.Ps (-1) ψ u)‖ + ‖LA.I.prof.P0 (-1) ψ u‖ := norm_add_le _ _
    _ ≤ max 1 LA.I.CL * (a * ‖u‖) + (a - 1) * ‖u‖ := by
        gcongr
        · exact hs.trans (mul_le_mul_of_nonneg_left hPs (le_trans zero_le_one (le_max_left _ _)))
    _ = (max 1 LA.I.CL * a + (a - 1)) * ‖u‖ := by ring
    _ ≤ (2 * LA.K.CL) * ‖u‖ := by gcongr

end linbd

/-- What remains of `StopRes` once `W`, `R`, `Z`, `mild`, `hW`, `hUint`, `hD`, `hR` are built
(`mild_block`, `DN_bound_eta`, `RN_bound_eta`): the bounds `hS0`, `hZ` of the paper (`hU` is `norm_T_le`). -/
structure StopBounds (Dk : MildDict LA sys) (ω : Ω) (η : ℝ) (S : Scheme (Hd P))
    (hT : LA.K.T ≤ S.T) : Prop where
  hS0 : ∀ n, 1 ≤ n → n ≤ S.nf → ∀ t ∈ Icc 0 S.T,
    ‖LA.I.T (-1) (S.psi (n - 1)) t (S.nu n 0)‖ ≤ LA.K.CL * Real.exp (-(LA.K.γ * t)) * ‖S.nu n 0‖
  hZ : ∀ n, 1 ≤ n → n ≤ S.nf → ∀ t ∈ Icc 0 S.T,
    ‖blkZ (LA := LA) (sys := sys) S ω n t‖ ≤ Real.sqrt S.T * η

/-- **`StopRes` from the dictionary and the bounds.** -/
def StopBounds.toStopRes {Dk : MildDict LA sys} {ω : Ω} {S : Scheme (Hd P)} {hT : LA.K.T ≤ S.T}
    (B : StopBounds Dk ω (etaN N) S hT) (hN : 0 < N) (hxi : ∀ k, |xi P w N k| ≤ (N : ℝ) ^ zeta)
    (hSμ : ∀ s, S.μ s = muN sys s ω)
    (hSq : ∀ ψ, S.q ψ = rotH P ψ LA.Q.q0) (hφ : Continuous fun s : ℝ≥0 => sys.φ s ω)
    : StopRes LA w N (etaN N) S hT where
  W := fun n => blkW Dk (S.psi (n - 1))
  R := fun n => Nonlin.RN P w N δ (2 * P.K * r) (S.psi (n - 1))
  Z := fun n => blkZ (LA := LA) (sys := sys) S ω n
  mild := fun n _ _ => mild_block Dk S ω hSμ hSq hφ n
  hS0 := B.hS0
  hU := fun n _ _ τ hτ u => norm_T_le LA _ u hτ.1
  hW := fun n _ _ τ hτ u => by
    unfold blkW
    rw [norm_rotH]
    exact (Dk.hW0bd τ hτ.1 _).trans (by rw [norm_rotH])
  hD := fun n _ _ => DN_bound_eta (LA := LA) hN hxi _
  hR := fun n _ _ u _ => RN_bound_eta (LA := LA) hN hxi _ u
  hZ := B.hZ
  hUint := fun n _ _ => by
    set ψ := S.psi (n - 1)
    have hT0 : 0 ≤ S.T := S.T_pos.le
    have h1 := intInt_T Dk (Nonlin.DN P w N δ (2 * P.K * r) 0) hT0
    have e : (fun s : ℝ => LA.I.T (-1) ψ (S.T - s) (Nonlin.DN P w N δ (2 * P.K * r) ψ)) =
        fun s => ((rotH P ψ).restrictScalars ℝ)
          (LA.I.T (-1) 0 (S.T - s) (Nonlin.DN P w N δ (2 * P.K * r) 0)) := by
      funext s
      show _ = rotH P ψ _
      rw [Nonlin.DN_rot P w N δ (2 * P.K * r) ψ]
      exact (congrArg (fun L => L (Nonlin.DN P w N δ (2 * P.K * r) 0)) (LA.I.T_rot (-1) ψ (S.T - s)))
    rw [e]
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT0] at h1 ⊢
    exact ((rotH P ψ).restrictScalars ℝ).integrable_comp h1

end reduced

/-! ## The time grid of §7 and the phases `ψn` -/

section Phases

variable {Ω : Type*} [m : MeasurableSpace Ω] {δ r : ℝ} {hr : SelfCons P δ r} {w : ℕ → Idx P.d}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {LA : LinearAt P δ r hr} {tf : ℝ} {t0 : ℕ → ℝ}
    {C0 : ℝ} {SI : StochasticInputs w μ LA tf t0 C0} (PI : PDEInput SI)

/-- `s₂ = s₁ + ñ_f T`: the end of step 2. -/
def PDEInput.s₂ (ε₀ : ℝ) (N : ℕ) : ℝ := PI.s₁ ε₀ + (LA.n2 ε₀ N : ℝ) * LA.K.T

/-- The number of blocks `m₃ = ⌊(s₃ - s₂)/T⌋` of step 3, with `s₃ = t0 N`. -/
def PDEInput.m3Of (ε₀ : ℝ) (N : ℕ) : ℕ := ⌊(t0 N - PI.s₂ ε₀ N) / LA.K.T⌋₊

/-- The block length `T̂ = (s₃ - s₂)/m₃` of step 3 (`max` with `T` only to make the definition total;
it is `≥ T` and `< 2T` once `s₂ + T ≤ s₃`, `PDEInput.T3_spec`). -/
def PDEInput.T3 (ε₀ : ℝ) (N : ℕ) : ℝ :=
  max LA.K.T ((t0 N - PI.s₂ ε₀ N) / (PI.m3Of ε₀ N : ℝ))

lemma PDEInput.le_T3 (ε₀ : ℝ) (N : ℕ) : LA.K.T ≤ PI.T3 ε₀ N := le_max_left _ _

/-- **The gluing of §7, step 3, holds by definition**: if `s₂ + T ≤ s₃` then `m₃ ≥ 1`,
`T̂ ≤ 2T` and `s₂ + m₃ T̂ = s₃`. -/
lemma PDEInput.T3_spec (ε₀ : ℝ) (N : ℕ) (h : PI.s₂ ε₀ N + LA.K.T ≤ t0 N) :
    1 ≤ PI.m3Of ε₀ N ∧ PI.T3 ε₀ N ≤ 2 * LA.K.T ∧
      (PI.m3Of ε₀ N : ℝ) * PI.T3 ε₀ N = t0 N - PI.s₂ ε₀ N := by
  have hT : 0 < LA.K.T := by linarith [LA.K.one_le_T]
  set x : ℝ := (t0 N - PI.s₂ ε₀ N) / LA.K.T with hx
  have hx1 : 1 ≤ x := by rw [hx, le_div_iff₀ hT]; linarith
  have hm1 : 1 ≤ PI.m3Of ε₀ N := Nat.le_floor (by simpa using hx1)
  have hmle : (PI.m3Of ε₀ N : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hmlt : x < (PI.m3Of ε₀ N : ℝ) + 1 := Nat.lt_floor_add_one x
  have hm1' : (1 : ℝ) ≤ PI.m3Of ε₀ N := by exact_mod_cast hm1
  have hmpos : (0 : ℝ) < PI.m3Of ε₀ N := by linarith
  have hD : t0 N - PI.s₂ ε₀ N = x * LA.K.T := by rw [hx]; field_simp
  have h1 : LA.K.T ≤ (t0 N - PI.s₂ ε₀ N) / (PI.m3Of ε₀ N : ℝ) := by
    rw [le_div_iff₀ hmpos, hD]; nlinarith
  have hT3 : PI.T3 ε₀ N = (t0 N - PI.s₂ ε₀ N) / (PI.m3Of ε₀ N : ℝ) := max_eq_right h1
  refine ⟨hm1, ?_, ?_⟩
  · rw [hT3, div_le_iff₀ hmpos, hD]; nlinarith
  · rw [hT3]; field_simp

lemma log_le_two_sqrt {x : ℝ} (hx : 0 ≤ x) : Real.log x ≤ 2 * Real.sqrt x := by
  have h := Real.log_le_rpow_div hx (show (0 : ℝ) < 1 / 2 by norm_num)
  rw [Real.sqrt_eq_rpow]
  linarith [show x ^ (1 / 2 : ℝ) / (1 / 2) = 2 * x ^ (1 / 2 : ℝ) by ring]

/-- **`ñ_f = O(log N)`**: `ñ_f ≤ |log h|/log 2 + 2 + (1/2 - 2ζ) log N / log 2`, `h = (1 + ‖b₀‖ C_proj) ε₀`. -/
lemma LinearAt.n2_le (LA : LinearAt P δ r hr) {ε₀ : ℝ} (hε₀ : 0 < ε₀) {N : ℕ} (hN2 : 2 ≤ N) :
    (LA.n2 ε₀ N : ℝ) ≤ (|Real.log ((1 + ‖LA.Q.b0‖ * LA.pd.Cproj) * ε₀)| / Real.log 2 + 2) +
      ((1 / 2 - 2 * zeta) / Real.log 2) * Real.log N := by
  have hz : 0 < 1 / 2 - 2 * zeta := by unfold zeta; norm_num
  set h : ℝ := (1 + ‖LA.Q.b0‖ * LA.pd.Cproj) * ε₀ with hhdef
  have hh : 0 < h := by
    have := mul_nonneg (norm_nonneg LA.Q.b0) LA.pd.Cproj_nonneg
    rw [hhdef]; positivity
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hNp : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hL : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hρ : 0 < rhoN N := Real.rpow_pos_of_pos hNp _
  have hlρ : Real.log (rhoN N) = (-1 / 2 + 2 * zeta) * Real.log N := Real.log_rpow hNp _
  have hnf := nfTilde_le hh hρ
  set B : ℝ := |Real.log h| / Real.log 2 + (1 / 2 - 2 * zeta) * Real.log N / Real.log 2 with hB
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  have hx : Real.logb 2 (h / rhoN N) ≤ B := by
    rw [Real.logb, Real.log_div hh.ne' hρ.ne', hlρ, hB, ← add_div,
      div_le_div_iff_of_pos_right hl2]
    have := le_abs_self (Real.log h)
    linarith
  have hc : (⌈Real.logb 2 (h / rhoN N)⌉₊ : ℝ) ≤ B + 1 := by
    have h1 : ⌈Real.logb 2 (h / rhoN N)⌉₊ ≤ ⌈B⌉₊ := Nat.ceil_mono hx
    have h2 : (⌈B⌉₊ : ℝ) < B + 1 := Nat.ceil_lt_add_one hB0
    have h3 : (⌈Real.logb 2 (h / rhoN N)⌉₊ : ℝ) ≤ ⌈B⌉₊ := by exact_mod_cast h1
    linarith
  have hn2 : (LA.n2 ε₀ N : ℝ) ≤ B + 2 := by
    have : (LA.n2 ε₀ N : ℝ) ≤ ⌈Real.logb 2 (h / rhoN N)⌉₊ + 1 := by exact_mod_cast hnf
    linarith
  have e : B + 2 = (|Real.log h| / Real.log 2 + 2) + ((1 / 2 - 2 * zeta) / Real.log 2) * Real.log N := by
    rw [hB]; ring
  linarith

/-- **`s₂ + T ≤ s₃ = C0 log N` for `N` large**, as soon as `C0 ≥ T (1/2 - 2ζ)/log 2 + 1` (a constant
independent of `ε₀`). -/
lemma PDEInput.eventually_large {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hC0 : LA.K.T * (1 / 2 - 2 * zeta) / Real.log 2 + 1 ≤ C0) (ht0 : ∀ N, t0 N = C0 * Real.log N) :
    ∀ᶠ N : ℕ in atTop, PI.s₂ ε₀ N + LA.K.T ≤ t0 N := by
  have hT : 0 < LA.K.T := by linarith [LA.K.one_le_T]
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set M : ℝ := PI.s₁ ε₀ + LA.K.T *
    (|Real.log ((1 + ‖LA.Q.b0‖ * LA.pd.Cproj) * ε₀)| / Real.log 2 + 3) with hM
  have hlog : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually_ge_atTop M, eventually_ge_atTop 2] with N hN hN2
  have hL : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hn2 := LA.n2_le hε₀ hN2
  have hC0L : (LA.K.T * (1 / 2 - 2 * zeta) / Real.log 2 + 1) * Real.log N ≤ C0 * Real.log N :=
    mul_le_mul_of_nonneg_right hC0 hL
  rw [ht0 N]
  unfold PDEInput.s₂
  have h4 : (LA.n2 ε₀ N : ℝ) * LA.K.T ≤
      ((|Real.log ((1 + ‖LA.Q.b0‖ * LA.pd.Cproj) * ε₀)| / Real.log 2 + 2) +
        ((1 / 2 - 2 * zeta) / Real.log 2) * Real.log N) * LA.K.T :=
    mul_le_mul_of_nonneg_right hn2 hT.le
  have e : LA.K.T * ((|Real.log ((1 + ‖LA.Q.b0‖ * LA.pd.Cproj) * ε₀)| / Real.log 2 + 2) +
        ((1 / 2 - 2 * zeta) / Real.log 2) * Real.log N) + LA.K.T + PI.s₁ ε₀ =
      M - Real.log N + (LA.K.T * (1 / 2 - 2 * zeta) / Real.log 2 + 1) * Real.log N := by
    rw [hM]; ring
  nlinarith

/-- `m₃ ≤ C0 log N / T` when `t0 N = C0 log N`. -/
lemma PDEInput.m3Of_le {ε₀ : ℝ} (hs₁ : 0 ≤ PI.s₁ ε₀) (hC0 : 0 ≤ C0) (ht0 : ∀ N, t0 N = C0 * Real.log N)
    {N : ℕ} (hN : 1 ≤ N) : (PI.m3Of ε₀ N : ℝ) ≤ C0 * Real.log N / LA.K.T := by
  have hT : 0 < LA.K.T := by linarith [LA.K.one_le_T]
  have hL : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  have hs₂ : 0 ≤ PI.s₂ ε₀ N := by
    unfold PDEInput.s₂; positivity
  have hle : (t0 N - PI.s₂ ε₀ N) / LA.K.T ≤ C0 * Real.log N / LA.K.T := by
    rw [ht0 N]; gcongr; linarith [ht0 N]
  unfold PDEInput.m3Of
  by_cases h : 0 ≤ (t0 N - PI.s₂ ε₀ N) / LA.K.T
  · exact (Nat.floor_le h).trans hle
  · rw [Nat.floor_of_nonpos (not_le.1 h).le]
    simp only [Nat.cast_zero]
    positivity

/-- The lifted angle configuration at time `s` (`ℱ_s`-measurable). -/
def StochasticInputs.xN (SI : StochasticInputs w μ LA tf t0 C0) (N : ℕ) (s : ℝ) (ω : Ω) :
    Fin N → ℝ := (SI.sys N).φ s.toNNReal ω

/-- The configuration `x ↦ μ_N ∈ H^{-1}_d` (when all classes are nonempty). -/
def PDEInput.Φh (N : ℕ) (h : ∀ k, 0 < classCount P w N k) : (Fin N → ℝ) → Hd P :=
  fun x => (empiricalVec (P := P) (w := w) (N := N) x h).toHd P neg_one_lt

/-- The step-2 scheme of the sample point `ω`, as a `RawScheme` (no continuity needed). -/
def PDEInput.r2 (ε₀ : ℝ) (N : ℕ) (h : ∀ k, 0 < classCount P w N k) (ω : Ω) : RawScheme (Hd P) :=
  rawOf LA.pd (PDEInput.Φh (P := P) (w := w) N h) (PI.s₁ ε₀) LA.K.T (LA.n2 ε₀ N)
    (fun _ => PI.θ0) (SI.xN N) ω

/-- The step-3 scheme of `ω`: starts at `s₂` with hint the last phase of step 2. -/
def PDEInput.r3 (ε₀ : ℝ) (N : ℕ) (h : ∀ k, 0 < classCount P w N k) (ω : Ω) : RawScheme (Hd P) :=
  rawOf LA.pd (PDEInput.Φh (P := P) (w := w) N h) (PI.s₂ ε₀ N) (PI.T3 ε₀ N) (PI.m3Of ε₀ N + 1)
    (fun ω => (PI.r2 ε₀ N h ω).psi (LA.n2 ε₀ N)) (SI.xN N) ω

/-- The main scheme of `ω`: starts at `t0 N` with hint the phase at the start of the last block of
step 3. -/
def PDEInput.rM (ε₀ : ℝ) (N : ℕ) (h : ∀ k, 0 < classCount P w N k) (ω : Ω) : RawScheme (Hd P) :=
  rawOf LA.pd (PDEInput.Φh (P := P) (w := w) N h) (t0 N) LA.K.T (nfN LA.K.T tf t0 N)
    (fun ω => (PI.r3 ε₀ N h ω).psi (PI.m3Of ε₀ N)) (SI.xN N) ω

open Classical in
/-- **The phases `ψ_{n-1}`** of §2.6: *by definition* the phases of the main scheme (built from the
particle path through steps 2 and 3), once `s₂ + T ≤ t0 N` (so that the grids glue) and all classes
are nonempty; `0` otherwise. These are defined for every `ω` (no continuity guard), hence
measurable (`PhasesMeas.lean`). -/
def PDEInput.ψn (ε₀ : ℝ) (N : ℕ) (i : ℕ) (ω : Ω) : ℝ :=
  if h : (∀ k, 0 < classCount P w N k) ∧ PI.s₂ ε₀ N + LA.K.T ≤ t0 N then
    (PI.rM ε₀ N h.1 ω).psi i
  else 0

open Classical in
/-- The phases of the step-2 scheme. -/
def PDEInput.ψ2n (ε₀ : ℝ) (N : ℕ) (i : ℕ) (ω : Ω) : ℝ :=
  if h : ∀ k, 0 < classCount P w N k then (PI.r2 ε₀ N h ω).psi i else 0

open Classical in
/-- The phases of the step-3 scheme. -/
def PDEInput.ψ3n (ε₀ : ℝ) (N : ℕ) (i : ℕ) (ω : Ω) : ℝ :=
  if h : ∀ k, 0 < classCount P w N k then (PI.r3 ε₀ N h ω).psi i else 0

end Phases

/-- The step-2 scheme along the path of `ω`. -/
abbrev PDEInput.sch2 {Ω : Type*} [m : MeasurableSpace Ω] {δ r : ℝ} {hr : SelfCons P δ r} {w : ℕ → Idx P.d}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {LA : LinearAt P δ r hr} {tf : ℝ} {t0 : ℕ → ℝ}
    {C0 : ℝ} {SI : StochasticInputs w μ LA tf t0 C0} (PI : PDEInput SI) (ε₀ : ℝ) (N : ℕ)
    (path : ℝ → Hd P) (hc : Continuous path) : Scheme (Hd P) :=
  pathS2 LA PI.θ0 (PI.s₁ ε₀) (LA.n2 ε₀ N) path hc

/-- The step-3 scheme along the path of `ω`. -/
abbrev PDEInput.sch3 {Ω : Type*} [m : MeasurableSpace Ω] {δ r : ℝ} {hr : SelfCons P δ r} {w : ℕ → Idx P.d}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {LA : LinearAt P δ r hr} {tf : ℝ} {t0 : ℕ → ℝ}
    {C0 : ℝ} {SI : StochasticInputs w μ LA tf t0 C0} (PI : PDEInput SI) (ε₀ : ℝ) (N : ℕ)
    (path : ℝ → Hd P) (hc : Continuous path) : Scheme (Hd P) :=
  pathS3 LA PI.θ0 (PI.s₁ ε₀) (LA.n2 ε₀ N) (PI.m3Of ε₀ N) (PI.T3 ε₀ N) (PI.le_T3 ε₀ N) path hc

/-- The main scheme along the path of `ω`. -/
abbrev PDEInput.schM {Ω : Type*} [m : MeasurableSpace Ω] {δ r : ℝ} {hr : SelfCons P δ r} {w : ℕ → Idx P.d}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {LA : LinearAt P δ r hr} {tf : ℝ} {t0 : ℕ → ℝ}
    {C0 : ℝ} {SI : StochasticInputs w μ LA tf t0 C0} (PI : PDEInput SI) (ε₀ : ℝ) (N : ℕ)
    (path : ℝ → Hd P) (hc : Continuous path) : Scheme (Hd P) :=
  pathSM LA PI.θ0 (PI.s₁ ε₀) (LA.n2 ε₀ N) (PI.m3Of ε₀ N) (PI.T3 ε₀ N) (PI.le_T3 ε₀ N) (t0 N)
    (nfN LA.K.T tf t0 N) path hc

lemma PDEInput.muN_eq {Ω : Type*} [m : MeasurableSpace Ω] {δ r : ℝ} {hr : SelfCons P δ r} {w : ℕ → Idx P.d}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {LA : LinearAt P δ r hr} {tf : ℝ} {t0 : ℕ → ℝ}
    {C0 : ℝ} {SI : StochasticInputs w μ LA tf t0 C0} (N : ℕ) (h : ∀ k, 0 < classCount P w N k)
    (s : ℝ) (ω : Ω) : muN (SI.sys N) s ω = PDEInput.Φh (P := P) (w := w) N h (SI.xN N s ω) := by
  unfold muN PDEInput.Φh StochasticInputs.xN
  rw [dif_pos h]

/-- Raw and scheme versions of step 2 agree along the particle path. -/
lemma PDEInput.sch2_toRaw {Ω : Type*} [m : MeasurableSpace Ω] {δ r : ℝ} {hr : SelfCons P δ r} {w : ℕ → Idx P.d}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {LA : LinearAt P δ r hr} {tf : ℝ} {t0 : ℕ → ℝ}
    {C0 : ℝ} {SI : StochasticInputs w μ LA tf t0 C0} (PI : PDEInput SI) (ε₀ : ℝ) (N : ℕ) (ω : Ω)
    (h : ∀ k, 0 < classCount P w N k) (hc : Continuous fun s : ℝ => muN (SI.sys N) s ω) :
    (PI.sch2 ε₀ N _ hc).toRaw = PI.r2 ε₀ N h ω :=
  RawScheme.ext' rfl rfl rfl rfl rfl (funext fun s => PDEInput.muN_eq N h s ω)

lemma PDEInput.sch3_toRaw {Ω : Type*} [m : MeasurableSpace Ω] {δ r : ℝ} {hr : SelfCons P δ r} {w : ℕ → Idx P.d}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {LA : LinearAt P δ r hr} {tf : ℝ} {t0 : ℕ → ℝ}
    {C0 : ℝ} {SI : StochasticInputs w μ LA tf t0 C0} (PI : PDEInput SI) (ε₀ : ℝ) (N : ℕ) (ω : Ω)
    (h : ∀ k, 0 < classCount P w N k) (hc : Continuous fun s : ℝ => muN (SI.sys N) s ω) :
    (PI.sch3 ε₀ N _ hc).toRaw = PI.r3 ε₀ N h ω := by
  have h2 : (PI.sch2 ε₀ N _ hc).psi (LA.n2 ε₀ N) = (PI.r2 ε₀ N h ω).psi (LA.n2 ε₀ N) := by
    rw [← PI.sch2_toRaw ε₀ N ω h hc, Scheme.psi_toRaw]
  exact RawScheme.ext' rfl rfl rfl rfl h2 (funext fun s => PDEInput.muN_eq N h s ω)

lemma PDEInput.schM_toRaw {Ω : Type*} [m : MeasurableSpace Ω] {δ r : ℝ} {hr : SelfCons P δ r} {w : ℕ → Idx P.d}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {LA : LinearAt P δ r hr} {tf : ℝ} {t0 : ℕ → ℝ}
    {C0 : ℝ} {SI : StochasticInputs w μ LA tf t0 C0} (PI : PDEInput SI) (ε₀ : ℝ) (N : ℕ) (ω : Ω)
    (h : ∀ k, 0 < classCount P w N k) (hc : Continuous fun s : ℝ => muN (SI.sys N) s ω) :
    (PI.schM ε₀ N _ hc).toRaw = PI.rM ε₀ N h ω := by
  have h2 : (PI.sch3 ε₀ N _ hc).psi (PI.m3Of ε₀ N) = (PI.r3 ε₀ N h ω).psi (PI.m3Of ε₀ N) := by
    rw [← PI.sch3_toRaw ε₀ N ω h hc, Scheme.psi_toRaw]
  exact RawScheme.ext' rfl rfl rfl rfl h2 (funext fun s => PDEInput.muN_eq N h s ω)

/-- The phases of step 2 are `PI.ψ2n` (by definition). -/
theorem PDEInput.sch2_psi {Ω : Type*} [m : MeasurableSpace Ω] {δ r : ℝ} {hr : SelfCons P δ r} {w : ℕ → Idx P.d}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {LA : LinearAt P δ r hr} {tf : ℝ} {t0 : ℕ → ℝ}
    {C0 : ℝ} {SI : StochasticInputs w μ LA tf t0 C0} (PI : PDEInput SI) (ε₀ : ℝ) (N : ℕ) (ω : Ω)
    (h : ∀ k, 0 < classCount P w N k) (hc : Continuous fun s : ℝ => muN (SI.sys N) s ω) (i : ℕ) :
    (PI.sch2 ε₀ N _ hc).psi i = PI.ψ2n ε₀ N i ω := by
  unfold PDEInput.ψ2n
  rw [dif_pos h, ← PI.sch2_toRaw ε₀ N ω h hc, Scheme.psi_toRaw]

theorem PDEInput.sch3_psi {Ω : Type*} [m : MeasurableSpace Ω] {δ r : ℝ} {hr : SelfCons P δ r} {w : ℕ → Idx P.d}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {LA : LinearAt P δ r hr} {tf : ℝ} {t0 : ℕ → ℝ}
    {C0 : ℝ} {SI : StochasticInputs w μ LA tf t0 C0} (PI : PDEInput SI) (ε₀ : ℝ) (N : ℕ) (ω : Ω)
    (h : ∀ k, 0 < classCount P w N k) (hc : Continuous fun s : ℝ => muN (SI.sys N) s ω) (i : ℕ) :
    (PI.sch3 ε₀ N _ hc).psi i = PI.ψ3n ε₀ N i ω := by
  unfold PDEInput.ψ3n
  rw [dif_pos h, ← PI.sch3_toRaw ε₀ N ω h hc, Scheme.psi_toRaw]

/-- The phases of the main scheme are `PI.ψn` (by definition), once the grids glue. -/
theorem PDEInput.schM_psi {Ω : Type*} [m : MeasurableSpace Ω] {δ r : ℝ} {hr : SelfCons P δ r} {w : ℕ → Idx P.d}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {LA : LinearAt P δ r hr} {tf : ℝ} {t0 : ℕ → ℝ}
    {C0 : ℝ} {SI : StochasticInputs w μ LA tf t0 C0} (PI : PDEInput SI) (ε₀ : ℝ) (N : ℕ) (ω : Ω)
    (hpos : ∀ k, 0 < classCount P w N k) (hφ : Continuous fun s : ℝ≥0 => (SI.sys N).φ s ω)
    (hlarge : PI.s₂ ε₀ N + LA.K.T ≤ t0 N) (i : ℕ) :
    (PI.schM ε₀ N _ (continuous_muN_of_continuous_path (SI.sys N) ω hpos hφ)).psi i =
      PI.ψn ε₀ N i ω := by
  unfold PDEInput.ψn
  rw [dif_pos ⟨hpos, hlarge⟩, ← PI.schM_toRaw ε₀ N ω hpos, Scheme.psi_toRaw]

/-! ## `PathRealisation` -/

/-- **Residual of one sample point, after D4.** The mild equation, `W`, `R`, `Z` and `hUint` are
built (`StopBounds.toStopRes`); what remains are the bounds `StopBounds` of the three schemes. The
time grid is now by definition (`PDEInput.s₂`, `m3Of`, `T3`, `T3_spec`). -/
structure PathResidual {Ω : Type*} [m : MeasurableSpace Ω] {δ r : ℝ} {hr : SelfCons P δ r} {w : ℕ → Idx P.d}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {LA : LinearAt P δ r hr} {tf : ℝ} {t0 : ℕ → ℝ}
    {C0 : ℝ} {SI : StochasticInputs w μ LA tf t0 C0} (PI : PDEInput SI) (ε₀ : ℝ) (N : ℕ)
    (ω : Ω) (Dk : MildDict LA (SI.sys N))
    (hφ : Continuous fun s : ℝ≥0 => (SI.sys N).φ s ω) : Prop where
  B2 : StopBounds Dk ω (etaN N)
    (PI.sch2 ε₀ N _ (continuous_muN_of_continuous_path (SI.sys N) ω Dk.hpos hφ)) le_rfl
  B3 : StopBounds Dk ω (etaN N)
    (PI.sch3 ε₀ N _ (continuous_muN_of_continuous_path (SI.sys N) ω Dk.hpos hφ)) (PI.le_T3 ε₀ N)
  B : StopBounds Dk ω (etaN N)
    (PI.schM ε₀ N _ (continuous_muN_of_continuous_path (SI.sys N) ω Dk.hpos hφ)) le_rfl

/-- A residual yields the full `PathwiseData` (once `s₂ + T ≤ t0 N`, which holds for large `N`). -/
def PathResidual.toData {Ω : Type*} [m : MeasurableSpace Ω] {δ r : ℝ} {hr : SelfCons P δ r} {w : ℕ → Idx P.d}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {LA : LinearAt P δ r hr} {tf : ℝ} {t0 : ℕ → ℝ}
    {C0 : ℝ} {SI : StochasticInputs w μ LA tf t0 C0} {PI : PDEInput SI} {ε₀ : ℝ} {N : ℕ}
    {ω : Ω} {Dk : MildDict LA (SI.sys N)} {hφ : Continuous fun s : ℝ≥0 => (SI.sys N).φ s ω}
    (X : PathResidual PI ε₀ N ω Dk hφ) (hN : 0 < N)
    (hxi : ∀ k, |xi P w N k| ≤ (N : ℝ) ^ zeta) (hlarge : PI.s₂ ε₀ N + LA.K.T ≤ t0 N) :
    PathwiseData PI (PI.ψn ε₀) ε₀ N ω where
  S2 := _
  S3 := _
  S := _
  hT3 := PI.le_T3 ε₀ N
  hT3' := (PI.T3_spec ε₀ N hlarge).2.1
  Dt2 := (X.B2.toStopRes hN hxi (fun _ => rfl) (fun ψ => LA.pd_q ψ) hφ).toData
  Dt3 := (X.B3.toStopRes hN hxi (fun _ => rfl) (fun ψ => LA.pd_q ψ) hφ).toData
  Dt := (X.B.toStopRes hN hxi (fun _ => rfl) (fun ψ => LA.pd_q ψ) hφ).toData
  hP2 := rfl
  hP3 := rfl
  hP := rfl
  hμ2 := fun _ => rfl
  hμ3 := fun _ => rfl
  hμ := fun _ => rfl
  ht2 := rfl
  ht3 := rfl
  ht := by
    have h := (PI.T3_spec ε₀ N hlarge).2.2
    simp only [Scheme.Tn, pathScheme, pathS2, pathS3, pathSM, Nat.add_sub_cancel]
    unfold PDEInput.s₂ at h
    linarith
  ht0 := rfl
  hnf2 := rfl
  hnf3 := Nat.le_add_left 1 _
  hnfS := rfl
  ha2 := rfl
  ha3 := rfl
  ha := rfl
  hS0id := fun _ _ _ _ _ _ => rfl
  hUid := fun _ _ _ _ _ _ => rfl
  hUint := (X.B.toStopRes hN hxi (fun _ => rfl) (fun ψ => LA.pd_q ψ) hφ).hUint
  hD := fun _ _ _ => rfl
  hψ := fun i _ => PI.schM_psi ε₀ N ω Dk.hpos hφ hlarge i
  hZ := fun n h1 hnf hn => by
    show blkZ (LA := LA) (sys := SI.sys N) _ ω n _ = _
    unfold blkZ StochasticInputs.Zn ZnOf blockNoiseA frameNoise
    rw [min_eq_left hn, PI.schM_psi ε₀ N ω Dk.hpos hφ hlarge (n - 1)]
    rfl

end Kuramoto
