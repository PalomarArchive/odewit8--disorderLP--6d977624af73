module

public import KuramotoLean.MainTheorem
public import KuramotoLean.Basis
public import KuramotoLean.MildEquation

/-!
# Conditioning of the block noise (WP6): `hz`, `hL2`, `hcen`, `hvar`

Luçon–Poquet, arXiv:1505.00497, §5.2 (Doob step) and Le Gall, ch. 3.
-/

@[expose] public section

noncomputable section

namespace Kuramoto

open Set MeasureTheory Real Filter Topology
open scoped NNReal ENNReal

variable {P : Params}

namespace Ito

variable {δ : ℝ} {w : ℕ → Idx P.d} {N : ℕ}

/-- The single-particle martingale part only sees `g` through its derivatives: replacing `g` by
`g + c(s)` (with `c` depending on time only, on `[0,t]`) does not change `partMart`. -/
lemma partMart_of_const {g g' : ℝ → ℝ → ℝ} (hg : ContDiff ℝ 2 (Function.uncurry g))
    (hg' : ContDiff ℝ 2 (Function.uncurry g')) {t : ℝ≥0}
    (hconst : ∀ s ∈ Icc (0 : ℝ) t, ∀ θ, g' s θ - g s θ = g' s 0 - g s 0)
    {x : ℝ≥0 → Fin N → ℝ} (hx : Continuous x) (j : Fin N) :
    partMart P δ w N g' x j t = partMart P δ w N g x j t := by
  set c : ℝ → ℝ := fun s => g' s 0 - g s 0 with hc
  set c' : ℝ → ℝ := fun s => dt g' s 0 - dt g s 0 with hc'
  have hcd : ∀ s, HasDerivAt c (c' s) s := fun s =>
    (hasDerivAt_g_t hg' s 0).sub (hasDerivAt_g_t hg s 0)
  have hc'cont : Continuous c' := by
    have h1 := continuous_dt hg'
    have h2 := continuous_dt hg
    exact (h1.comp (continuous_id.prodMk continuous_const)).sub
      (h2.comp (continuous_id.prodMk continuous_const))
  have ht0 : (0 : ℝ) ≤ t := t.2
  -- derivative in time
  have hdt : ∀ s ∈ Ioo (0 : ℝ) t, ∀ θ, dt g' s θ = dt g s θ + c' s := by
    intro s hs θ
    have hev : (fun u => g' u θ - g u θ) =ᶠ[nhds s] c := by
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with u hu
      exact hconst u (Ioo_subset_Icc_self hu) θ
    have h1 : HasDerivAt (fun u => g' u θ - g u θ) (dt g' s θ - dt g s θ) s :=
      (hasDerivAt_g_t hg' s θ).sub (hasDerivAt_g_t hg s θ)
    have h2 := (hcd s).congr_of_eventuallyEq hev
    have := h1.unique h2
    linarith
  have hdθ : ∀ s ∈ Icc (0 : ℝ) t, g' s = fun θ => g s θ + c s := by
    intro s hs
    funext θ
    have := hconst s hs θ
    simp only [hc]; linarith
  have hdθ1 : ∀ s ∈ Icc (0 : ℝ) t, dθ g' s = dθ g s := by
    intro s hs
    funext θ
    simp only [dθ]
    rw [hdθ s hs]
    exact deriv_add_const _
  have hdθθ : ∀ s ∈ Icc (0 : ℝ) t, dθθ g' s = dθθ g s := by
    intro s hs
    funext θ
    have e : _root_.deriv (g' s) = _root_.deriv (g s) := hdθ1 s hs
    simp only [dθθ]
    rw [e]
  have hgi : ∀ s ∈ Ioo (0 : ℝ) t, genInt P δ w N g' x j s = genInt P δ w N g x j s + c' s := by
    intro s hs
    have e1 := hdθ1 s (Ioo_subset_Icc_self hs)
    have e2 := hdθθ s (Ioo_subset_Icc_self hs)
    unfold genInt
    rw [hdt s hs, e1, e2]
    ring_nf
  have i1 := (continuous_genInt (P := P) (δ := δ) (w := w) hg hx j).intervalIntegrable
    (μ := volume) 0 (t : ℝ)
  have i2 := hc'cont.intervalIntegrable (μ := volume) 0 (t : ℝ)
  have hint : ∫ s in (0 : ℝ)..t, genInt P δ w N g' x j s =
      (∫ s in (0 : ℝ)..t, genInt P δ w N g x j s) + (c t - c 0) := by
    have hftc : ∫ s in (0 : ℝ)..t, c' s = c t - c 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hcd s) i2
    have hcong : ∫ s in (0 : ℝ)..t, genInt P δ w N g' x j s =
        ∫ s in (0 : ℝ)..t, (genInt P δ w N g x j s + c' s) := by
      rw [intervalIntegral.integral_of_le ht0, intervalIntegral.integral_of_le ht0,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_congr_fun measurableSet_Ioo fun s hs => hgi s hs
    rw [hcong, intervalIntegral.integral_add i1 i2, hftc]
  unfold partMart
  have hct : g' t (x t j) - g t (x t j) = c t := hconst t ⟨ht0, le_rfl⟩ _
  have hc0 : g' 0 (x 0 j) - g 0 (x 0 j) = c 0 := hconst 0 ⟨le_rfl, ht0⟩ _
  rw [hint]
  linarith

lemma martPath_of_const {F F' : ℝ → Idx P.d → ℝ → ℝ}
    (hF : ∀ k, ContDiff ℝ 2 (Function.uncurry fun t θ => F t k θ))
    (hF' : ∀ k, ContDiff ℝ 2 (Function.uncurry fun t θ => F' t k θ)) {t : ℝ≥0}
    (hconst : ∀ k, ∀ s ∈ Icc (0 : ℝ) t, ∀ θ, F' s k θ - F s k θ = F' s k 0 - F s k 0)
    {x : ℝ≥0 → Fin N → ℝ} (hx : Continuous x) :
    martPath P δ w N F' x t = martPath P δ w N F x t := by
  unfold martPath
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  exact Finset.sum_congr rfl fun j _ => partMart_of_const (hF k) (hF' k) (hconst k) hx j

end Ito

namespace Moments

variable {δ r : ℝ} {hr : SelfCons P δ r} {V : V0Data P δ r} {w : ℕ → Idx P.d} {N : ℕ} {I : LinearInputsFor P δ r hr V}
  (A : AdjSmooth I)

/-- **Homogeneity of the noise functional**: `Z_t(c h) = c Z_t(h)` along continuous paths
(`e^{τL*}` is linear modulo functions constant in `θ`, which `M^F` does not see). -/
theorem Zpath_smul {h : Idx P.d → ℝ → ℝ} (hh : SmoothPer P h) (c : ℝ) (t : ℝ≥0)
    {x : ℝ≥0 → Fin N → ℝ} (hx : Continuous x) :
    Zpath A w (fun k θ => c * h k θ) t x = c * Zpath A w h t x := by
  have hch : SmoothPer P (fun k θ => c * h k θ) := fun k => (hh k).const_mul c
  have h1 := A.isTestVec_Fadj hch (t : ℝ)
  have h0 := A.isTestVec_Fadj hh (t : ℝ)
  have hcomb := Ito.martPath_comb (P := P) (δ := δ) (w := w) (N := N) (F := A.Fadj h t)
    (G := A.Fadj h t) (fun k => (h0 k).1) (fun k => (h0 k).1) c 0 hx t
  have hF2 : ∀ k, ContDiff ℝ 2 (Function.uncurry fun s θ =>
      (fun s k θ => c * A.Fadj h t s k θ + 0 * A.Fadj h t s k θ) s k θ) := fun k =>
    ((contDiff_const.mul (h0 k).1).add (contDiff_const.mul (h0 k).1))
  have heq : Ito.martPath P δ w N (A.Fadj (fun k θ => c * h k θ) t) x t =
      Ito.martPath P δ w N (fun s k θ => c * A.Fadj h t s k θ + 0 * A.Fadj h t s k θ) x t := by
    refine Ito.martPath_of_const (F := fun s k θ => c * A.Fadj h t s k θ + 0 * A.Fadj h t s k θ)
      (F' := A.Fadj (fun k θ => c * h k θ) t) hF2 (fun k => (h1 k).1) ?_ hx
    intro k s hs θ
    set D : ℝ → ℝ := fun θ => A.Fadj (fun k θ => c * h k θ) t s k θ -
      (c * A.Fadj h t s k θ + 0 * A.Fadj h t s k θ) with hD
    have hτ : 0 ≤ (t : ℝ) - s := sub_nonneg.2 hs.2
    have hlin := A.dθ_lin hh hh c 0 hτ k
    have hrew : (fun k θ => c * h k θ + 0 * h k θ) = (fun k θ => c * h k θ) := by
      funext k θ; ring
    rw [hrew] at hlin
    have hdiff1 : Differentiable ℝ (fun θ => A.adjFun h ((t : ℝ) - s) k θ) :=
      fun θ => ((A.smoothPer_adjFun hh _ k).cd 1).differentiable (by norm_num) θ
    have hdiff2 : Differentiable ℝ (fun θ => A.adjFun (fun k θ => c * h k θ) ((t : ℝ) - s) k θ) :=
      fun θ => ((A.smoothPer_adjFun hch _ k).cd 1).differentiable (by norm_num) θ
    have hD' : ∀ θ, _root_.deriv D θ = 0 := by
      intro θ
      have hd := (hdiff2 θ).hasDerivAt.sub
        (((hdiff1 θ).hasDerivAt.const_mul c).add ((hdiff1 θ).hasDerivAt.const_mul 0))
      have e1 : _root_.deriv D θ = _root_.deriv (fun θ => A.adjFun (fun k θ => c * h k θ) ((t : ℝ) - s) k θ) θ -
          (c * _root_.deriv (fun θ => A.adjFun h ((t : ℝ) - s) k θ) θ +
            0 * _root_.deriv (fun θ => A.adjFun h ((t : ℝ) - s) k θ) θ) := hd.deriv
      have : _root_.deriv (fun θ => A.adjFun (fun k θ => c * h k θ) ((t : ℝ) - s) k θ) θ =
          c * _root_.deriv (fun θ => A.adjFun h ((t : ℝ) - s) k θ) θ := by
        simpa [Ito.dθ] using hlin θ
      rw [e1, this]; ring
    have hDd : Differentiable ℝ D := by
      refine (hdiff2.sub ((hdiff1.const_mul c).add (hdiff1.const_mul 0)))
    have := is_const_of_deriv_eq_zero hDd hD' θ 0
    simpa [hD] using this
  have hF1 : A.Fadj (fun k θ => c * h k θ) t = A.Fadj (fun k θ => c * h k θ) t := rfl
  unfold Zpath
  rw [heq, hcomb]; ring

end Moments



/-! ## The Hilbert-space noise in the cos/sin basis -/

section noiseBasis

/-- The Hilbert basis `stdBasis` of `Hd P`. -/
def hbasis : HilbertBasis ℕ ℝ (Hd P) := HilbertBasis.mk stdBasis_hon stdBasis_htot

lemma hbasis_apply (l : ℕ) : (hbasis (P := P)) l = funH P 1 (stdBasis l) (stdBasis_smooth l) := by
  simp [hbasis]

/-- The coordinates `x_l = c_l Z(g_l)` of the noise in the normalised basis. -/
def noiseX (z : (Idx P.d → ℝ → ℝ) → ℝ) (l : ℕ) : ℝ :=
  cBas (bIdxEquiv l : BIdx P) * z (gBas (bIdxEquiv l : BIdx P))

lemma inner_basis_eq (u : Hd P) (l : ℕ) :
    inner ℝ (hbasis (P := P) l) u =
      cBas (bIdxEquiv l : BIdx P) *
        inner ℝ (funH P 1 (gBas (bIdxEquiv l : BIdx P)) (smoothPer_gBas _)) u := by
  rw [hbasis_apply]
  have : funH P 1 (stdBasis l) (stdBasis_smooth l) =
      ((cBas (bIdxEquiv l : BIdx P) : ℝ) : ℂ) • funH P 1 (gBas (bIdxEquiv l : BIdx P))
        (smoothPer_gBas _) := funH_bas _
  rw [this, real_inner_comm, inner_real_smul_Hd, real_inner_comm]

lemma tC_eq_gBas (k : Idx P.d) (n : ℕ) : tC k n = gBas (P := P) (k, n, false) := by
  simp [gBas]

lemma tS_eq_gBas (k : Idx P.d) (n : ℕ) : tS k n = gBas (P := P) (k, n, true) := by
  simp [gBas]

/-- If `u ∈ Hd` has the right coordinates in the basis, `noiseH z = u`. -/
lemma noiseH_of_inner {z : (Idx P.d → ℝ → ℝ) → ℝ} {u : Hd P}
    (hu : ∀ l, inner ℝ (hbasis (P := P) l) u = noiseX z l / (4 * π)) : noiseH z = u := by
  have key : ∀ p : BIdx P, 4 * π * inner ℝ u (funH P 1 (gBas p) (smoothPer_gBas p)) = z (gBas p) := by
    intro p
    have h := hu ((bIdxEquiv (P := P)).symm p)
    rw [inner_basis_eq] at h
    simp only [Equiv.apply_symm_apply, noiseX] at h
    have hc := cBas_ne_zero p
    rw [real_inner_comm] at h
    have hπ : (4 * π) ≠ 0 := by positivity
    field_simp at h
    linarith
  refine noiseH_eq (fun k n => ?_) (fun k n => ?_)
  · have := key (k, n, false)
    simpa [tC_eq_gBas] using this
  · have := key (k, n, true)
    simpa [tS_eq_gBas] using this


lemma coeff_noiseH {z : (Idx P.d → ℝ → ℝ) → ℝ} (hmem : ∀ k, Memℓp (noiseVal z k) 2) (k : Idx P.d)
    (n : ℕ) : Hd.coeff P (-1) (noiseH z) k n = noiseCoeff z k n := by
  have hval : WithLp.ofLp (noiseH z) k n = noiseVal z k n := by
    rw [noiseH_of_mem hmem]
    simp
  unfold Hd.coeff Kuramoto.coeff
  rw [hval]
  have hl : (Real.sqrt (P.lam k) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (P.lam_pos k)).ne'
  have hf : (freq n : ℝ) ≠ 0 := (freq_pos n).ne'
  have hl' : ((Real.sqrt (P.lam k) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hl
  have hf' : ((freq n : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hf
  unfold noiseVal
  simp only [neg_neg, Real.rpow_one]
  push_cast
  field_simp

lemma inner_noiseH_gBas {z : (Idx P.d → ℝ → ℝ) → ℝ} (hmem : ∀ k, Memℓp (noiseVal z k) 2)
    (p : BIdx P) :
    4 * π * inner ℝ (noiseH z) (funH P 1 (gBas p) (smoothPer_gBas p)) = z (gBas p) := by
  obtain ⟨k, n, b⟩ := p
  have hl := P.lam_pos k
  have hπ := Real.pi_pos
  have hc := coeff_noiseH hmem k n
  cases b
  · have e : gBas (P := P) (k, n, false) = tC k n := (tC_eq_gBas k n).symm
    have h1 := inner_funH_tC (noiseH z) k n
    simp only [e]
    rw [h1, hc]
    unfold noiseCoeff
    rw [Complex.div_ofReal_re]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
      Complex.I_im, zero_mul, sub_zero, mul_zero]
    field_simp
    norm_num
  · have e : gBas (P := P) (k, n, true) = tS k n := (tS_eq_gBas k n).symm
    have h1 := inner_funH_tS (noiseH z) k n
    simp only [e]
    rw [h1, hc]
    unfold noiseCoeff
    rw [Complex.div_ofReal_im]
    simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.ofReal_re,
      Complex.I_im, one_mul, zero_add, zero_sub, mul_zero]
    field_simp
    norm_num

lemma inner_noiseH_basis {z : (Idx P.d → ℝ → ℝ) → ℝ} (hmem : ∀ k, Memℓp (noiseVal z k) 2) (l : ℕ) :
    inner ℝ (hbasis (P := P) l) (noiseH z) = noiseX z l / (4 * π) := by
  rw [inner_basis_eq, real_inner_comm]
  have := inner_noiseH_gBas hmem (bIdxEquiv l : BIdx P)
  have hπ : (4 * π) ≠ 0 := by positivity
  rw [noiseX, ← this]
  field_simp

lemma summable_sq_of_mem {z : (Idx P.d → ℝ → ℝ) → ℝ} (hmem : ∀ k, Memℓp (noiseVal z k) 2) :
    Summable fun l => noiseX z l ^ 2 := by
  have h := (hbasis (P := P)).repr (noiseH z)
  have hm : Memℓp (fun l => (hbasis (P := P)).repr (noiseH z) l) 2 := lp.memℓp _
  rw [memℓp_gen_iff (by norm_num)] at hm
  have hs : Summable fun l => (4 * π) ^ 2 * ‖(hbasis (P := P)).repr (noiseH z) l‖ ^ (2 : ℝ≥0∞).toReal :=
    hm.mul_left _
  refine hs.congr fun l => ?_
  rw [HilbertBasis.repr_apply_apply, inner_noiseH_basis hmem]
  simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_two, sq_abs]
  have hπ : (4 * π) ≠ 0 := by positivity
  field_simp

lemma noiseH_of_not_summable {z : (Idx P.d → ℝ → ℝ) → ℝ}
    (hS : ¬ Summable fun l => noiseX z l ^ 2) : noiseH z = 0 := by
  refine noiseH_of_not_mem fun hmem => hS (summable_sq_of_mem hmem)

lemma inner_noiseH_of_summable {z : (Idx P.d → ℝ → ℝ) → ℝ}
    (hS : Summable fun l => noiseX z l ^ 2) (l : ℕ) :
    inner ℝ (hbasis (P := P) l) (noiseH z) = noiseX z l / (4 * π) := by
  have hmem : Memℓp (fun l => noiseX z l / (4 * π)) 2 := by
    rw [memℓp_gen_iff (by norm_num)]
    simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_two, sq_abs, div_pow]
    exact hS.div_const _
  set c : lp (fun _ : ℕ => ℝ) 2 := ⟨_, hmem⟩ with hc
  set u : Hd P := (hbasis (P := P)).repr.symm c with hu
  have hui : ∀ l, inner ℝ (hbasis (P := P) l) u = noiseX z l / (4 * π) := by
    intro l
    rw [← HilbertBasis.repr_apply_apply, hu, LinearIsometryEquiv.apply_symm_apply]
  rw [noiseH_of_inner hui]
  exact hui l

end noiseBasis


/-! ## Probabilistic part: scalar functionals of a random vector with coordinates `x_l` -/

section prob

variable {Ω : Type*}

/-- The data tying a random vector `Y : Ω → Hd P` to its coordinates `x_l/(4π)` in the Hilbert
basis (this is what `noiseH` satisfies, `inner_noiseH_of_summable`, `noiseH_of_not_summable`). -/
structure CoordSpec (Y : Ω → Hd P) (x : ℕ → Ω → ℝ) : Prop where
  zero : ∀ ω, ¬ Summable (fun l => x l ω ^ 2) → Y ω = 0
  coord : ∀ ω, Summable (fun l => x l ω ^ 2) → ∀ l, inner ℝ (hbasis (P := P) l) (Y ω) = x l ω / (4 * π)

lemma coordSpec_noiseH (x : ℕ → Ω → ℝ) (zf : Ω → (Idx P.d → ℝ → ℝ) → ℝ)
    (hx : ∀ ω l, x l ω = noiseX (zf ω) l) : CoordSpec (fun ω => noiseH (zf ω)) x where
  zero ω h := noiseH_of_not_summable (by simpa [hx] using h)
  coord ω h l := by
    have := inner_noiseH_of_summable (z := zf ω) (by simpa [hx] using h) l
    simpa [hx] using this

open Classical in
lemma CoordSpec.inner_eq {Y : Ω → Hd P} {x : ℕ → Ω → ℝ} (hY : CoordSpec Y x) (ω : Ω) (l : ℕ) :
    inner ℝ (hbasis (P := P) l) (Y ω) =
      if Summable (fun l => x l ω ^ 2) then x l ω / (4 * π) else 0 := by
  by_cases h : Summable (fun l => x l ω ^ 2)
  · rw [if_pos h, hY.coord ω h l]
  · rw [if_neg h, hY.zero ω h, inner_zero_right]

lemma CoordSpec.stronglyMeasurable_inner [MeasurableSpace Ω] {Y : Ω → Hd P} {x : ℕ → Ω → ℝ}
    (hY : CoordSpec Y x) (hxm : ∀ l, Measurable (x l)) (v : Hd P) :
    StronglyMeasurable fun ω => inner ℝ v (Y ω) := by
  set S : Set Ω := {ω | Summable (fun l => x l ω ^ 2)} with hS
  have hSm : MeasurableSet S := by
    have : S = {ω | ∃ c, Tendsto (fun k => ∑ l ∈ Finset.range k, x l ω ^ 2) atTop (nhds c)} := by
      ext ω
      simp only [hS, mem_setOf_eq]
      constructor
      · rintro ⟨c, hc⟩
        exact ⟨c, (hasSum_iff_tendsto_nat_of_nonneg (fun _ => sq_nonneg _) c).1 hc⟩
      · rintro ⟨c, hc⟩
        exact ⟨c, (hasSum_iff_tendsto_nat_of_nonneg (fun _ => sq_nonneg _) c).2 hc⟩
    rw [this]
    exact measurableSet_exists_tendsto fun k => Finset.measurable_sum _ fun l _ => (hxm l).pow_const 2
  have hyl : ∀ l, (fun ω => inner ℝ (hbasis (P := P) l) (Y ω)) = S.indicator (fun ω => x l ω / (4 * π)) := by
    intro l; funext ω
    rw [hY.inner_eq]
    by_cases h : ω ∈ S
    · rw [Set.indicator_of_mem h, if_pos (show Summable (fun l => x l ω ^ 2) from h)]
    · rw [Set.indicator_of_notMem h, if_neg (show ¬ Summable (fun l => x l ω ^ 2) from h)]
  have hym : ∀ l, Measurable fun ω => inner ℝ (hbasis (P := P) l) (Y ω) := fun l => by
    rw [hyl]; exact ((hxm l).div_const _).indicator hSm
  have hlim : Tendsto (fun k : ℕ => fun ω => ∑ l ∈ Finset.range k,
      inner ℝ v (hbasis (P := P) l) * inner ℝ (hbasis (P := P) l) (Y ω)) atTop
      (nhds fun ω => inner ℝ v (Y ω)) := by
    refine tendsto_pi_nhds.2 fun ω => ?_
    exact ((hbasis (P := P)).hasSum_inner_mul_inner v (Y ω)).tendsto_sum_nat
  refine (measurable_of_tendsto_metrizable (fun k => ?_) hlim).stronglyMeasurable
  exact Finset.measurable_sum _ fun l _ => (hym l).const_mul _


lemma CoordSpec.norm_sq_le {Y : Ω → Hd P} {x : ℕ → Ω → ℝ} (hY : CoordSpec Y x) (ω : Ω)
    (hS : Summable (fun l => x l ω ^ 2)) :
    Tendsto (fun k => ENNReal.ofReal (∑ l ∈ Finset.range k, x l ω ^ 2 / (4 * π) ^ 2)) atTop
      (nhds (ENNReal.ofReal (‖Y ω‖ ^ 2))) := by
  have h1 := (hbasis (P := P)).hasSum_inner_mul_inner (Y ω) (Y ω)
  have h2 : (fun l => inner ℝ (Y ω) (hbasis (P := P) l) * inner ℝ (hbasis (P := P) l) (Y ω)) =
      fun l => x l ω ^ 2 / (4 * π) ^ 2 := by
    funext l
    rw [real_inner_comm, hY.coord ω hS l]
    ring
  rw [h2, real_inner_self_eq_norm_sq] at h1
  exact (ENNReal.tendsto_ofReal h1.tendsto_sum_nat)

lemma CoordSpec.lintegral_inner_sq_le [MeasurableSpace Ω] {μ : Measure Ω} {Y : Ω → Hd P}
    {x : ℕ → Ω → ℝ} (hY : CoordSpec Y x) (hxm : ∀ l, Measurable (x l)) {C : ℝ}
    (hL2 : ∀ k, ∫⁻ ω, ENNReal.ofReal (∑ l ∈ Finset.range k, x l ω ^ 2) ∂μ ≤ ENNReal.ofReal C)
    (u : Hd P) :
    ∫⁻ ω, ENNReal.ofReal (inner ℝ u (Y ω) ^ 2) ∂μ ≤
      ENNReal.ofReal (‖u‖ ^ 2 * C / (4 * π) ^ 2) := by
  have hπ : 0 < (4 * π) ^ 2 := by positivity
  set F : ℕ → Ω → ℝ≥0∞ := fun k ω => ENNReal.ofReal (‖u‖ ^ 2 / (4 * π) ^ 2 *
    ∑ l ∈ Finset.range k, x l ω ^ 2) with hF
  have hFm : ∀ k, Measurable (F k) := fun k =>
    (((Finset.measurable_sum _ fun l _ => (hxm l).pow_const 2).const_mul _)).ennreal_ofReal
  have hpt : ∀ ω, ENNReal.ofReal (inner ℝ u (Y ω) ^ 2) ≤ liminf (fun k => F k ω) atTop := by
    intro ω
    by_cases hS : Summable (fun l => x l ω ^ 2)
    · have ht := hY.norm_sq_le ω hS
      have hFt : Tendsto (fun k => F k ω) atTop (nhds (ENNReal.ofReal (‖u‖ ^ 2 * ‖Y ω‖ ^ 2))) := by
        have : (fun k => F k ω) = fun k => ENNReal.ofReal (‖u‖ ^ 2) *
            ENNReal.ofReal (∑ l ∈ Finset.range k, x l ω ^ 2 / (4 * π) ^ 2) := by
          funext k
          rw [hF]; simp only
          rw [← ENNReal.ofReal_mul (by positivity), ← Finset.sum_div]
          congr 1; ring
        rw [this]
        have h3 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (‖u‖ ^ 2)) ht
          (Or.inr ENNReal.ofReal_ne_top)
        rwa [← ENNReal.ofReal_mul (by positivity)] at h3
      rw [hFt.liminf_eq]
      refine ENNReal.ofReal_le_ofReal ?_
      calc inner ℝ u (Y ω) ^ 2 = |inner ℝ u (Y ω)| ^ 2 := (sq_abs _).symm
        _ ≤ (‖u‖ * ‖Y ω‖) ^ 2 := by gcongr; exact abs_real_inner_le_norm _ _
        _ = _ := by ring
    · rw [hY.zero ω hS, inner_zero_right]
      simp
  calc ∫⁻ ω, ENNReal.ofReal (inner ℝ u (Y ω) ^ 2) ∂μ
      ≤ ∫⁻ ω, liminf (fun k => F k ω) atTop ∂μ := lintegral_mono hpt
    _ ≤ liminf (fun k => ∫⁻ ω, F k ω ∂μ) atTop := lintegral_liminf_le hFm
    _ ≤ ENNReal.ofReal (‖u‖ ^ 2 * C / (4 * π) ^ 2) := by
      refine (liminf_le_limsup).trans (limsup_le_of_le (by isBoundedDefault)
        (Eventually.of_forall fun k => ?_))
      have : ∫⁻ ω, F k ω ∂μ = ENNReal.ofReal (‖u‖ ^ 2 / (4 * π) ^ 2) *
          ∫⁻ ω, ENNReal.ofReal (∑ l ∈ Finset.range k, x l ω ^ 2) ∂μ := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun ω => ?_
        rw [hF]; simp only
        rw [ENNReal.ofReal_mul (by positivity)]
      rw [this]
      calc _ ≤ ENNReal.ofReal (‖u‖ ^ 2 / (4 * π) ^ 2) * ENNReal.ofReal C := by gcongr; exact hL2 k
        _ = _ := by rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring


lemma ae_summable_sq [MeasurableSpace Ω] {μ : Measure Ω} {x : ℕ → Ω → ℝ}
    (hxm : ∀ l, Measurable (x l)) {C : ℝ}
    (hL2 : ∀ k, ∫⁻ ω, ENNReal.ofReal (∑ l ∈ Finset.range k, x l ω ^ 2) ∂μ ≤ ENNReal.ofReal C) :
    ∀ᵐ ω ∂μ, Summable (fun l => x l ω ^ 2) := by
  set G : ℕ → Ω → ℝ≥0∞ := fun k ω => ENNReal.ofReal (∑ l ∈ Finset.range k, x l ω ^ 2) with hG
  have hGm : ∀ k, Measurable (G k) := fun k =>
    (Finset.measurable_sum _ fun l _ => (hxm l).pow_const 2).ennreal_ofReal
  have hlim : ∫⁻ ω, liminf (fun k => G k ω) atTop ∂μ ≤ ENNReal.ofReal C := by
    refine (lintegral_liminf_le hGm).trans ?_
    exact (liminf_le_limsup).trans (limsup_le_of_le (by isBoundedDefault)
      (Eventually.of_forall hL2))
  have hae := ae_lt_top (Measurable.liminf hGm) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hlim)
  filter_upwards [hae] with ω hω
  set L := liminf (fun k => G k ω) atTop with hL
  have hlt : L < L + 1 := ENNReal.lt_add_right hω.ne one_ne_zero
  have hfreq := Filter.frequently_lt_of_liminf_lt (by isBoundedDefault) hlt
  have hb : L + 1 ≠ ⊤ := ENNReal.add_ne_top.2 ⟨hω.ne, ENNReal.one_ne_top⟩
  refine summable_of_sum_range_le (c := (L + 1).toReal) (fun _ => sq_nonneg _) fun n => ?_
  obtain ⟨k, hk, hGk⟩ := hfreq.forall_exists_of_atTop n
  have h1 : ∑ l ∈ Finset.range n, x l ω ^ 2 ≤ ∑ l ∈ Finset.range k, x l ω ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk) (fun _ _ _ => sq_nonneg _)
  have h2 : ∑ l ∈ Finset.range k, x l ω ^ 2 ≤ (L + 1).toReal :=
    ((ENNReal.ofReal_lt_iff_lt_toReal (Finset.sum_nonneg fun _ _ => sq_nonneg _) hb).1 hGk).le
  exact h1.trans h2

/-- Integrability and the second moment bound of `⟨u, Y⟩`. -/
lemma CoordSpec.integrable_inner [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : Ω → Hd P} {x : ℕ → Ω → ℝ} (hY : CoordSpec Y x) (hxm : ∀ l, Measurable (x l)) {C : ℝ}
    (hC : 0 ≤ C)
    (hL2 : ∀ k, ∫⁻ ω, ENNReal.ofReal (∑ l ∈ Finset.range k, x l ω ^ 2) ∂μ ≤ ENNReal.ofReal C)
    (u : Hd P) :
    MemLp (fun ω => inner ℝ u (Y ω)) 2 μ ∧
      ∫ ω, inner ℝ u (Y ω) ^ 2 ∂μ ≤ ‖u‖ ^ 2 * C / (4 * π) ^ 2 := by
  have hmeas := hY.stronglyMeasurable_inner hxm u
  have hl := hY.lintegral_inner_sq_le hxm hL2 u
  have hsq : Integrable (fun ω => inner ℝ u (Y ω) ^ 2) μ := by
    refine ⟨(hmeas.pow 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => sq_nonneg _)]
    exact lt_of_le_of_lt hl ENNReal.ofReal_lt_top
  refine ⟨(memLp_two_iff_integrable_sq hmeas.aestronglyMeasurable).2 hsq, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _)
    hsq.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hl

/-- **Centering of scalar functionals of the random vector `Y`.** If every coordinate `x_l` is
centred on the set `A`, so is `⟨v, Y⟩`, for every fixed `v ∈ Hd`. -/
lemma CoordSpec.setIntegral_inner_eq_zero [m : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : Ω → Hd P} {x : ℕ → Ω → ℝ} (hY : CoordSpec Y x)
    (hxm : ∀ l, Measurable (x l)) (hxi : ∀ l, Integrable (x l) μ) {C : ℝ} (hC : 0 ≤ C)
    (hL2 : ∀ k, ∫⁻ ω, ENNReal.ofReal (∑ l ∈ Finset.range k, x l ω ^ 2) ∂μ ≤ ENNReal.ofReal C)
    {A : Set Ω} (hA : ∀ l, ∫ ω in A, x l ω ∂μ = 0) (v : Hd P) :
    ∫ ω in A, inner ℝ v (Y ω) ∂μ = 0 := by
  have hae := ae_summable_sq hxm hL2
  set b := hbasis (P := P) with hb
  set vk : ℕ → Hd P := fun k => ∑ l ∈ Finset.range k, inner ℝ (b l) v • b l with hvk
  have hk : ∀ k, ∫ ω in A, inner ℝ (vk k) (Y ω) ∂μ = 0 := by
    intro k
    have e : ∀ᵐ ω ∂μ, inner ℝ (vk k) (Y ω) =
        ∑ l ∈ Finset.range k, (inner ℝ (b l) v / (4 * π)) * x l ω := by
      filter_upwards [hae] with ω hω
      rw [hvk]; simp only
      rw [sum_inner]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [real_inner_smul_left, hY.coord ω hω l]
      ring
    rw [integral_congr_ae (ae_restrict_of_ae e), integral_finsetSum _
      (fun l _ => ((hxi l).const_mul _).integrableOn)]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [integral_const_mul, hA l, mul_zero]
  have hD : Tendsto (fun k => ‖v - vk k‖ ^ 2 * C / (4 * π) ^ 2) atTop (nhds 0) := by
    have h1 : HasSum (fun i => b.repr v i • b i) v := b.hasSum_repr v
    have h2 : Tendsto vk atTop (nhds v) := by
      have := h1.tendsto_sum_nat
      simpa [hvk, HilbertBasis.repr_apply_apply] using this
    have h3 : Tendsto (fun k => ‖v - vk k‖) atTop (nhds 0) := by
      have := (tendsto_iff_norm_sub_tendsto_zero.1 h2)
      simpa [norm_sub_rev] using this
    have h4 := ((h3.pow 2).mul_const C).div_const ((4 * π) ^ 2)
    simpa using h4
  have hcle : ∀ k, (|∫ ω in A, inner ℝ v (Y ω) ∂μ|) ^ 2 ≤ ‖v - vk k‖ ^ 2 * C / (4 * π) ^ 2 := by
    intro k
    set c := |∫ ω in A, inner ℝ v (Y ω) ∂μ| with hc
    set u := v - vk k with hu
    obtain ⟨hmem, hint⟩ := hY.integrable_inner hxm hC hL2 u
    have hI : Integrable (fun ω => inner ℝ u (Y ω)) μ := hmem.integrable one_le_two
    have hsqI : Integrable (fun ω => inner ℝ u (Y ω) ^ 2) μ := hmem.integrable_sq
    have hz : ∫ ω in A, inner ℝ v (Y ω) ∂μ = ∫ ω in A, inner ℝ u (Y ω) ∂μ := by
      have h0 := hk k
      have hI' : Integrable (fun ω => inner ℝ (vk k) (Y ω)) μ := by
        have := (hY.integrable_inner hxm hC hL2 (vk k)).1
        exact this.integrable one_le_two
      have : ∫ ω in A, inner ℝ v (Y ω) ∂μ =
          ∫ ω in A, inner ℝ u (Y ω) ∂μ + ∫ ω in A, inner ℝ (vk k) (Y ω) ∂μ := by
        rw [← integral_add hI.integrableOn hI'.integrableOn]
        refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
        simp only [hu, inner_sub_left]; ring
      rw [this, h0, add_zero]
    by_cases hc0 : c = 0
    · rw [hc0]; norm_num; positivity
    have hcpos : 0 < c := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hc0)
    have h1 : c ≤ ∫ ω, |inner ℝ u (Y ω)| ∂μ := by
      rw [hc, hz]
      calc |∫ ω in A, inner ℝ u (Y ω) ∂μ| = ‖∫ ω in A, inner ℝ u (Y ω) ∂μ‖ := rfl
        _ ≤ ∫ ω in A, ‖inner ℝ u (Y ω)‖ ∂μ := norm_integral_le_integral_norm _
        _ ≤ ∫ ω, ‖inner ℝ u (Y ω)‖ ∂μ :=
          setIntegral_le_integral hI.norm (Eventually.of_forall fun _ => norm_nonneg _)
        _ = _ := by simp only [Real.norm_eq_abs]
    have h2 : ∫ ω, |inner ℝ u (Y ω)| ∂μ ≤
        (∫ ω, inner ℝ u (Y ω) ^ 2 ∂μ) / (2 * c) + c / 2 := by
      have hpt : ∀ ω, |inner ℝ u (Y ω)| ≤ inner ℝ u (Y ω) ^ 2 / (2 * c) + c / 2 := by
        intro ω
        set y := inner ℝ u (Y ω)
        have : 0 ≤ (|y| - c) ^ 2 := sq_nonneg _
        have hy : y ^ 2 = |y| ^ 2 := (sq_abs y).symm
        rw [div_add_div _ _ (by positivity) (by positivity), le_div_iff₀ (by positivity), hy]
        nlinarith
      calc ∫ ω, |inner ℝ u (Y ω)| ∂μ ≤ ∫ ω, (inner ℝ u (Y ω) ^ 2 / (2 * c) + c / 2) ∂μ :=
            integral_mono hI.abs ((hsqI.div_const _).add (integrable_const _)) hpt
        _ = _ := by
            rw [integral_add (hsqI.div_const _) (integrable_const _), integral_div]
            simp
    have h3 : c ≤ ‖u‖ ^ 2 * C / (4 * π) ^ 2 / (2 * c) + c / 2 := by
      refine h1.trans (h2.trans ?_)
      gcongr
    rw [hu] at h3
    have h4 : c * (2 * c) ≤ (‖v - vk k‖ ^ 2 * C / (4 * π) ^ 2) + c / 2 * (2 * c) := by
      have := mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ 2 * c)
      rwa [add_mul, div_mul_cancel₀ _ (by positivity)] at this
    nlinarith
  have h0 : (|∫ ω in A, inner ℝ v (Y ω) ∂μ|) ^ 2 ≤ 0 := ge_of_tendsto' hD hcle
  have := pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm h0 (sq_nonneg _))
  exact abs_eq_zero.1 this

end prob


/-! ## The block noise of a particle system -/

namespace Moments

section block

variable {δ r : ℝ} {hr : SelfCons P δ r} {V : V0Data P δ r} {w : ℕ → Idx P.d} {N : ℕ} {I : LinearInputsFor P δ r hr V}
  {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  (A : AdjSmooth I) (S : ParticleSystem P δ w N μ)

/-- The `Hd`-valued noise `Z_T` of a particle system (frame `ψ = 0`). -/
def blockY (T : ℝ) (ω : Ω) : Hd P := noiseH (fun h => Zproc A S h T.toNNReal ω)

/-- Its coordinates `x_l = c_l Z_T(g_l)` in the normalised cos/sin basis. -/
def blockX (T : ℝ) (l : ℕ) (ω : Ω) : ℝ := noiseX (fun h => Zproc A S h T.toNNReal ω) l

lemma blockX_eq (T : ℝ) (l : ℕ) (ω : Ω) :
    blockX A S T l ω = cBas (bIdxEquiv l : BIdx P) * Zproc A S (gBas (bIdxEquiv l : BIdx P)) T.toNNReal ω := rfl

lemma coordSpec_block (T : ℝ) : CoordSpec (blockY A S T) (blockX A S T) :=
  coordSpec_noiseH _ (fun ω => fun h => Zproc A S h T.toNNReal ω) (fun _ _ => rfl)

variable (I' : Ito.ItoInterface S)
include I'

lemma blockX_mart (T : ℝ≥0) (l : ℕ) :
    Martingale (fun (t : ℝ≥0) ω => cBas (bIdxEquiv l : BIdx P) *
      Ito.Mproc S (A.Fadj (gBas (bIdxEquiv l : BIdx P)) T) t ω) I'.ℱ μ :=
  Ito.martingale_const_mul _ (I'.mart (A.isTestVec_Fadj (smoothPer_gBas _) (T : ℝ)))

lemma measurable_blockX (T : ℝ) (l : ℕ) :
    Measurable[I'.ℱ T.toNNReal] (blockX A S T l) :=
  (((blockX_mart A S I' T.toNNReal l).stronglyMeasurable T.toNNReal)).measurable

lemma measurable_blockX' (T : ℝ) (l : ℕ) : Measurable (blockX A S T l) :=
  (measurable_blockX A S I' T l).mono (I'.ℱ.le _) le_rfl

lemma integrable_blockX (T : ℝ) (l : ℕ) : Integrable (blockX A S T l) μ :=
  (blockX_mart A S I' T.toNNReal l).integrable T.toNNReal

lemma setIntegral_blockX (T : ℝ) (l : ℕ) {B : Set Ω} (hB : MeasurableSet[I'.ℱ 0] B) :
    ∫ ω in B, blockX A S T l ω ∂μ = 0 := by
  have hm := blockX_mart A S I' T.toNNReal l
  have h1 := setIntegral_condExp (I'.ℱ.le 0) (hm.integrable T.toNNReal) hB
  have h2 := hm.condExp_ae_eq (show (0 : ℝ≥0) ≤ T.toNNReal from zero_le)
  have hxe : ∫ ω in B, blockX A S T l ω ∂μ = ∫ ω in B, (cBas (bIdxEquiv l : BIdx P) *
      Ito.Mproc S (A.Fadj (gBas (bIdxEquiv l : BIdx P)) T.toNNReal) T.toNNReal ω) ∂μ := rfl
  rw [hxe, ← h1]
  have h0 : ∀ ω, (cBas (bIdxEquiv l : BIdx P) *
      Ito.Mproc S (A.Fadj (gBas (bIdxEquiv l : BIdx P)) T.toNNReal) 0 ω) = 0 := fun ω => by
    simp [Ito.Mproc, Ito.martPath_zero]
  rw [integral_congr_ae (ae_restrict_of_ae h2)]
  simp only [h0, integral_zero]

end block

section block2

variable {δ r : ℝ} {hr : SelfCons P δ r} {V : V0Data P δ r} {w : ℕ → Idx P.d} {N : ℕ} {I : LinearInputsFor P δ r hr V}
  {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  (S : ParticleSystem P δ w N μ)

/-- The `N`-independent constant of the second moment of the block noise (`hmom_Zvec`, `n = 1`). -/
def momConst (A : AdjSup I) (T c : ℝ) : ℝ :=
  4 ^ 1 * (2 * (Real.exp (1 / 2) * ((2 * 1).factorial : ℝ) * (momK A T / c) ^ 1)) *
    ((T - 0) ^ (((1 : ℕ) : ℝ) / 4) + (T - 0) ^ 1)

lemma blockX_ae_eq (A : AdjSmooth I) (T : ℝ) :
    ∀ᵐ ω ∂μ, ∀ l, blockX A S T l ω = Zproc A S (stdBasis l) T.toNNReal ω := by
  filter_upwards [S.solves] with ω hω l
  have := Zpath_smul A (δ := δ) (w := w) (N := N) (smoothPer_gBas (bIdxEquiv l : BIdx P))
    (cBas (bIdxEquiv l : BIdx P)) T.toNNReal hω.1
  rw [blockX_eq, Zproc, Zproc]
  exact this.symm

lemma blockX_L2 (I' : Ito.ItoInterface S) (hI : ItoVec I') (A : AdjSup I) {T : ℝ} (hT : 0 < T)
    {c : ℝ} (hc : 0 < c) (hN : 0 < N) (hcls : ∀ k, c * N ≤ classCount P w N k) (k : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (∑ l ∈ Finset.range k, blockX A.toAdjSmooth S T l ω ^ 2) ∂μ ≤
      ENNReal.ofReal (momConst A T c / N) := by
  have key := hmom_Zvec I' hI A hT hc hN hcls (Finset.range k) stdBasis stdBasis_smooth
    stdBasis_hon 1 0 T le_rfl hT le_rfl
  have hz : ∀ ω, Zvec A.toAdjSmooth S (Finset.range k) stdBasis 0 ω = 0 := fun ω =>
    Zvec_zero _ _ _ ω
  simp only [hz, sub_zero, mul_one] at key
  refine le_trans (le_of_eq (lintegral_congr_ae ?_)) (key.trans (le_of_eq ?_))
  · filter_upwards [blockX_ae_eq S A.toAdjSmooth T] with ω hω
    rw [norm_Zvec_sq (S := S) A.toAdjSmooth (Finset.range k) stdBasis T ω]
    congr 1
    exact Finset.sum_congr rfl fun l _ => by rw [hω l]
  · congr 1
    unfold momConst
    simp only [pow_one]
    ring_nf

end block2

end Moments

/-! ## The four `StochasticInputs` facts for the concrete `ZnOf` (theorems, for any phases `ψ`) -/

namespace Conditioning

variable {Ω : Type*} [m : MeasurableSpace Ω] {δ r : ℝ} {hr : SelfCons P δ r} {V : V0Data P δ r} {w : ℕ → Idx P.d}
  {μ : Measure Ω} [IsProbabilityMeasure μ] {LA : LinearAt P δ r hr} {tf : ℝ} {t0 : ℕ → ℝ} {C0 : ℝ}
lemma momConst_nonneg {I : LinearInputsFor P δ r hr V} (A : Moments.AdjSup I) {T c : ℝ} (hT : 0 < T) (hc : 0 < c) :
    0 ≤ Moments.momConst (I := I) A T c := by
  have := Moments.momK_pos A hT
  unfold Moments.momConst
  positivity

/-- The variance constant of `z`. -/
def Cvar (LA : LinearAt P δ r hr) (c : ℝ) : ℝ :=
  ‖LA.I.prof.v0 1‖ ^ 2 * Moments.momConst LA.adj LA.K.T c / (4 * π) ^ 2

variable (SI : StochasticInputs w μ LA tf t0 C0) (ψ : ℕ → ℕ → Ω → ℝ)
  (hψ : ∀ N i, Measurable[SI.𝒢 N i] (ψ N i))
include hψ

/-- **Filtration link** `ℱ^{(T_{i})}_T ≤ 𝒢_{i+1}` (both are `ℱ_{T_{i+1}}`). -/
theorem link_T (N i : ℕ) : (SI.blockIto ψ hψ N (i + 1)).ℱ LA.K.T.toNNReal ≤ SI.𝒢 N (i + 1) := by
  have hT : 0 ≤ LA.K.T := by linarith [LA.K.one_le_T]
  rw [StochasticInputs.blockIto_ℱ]
  refine le_of_eq ?_
  show _ = (SI.ito N).ℱ ((t0 N + ((i + 1 : ℕ) : ℝ) * LA.K.T).toNNReal)
  congr 2
  rw [Real.coe_toNNReal _ hT]
  simp only [StochasticInputs.aN, Nat.add_sub_cancel]
  push_cast; ring

/-- **Filtration link** `𝒢_i = ℱ_{T_i} ≤ ℱ^{(T_i)}_0` of the next restart. -/
theorem link_0 (N i : ℕ) : SI.𝒢 N i ≤ (SI.blockIto ψ hψ N (i + 1)).ℱ 0 := by
  rw [StochasticInputs.blockIto_ℱ]
  refine le_of_eq ?_
  show (SI.ito N).ℱ ((t0 N + (i : ℝ) * LA.K.T).toNNReal) = _
  congr 2
  simp only [StochasticInputs.aN, Nat.add_sub_cancel, NNReal.coe_zero, add_zero]

/-- `z_j = -⟨v_0(1), Z_{j,T}⟩`: the projection functional `p_ψ ∘ R_ψ = -⟨v_0, ·⟩` does not depend
on `ψ`, and `Z_{j,T}` is the noise of the restarted system `blockSys N j`. -/
theorem zN_eq (N j : ℕ) (ω : Ω) :
    zN LA (ψ N) (SI.Zn ψ N) j ω =
      -inner ℝ (LA.I.prof.v0 1) (Moments.blockY LA.adj.toAdjSmooth (SI.blockSys ψ hψ N j) LA.K.T ω) := by
  have hφ : (fun s => (SI.blockSys ψ hψ N j).φ s ω) =
      xsh (SI.sys N) (t0 N + ((j - 1 : ℕ) : ℝ) * LA.K.T) (ψ N (j - 1) ω) ω :=
    funext fun s => SI.sysR_φ N _ _ _ _ s ω
  have hY : Moments.blockY LA.adj.toAdjSmooth (SI.blockSys ψ hψ N j) LA.K.T ω =
      frameNoiseA LA.adj.toAdjSmooth (SI.sys N) (t0 N + ((j - 1 : ℕ) : ℝ) * LA.K.T)
        (ψ N (j - 1) ω) ω LA.K.T := by
    unfold Moments.blockY frameNoiseA
    simp only [Moments.Zproc, hφ]
  rw [hY]
  unfold zN StochasticInputs.Zn ZnOf blockNoiseA
  rw [LA.I.prof.pCLM_apply, inner_rotH, ← inner_Hd_real_eq]
  simp


/-- **`hz`.** `z_{i+1}` is `𝒢_{i+1}`-measurable. -/
theorem hz (N i : ℕ) :
    StronglyMeasurable[SI.𝒢 N (i + 1)] (zN LA (ψ N) (SI.Zn ψ N) (i + 1)) := by
  have hxm : ∀ l, @Measurable Ω ℝ ((SI.blockIto ψ hψ N (i + 1)).ℱ LA.K.T.toNNReal) _
      (Moments.blockX LA.adj.toAdjSmooth (SI.blockSys ψ hψ N (i + 1)) LA.K.T l) := fun l =>
    Moments.measurable_blockX _ _ (SI.blockIto ψ hψ N (i + 1)) _ l
  have hs := @CoordSpec.stronglyMeasurable_inner P Ω ((SI.blockIto ψ hψ N (i + 1)).ℱ LA.K.T.toNNReal) _ _
    (Moments.coordSpec_block LA.adj.toAdjSmooth (SI.blockSys ψ hψ N (i + 1)) LA.K.T) hxm (LA.I.prof.v0 1)
  have e : zN LA (ψ N) (SI.Zn ψ N) (i + 1) =
      fun ω => -inner ℝ (LA.I.prof.v0 1)
        (Moments.blockY LA.adj.toAdjSmooth (SI.blockSys ψ hψ N (i + 1)) LA.K.T ω) :=
    funext fun ω => zN_eq SI ψ hψ N (i + 1) ω
  rw [e]
  exact (hs.neg).mono (link_T SI ψ hψ N i)

/-- **`hL2` and `hvar`.** For `N > 0` and classes of size `≥ cN`: `z_j ∈ L²` and
`E z_j² ≤ Cz / N` with `Cz = ‖v_0‖² K / (4π)²` independent of `N`, `j`. -/
theorem hL2_hvar {c : ℝ} (hc : 0 < c) (N : ℕ) (hN : 0 < N)
    (hcls : ∀ k, c * N ≤ classCount P w N k) (j : ℕ) :
    MemLp (zN LA (ψ N) (SI.Zn ψ N) j) 2 μ ∧
    ∫ ω, zN LA (ψ N) (SI.Zn ψ N) j ω ^ 2 ∂μ ≤
      (‖LA.I.prof.v0 1‖ ^ 2 * Moments.momConst LA.adj LA.K.T c / (4 * π) ^ 2) / N := by
  have hT : 0 < LA.K.T := by linarith [LA.K.one_le_T]
  have hK := momConst_nonneg LA.adj hT hc
  have hCN : 0 ≤ Moments.momConst LA.adj LA.K.T c / N := by positivity
  have hL2 := Moments.blockX_L2 (SI.blockSys ψ hψ N j) (SI.blockIto ψ hψ N j) (SI.blockVec ψ hψ N j)
    LA.adj hT hc hN hcls
  obtain ⟨hmem, hint⟩ := (Moments.coordSpec_block LA.adj.toAdjSmooth (SI.blockSys ψ hψ N j) LA.K.T).integrable_inner
    (fun l => Moments.measurable_blockX' _ _ (SI.blockIto ψ hψ N j) _ l) hCN hL2 (LA.I.prof.v0 1)
  have e : zN LA (ψ N) (SI.Zn ψ N) j =
      fun ω => -inner ℝ (LA.I.prof.v0 1)
        (Moments.blockY LA.adj.toAdjSmooth (SI.blockSys ψ hψ N j) LA.K.T ω) :=
    funext fun ω => zN_eq SI ψ hψ N j ω
  rw [e]
  refine ⟨hmem.neg, ?_⟩
  simp only [neg_sq]
  refine hint.trans (le_of_eq ?_)
  ring

/-- **`hcen`.** `E[z_{i+1} | 𝒢_i] = 0`, by the martingale property of `Z_t(h)` for the restarted
system and `𝒢_i ≤ ℱ^{(i+1)}_0`. -/
theorem hcen {c : ℝ} (hc : 0 < c) (N : ℕ) (hN : 0 < N) (hcls : ∀ k, c * N ≤ classCount P w N k)
    (i : ℕ) :
    μ[zN LA (ψ N) (SI.Zn ψ N) (i + 1) | SI.𝒢 N i] =ᵐ[μ] 0 := by
  have hT : 0 < LA.K.T := by linarith [LA.K.one_le_T]
  have hK := momConst_nonneg LA.adj hT hc
  have hCN : 0 ≤ Moments.momConst LA.adj LA.K.T c / N := by positivity
  have hL2 := Moments.blockX_L2 (SI.blockSys ψ hψ N (i + 1)) (SI.blockIto ψ hψ N (i + 1))
    (SI.blockVec ψ hψ N (i + 1)) LA.adj hT hc hN hcls
  have hY := Moments.coordSpec_block LA.adj.toAdjSmooth (SI.blockSys ψ hψ N (i + 1)) LA.K.T
  have e : zN LA (ψ N) (SI.Zn ψ N) (i + 1) =
      fun ω => -inner ℝ (LA.I.prof.v0 1)
        (Moments.blockY LA.adj.toAdjSmooth (SI.blockSys ψ hψ N (i + 1)) LA.K.T ω) :=
    funext fun ω => zN_eq SI ψ hψ N (i + 1) ω
  have hmem := (hY.integrable_inner
    (fun l => Moments.measurable_blockX' _ _ (SI.blockIto ψ hψ N (i + 1)) _ l)
    hCN hL2 (LA.I.prof.v0 1)).1
  have hint : Integrable (fun ω => -inner ℝ (LA.I.prof.v0 1)
      (Moments.blockY LA.adj.toAdjSmooth (SI.blockSys ψ hψ N (i + 1)) LA.K.T ω)) μ :=
    (hmem.integrable one_le_two).neg
  rw [e]
  refine (ae_eq_condExp_of_forall_setIntegral_eq ((SI.𝒢 N).le i) hint
    (fun s _ _ => integrableOn_zero) (fun B hB _ => ?_)
    (stronglyMeasurable_zero.aestronglyMeasurable)).symm
  have hB' : MeasurableSet[(SI.blockIto ψ hψ N (i + 1)).ℱ 0] B := link_0 SI ψ hψ N i B hB
  have h0 := hY.setIntegral_inner_eq_zero
    (fun l => Moments.measurable_blockX' _ _ (SI.blockIto ψ hψ N (i + 1)) _ l)
    (fun l => Moments.integrable_blockX _ _ (SI.blockIto ψ hψ N (i + 1)) _ l) hCN hL2
    (fun l => Moments.setIntegral_blockX _ _ (SI.blockIto ψ hψ N (i + 1)) _ l hB') (LA.I.prof.v0 1)
  rw [integral_neg, h0]
  simp

/-- **`P((Ω₂^N)ᶜ) ≤ (t_f+1) C/T · N^{-4ζ}`** (Doob, [LP, (5.17)–(5.18)]) for `N > 0` with large classes. -/
theorem measureReal_Ω2ev_compl_le {c : ℝ} (hc : 0 < c) {N : ℕ} (hN : 0 < N)
    (hcls : ∀ k, c * N ≤ classCount P w N k) :
    μ.real (SI.Ω2ev ψ N)ᶜ ≤ (tf + 1) * Cvar LA c / LA.K.T * (N : ℝ) ^ (-4 * zeta) := by
  have hT : 0 < LA.K.T := by linarith [LA.K.one_le_T]
  have hnf : (nfN LA.K.T tf t0 N : ℝ) * LA.K.T ≤ Real.sqrt N * (tf + 1) := by
    have := nfN_le hT SI.tf_nonneg N (SI.t0_nonneg N)
    rwa [le_div_iff₀ hT] at this
  have hC : 0 ≤ Cvar LA c := by
    have := momConst_nonneg LA.adj hT hc
    unfold Cvar; positivity
  exact KuramotoLean.Doob.measureReal_compl_Omega2_le (𝒢 := SI.𝒢 N) (hz SI ψ hψ N)
    (fun j => (hL2_hvar SI ψ hψ hc N hN hcls j).1) (hcen SI ψ hψ hc N hN hcls) hN hC hT
    (by linarith [SI.tf_nonneg]) (fun i => (hL2_hvar SI ψ hψ hc N hN hcls (i + 1)).2) hnf

theorem tendsto_Ω2ev (hw : Admissible P w) :
    Tendsto (fun N : ℕ => μ.real (SI.Ω2ev ψ N)ᶜ) atTop (𝓝 0) := by
  obtain ⟨c, hc, hcls⟩ := exists_classCount_ge hw
  have h0 : Tendsto (fun N : ℕ => (tf + 1) * Cvar LA c / LA.K.T * (N : ℝ) ^ (-4 * zeta)) atTop
      (𝓝 0) := by
    have := (tendsto_natCast_rpow_neg (a := 4 * zeta) (by norm_num [zeta])).const_mul
      ((tf + 1) * Cvar LA c / LA.K.T)
    simpa [neg_mul] using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
    (Eventually.of_forall fun N => measureReal_nonneg) ?_
  filter_upwards [eventually_gt_atTop 0, hcls] with N hN hcl
  exact measureReal_Ω2ev_compl_le SI ψ hψ hc hN hcl

end Conditioning

end Kuramoto
