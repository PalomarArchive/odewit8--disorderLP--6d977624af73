module

public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.TangentCone.Prod
public import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! # T1-6: Seeley extension across the time boundary

The signed moments give a reflection operator on the negative time half-plane.
Differentiation in time increments the moment index. Differentiation in the
angular variable leaves it fixed.
-/

@[expose] public section

noncomputable section

open Set Real Filter Topology
open scoped ContDiff

namespace Kuramoto.T1.HalfLine

abbrev Plane := ℝ × ℝ
def pos : Set Plane := {x | 0 ≤ x.1}
def neg : Set Plane := {x | x.1 ≤ 0}
def interiorNeg : Set Plane := {x | x.1 < 0}

private lemma unq : UniqueDiffOn ℝ pos :=
  by
  have e : pos = Ici (0:ℝ) ×ˢ (univ : Set ℝ) := by ext; simp [pos]
  rw [e]
  exact (uniqueDiffOn_Ici _).prod uniqueDiffOn_univ

private lemma pos_closed : IsClosed pos := isClosed_le continuous_const continuous_fst
private lemma neg_closed : IsClosed neg := isClosed_le continuous_fst continuous_const
private lemma interiorNeg_open : IsOpen interiorNeg := isOpen_lt continuous_fst continuous_const

private lemma closure_interiorNeg : closure interiorNeg = neg := by
  have e : interiorNeg = Iio (0:ℝ) ×ˢ (univ : Set ℝ) := by ext; simp [interiorNeg]
  rw [e, closure_prod_eq, closure_Iio, closure_univ]
  ext; simp [neg]

private lemma interiorNeg_convex : Convex ℝ interiorNeg := by
  have e : interiorNeg = Iio (0:ℝ) ×ˢ (univ : Set ℝ) := by ext; simp [interiorNeg]
  rw [e]
  exact (convex_Iio _).prod (convex_univ)

private lemma cover : pos ∪ neg = univ := eq_univ_of_forall fun x => le_total 0 x.1

/-- Smoothness up to the boundary with compact support on the closed half-plane. -/
structure Good (f : Plane → ℝ) : Prop where
  smooth : ∀ n : ℕ, ContDiffOn ℝ n f pos
  support : ∃ K : Set Plane, IsCompact K ∧ ∀ x ∈ pos, x ∉ K → f x = 0

def part (v : Plane) (f : Plane → ℝ) (x : Plane) : ℝ := fderivWithin ℝ f pos x v

lemma Good.part {f : Plane → ℝ} (hf : Good f) (v : Plane) : Good (part v f) := by
  constructor
  · intro n x hx
    exact ContDiffWithinAt.fderivWithin_right_apply ((hf.smooth (n+1)) x hx)
      contDiffWithinAt_const unq (by norm_cast) hx
  · obtain ⟨K,hK,hs⟩ := hf.support
    refine ⟨K,hK,fun x hx hk => ?_⟩
    have he : f =ᶠ[𝓝[pos] x] fun _ => 0 := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (hK.isClosed.isOpen_compl.mem_nhds hk)] with y hy hyK
      exact hs y hy hyK
    rw [HalfLine.part, he.fderivWithin_eq (hs x hx hk), fderivWithin_const_apply, zero_apply]

lemma Good.bound {f : Plane → ℝ} (hf : Good f) : ∃ C ≥ (0 : ℝ), ∀ x ∈ pos, ‖f x‖ ≤ C := by
  obtain ⟨K,hK,h⟩ := hf.support
  obtain ⟨C,hC⟩ := (hK.inter_right pos_closed).exists_bound_of_continuousOn
    ((hf.smooth 0).continuousOn.mono (inter_subset_right : K ∩ pos ⊆ pos))
  refine ⟨max C 0, le_max_right _ _, fun x hx => ?_⟩
  by_cases hk : x ∈ K
  · exact (hC x ⟨hk,hx⟩).trans (le_max_left _ _)
  · rw [h x hx hk, norm_zero]
    exact le_max_right _ _

structure Moments where
  a : ℕ → ℝ
  b : ℕ → ℝ
  one_le : ∀ i, 1 ≤ b i
  summable : ∀ n : ℕ, Summable (fun i => |a i| * b i ^ n)
  moment : ∀ n : ℕ, (∑' i, a i * (-b i) ^ n) = 1

namespace Moments

variable (m : Moments)

def weight (j i : ℕ) := m.a i * (-m.b i)^j

private lemma weight_abs (j i : ℕ) : |m.weight j i| = |m.a i| * m.b i ^ j := by
  rw [weight, abs_mul, abs_pow, abs_neg, abs_of_nonneg ((zero_le_one.trans (m.one_le i)))]

def refl (i : ℕ) : Plane →L[ℝ] Plane :=
  ((-m.b i) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)

private lemma refl_apply (i : ℕ) (x : Plane) : m.refl i x = (-m.b i*x.1,x.2) := rfl

private lemma maps_neg (i : ℕ) : MapsTo (m.refl i) neg pos := by
  intro x hx
  change 0 ≤ (-m.b i)*x.1
  exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (zero_le_one.trans (m.one_le i))) hx

private lemma maps_interior (i : ℕ) {x : Plane} (hx : x ∈ interiorNeg) :
    pos ∈ 𝓝 (m.refl i x) := by
  have h : 0 < (-m.b i)*x.1 := mul_pos_of_neg_of_neg
    (neg_lt_zero.mpr (zero_lt_one.trans_le (m.one_le i))) hx
  exact mem_of_superset ((isOpen_lt continuous_const continuous_fst).mem_nhds h)
    (fun _ hx => le_of_lt hx)

/-- The reflected series on nonpositive times. -/
def series (j : ℕ) (f : Plane → ℝ) (x : Plane) := ∑' i, m.weight j i * f (m.refl i x)

/-- Glue a trace and its reflected series at time zero. -/
def ext (j : ℕ) (f : Plane → ℝ) (x : Plane) := if 0 ≤ x.1 then f x else m.series j f x

private lemma bound_terms {f : Plane → ℝ} {C : ℝ} (hf : ∀ x ∈ pos, ‖f x‖ ≤ C)
    (j i : ℕ) (x : Plane) (hx : x ∈ neg) :
    ‖m.weight j i * f (m.refl i x)‖ ≤ (|m.a i| * m.b i ^ j) * C := by
  rw [norm_mul, Real.norm_eq_abs (m.weight j i), m.weight_abs]
  exact mul_le_mul_of_nonneg_left (hf _ (m.maps_neg i hx))
    (mul_nonneg (abs_nonneg _) (pow_nonneg (zero_le_one.trans (m.one_le i)) _))

lemma summable_terms {f : Plane → ℝ} (hf : Good f) (j : ℕ) {x : Plane} (hx : x ∈ neg) :
    Summable fun i => m.weight j i * f (m.refl i x) := by
  obtain ⟨C,_,hb⟩ := hf.bound
  exact Summable.of_norm_bounded ((m.summable j).mul_right C) fun i => m.bound_terms hb j i x hx

private lemma ext_neg (j : ℕ) (f : Plane → ℝ) (x : Plane) (hx : x ∈ neg) :
    m.ext j f x = m.series j f x := by
  by_cases h : 0 ≤ x.1
  · have e := le_antisymm hx h
    have hr (i : ℕ) : m.refl i x = x := by ext <;> simp [refl_apply, e]
    simp [ext, h, series, hr, tsum_mul_right, weight, m.moment]
  · simp [ext,h]

lemma continuous_ext {f : Plane → ℝ} (hf : Good f) (j : ℕ) : Continuous (m.ext j f) := by
  obtain ⟨C,_,hb⟩ := hf.bound
  have h₁ : ContinuousOn (m.ext j f) pos := (hf.smooth 0).continuousOn.congr fun x hx => by simp [ext, show 0 ≤ x.1 from hx]
  have h₂ : ContinuousOn (m.series j f) neg := continuousOn_tsum
    (fun i => continuousOn_const.mul ((hf.smooth 0).continuousOn.comp
      (m.refl i).continuous.continuousOn (m.maps_neg i)))
    ((m.summable j).mul_right C) (m.bound_terms hb j)
  rw [← continuousOn_univ, ← cover]
  exact h₁.union_of_isClosed (h₂.congr (m.ext_neg j f)) pos_closed neg_closed

private def grad (v w : ℝ) : Plane →L[ℝ] ℝ :=
  v • ContinuousLinearMap.fst ℝ ℝ ℝ + w • ContinuousLinearMap.snd ℝ ℝ ℝ

private lemma grad_apply (v w : ℝ) (x : Plane) : grad v w x = v*x.1 + w*x.2 := rfl

private lemma norm_grad (v w : ℝ) : ‖grad v w‖ ≤ ‖v‖ + ‖w‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  rw [grad_apply, add_mul]
  exact (norm_add_le _ _).trans (add_le_add
    (by rw [norm_mul]; gcongr; exact norm_fst_le x)
    (by rw [norm_mul]; gcongr; exact norm_snd_le x))

private lemma expand_deriv (f : Plane → ℝ) (x : Plane) :
    fderivWithin ℝ f pos x = grad (part (1,0) f x) (part (0,1) f x) := by
  apply ContinuousLinearMap.ext
  intro v
  let L := fderivWithin ℝ f pos x
  have he : v = v.1 • ((1,0) : Plane) + v.2 • ((0,1) : Plane) := by ext <;> simp
  change L v = L (1,0) * v.1 + L (0,1) * v.2
  calc L v = L (v.1 • (1,0) + v.2 • (0,1)) := congrArg L he
       _ = _ := by rw [map_add, map_smul, map_smul]; simp only [smul_eq_mul]; ring

private lemma deriv_term {f : Plane → ℝ} (hf : Good f) (j i : ℕ) {x : Plane}
    (hx : x ∈ interiorNeg) :
    HasFDerivAt (fun y => m.weight j i * f (m.refl i y))
      (grad (m.weight (j+1) i * part (1,0) f (m.refl i x))
            (m.weight j i * part (0,1) f (m.refl i x))) x := by
  have hx' := m.maps_interior i hx
  have h := ((hf.smooth 1).differentiableOn (by norm_num) _
    (mem_of_mem_nhds hx')).hasFDerivWithinAt.hasFDerivAt hx'
  rw [expand_deriv] at h
  apply ((h.comp x (m.refl i).hasFDerivAt).const_smul (m.weight j i)).congr_fderiv
  apply ContinuousLinearMap.ext
  intro v
  change m.weight j i * (part (1,0) f (m.refl i x) * (-m.b i * v.1) +
    part (0,1) f (m.refl i x) * v.2) = _
  rw [grad_apply]
  simp only [weight,pow_succ]
  ring

private lemma deriv_series {f : Plane → ℝ} (hf : Good f) (j : ℕ) {x : Plane}
    (hx : x ∈ interiorNeg) :
    HasFDerivAt (m.series j f)
      (grad (m.series (j+1) (part (1,0) f) x) (m.series j (part (0,1) f) x)) x := by
  have hn : x ∈ neg := le_of_lt (show x.1 < 0 from hx)
  obtain ⟨C,_,hb⟩ := (hf.part (1,0)).bound
  obtain ⟨D,_,hc⟩ := (hf.part (0,1)).bound
  have s₁ := m.summable_terms (hf.part (1,0)) (j+1) hn
  have s₂ := m.summable_terms (hf.part (0,1)) j hn
  let G (i : ℕ) (y : Plane) := grad (m.weight (j+1) i * part (1,0) f (m.refl i y))
                                    (m.weight j i * part (0,1) f (m.refl i y))
  have hg (i : ℕ) (y : Plane) (hy : y ∈ interiorNeg) :
      ‖G i y‖ ≤ (|m.a i| * m.b i^(j+1))*C + (|m.a i| * m.b i^j)*D := by
    exact (norm_grad _ _).trans (add_le_add (m.bound_terms hb _ _ y (show y ∈ neg from le_of_lt (show y.1 < 0 from hy)))
      (m.bound_terms hc _ _ y (show y ∈ neg from le_of_lt (show y.1 < 0 from hy))))
  have h := hasFDerivAt_tsum_of_isPreconnected
    (((m.summable (j+1)).mul_right C).add ((m.summable j).mul_right D))
    interiorNeg_open interiorNeg_convex.isPreconnected (m.deriv_term hf j) hg
    hx (m.summable_terms hf j hn) hx
  apply h.congr_fderiv
  dsimp only [series,G,grad]
  rw [Summable.tsum_add (s₁.smul_const _) (s₂.smul_const _),
    s₁.tsum_smul_const, s₂.tsum_smul_const]

private lemma pos_deriv {f : Plane → ℝ} (hf : Good f) (j : ℕ) {x : Plane} (hx : x ∈ pos) :
    HasFDerivWithinAt (m.ext j f)
      (grad (m.ext (j+1) (part (1,0) f) x) (m.ext j (part (0,1) f) x)) pos x := by
  have h := ((hf.smooth 1).differentiableOn (by norm_num) x hx).hasFDerivWithinAt
  rw [expand_deriv] at h
  have eq (g : Plane → ℝ) (l : ℕ) (y : Plane) (hy : y ∈ pos) : m.ext l g y = g y := by
    simp [ext, show 0 ≤ y.1 from hy]
  rw [eq _ _ _ hx, eq _ _ _ hx]
  exact h.congr' (eq _ _) hx

private lemma interior_deriv {f : Plane → ℝ} (hf : Good f) (j : ℕ) {x : Plane}
    (hx : x ∈ interiorNeg) : HasFDerivAt (m.ext j f)
      (grad (m.ext (j+1) (part (1,0) f) x) (m.ext j (part (0,1) f) x)) x := by
  rw [m.ext_neg _ _ _ (show x ∈ neg from le_of_lt (show x.1 < 0 from hx)), m.ext_neg _ _ _ (show x ∈ neg from le_of_lt (show x.1 < 0 from hx))]
  refine (m.deriv_series hf j hx).congr_of_eventuallyEq ?_
  filter_upwards [interiorNeg_open.mem_nhds hx] with y hy
  exact m.ext_neg _ _ _ (show y ∈ neg from le_of_lt (show y.1 < 0 from hy))

private lemma ext_deriv {f : Plane → ℝ} (hf : Good f) (j : ℕ) (x : Plane) :
    HasFDerivAt (m.ext j f)
      (grad (m.ext (j+1) (part (1,0) f) x) (m.ext j (part (0,1) f) x)) x := by
  let L (y : Plane) := grad (m.ext (j+1) (part (1,0) f) y) (m.ext j (part (0,1) f) y)
  have hc : Continuous L := ((m.continuous_ext (hf.part (1,0)) _).smul continuous_const).add
    ((m.continuous_ext (hf.part (0,1)) _).smul continuous_const)
  have hd (y : Plane) (hy : y ∈ interiorNeg) : HasFDerivAt (m.ext j f) (L y) y :=
    m.interior_deriv hf j hy
  have hl : Tendsto (fderiv ℝ (m.ext j f)) (𝓝[interiorNeg] x) (𝓝 (L x)) := by
    refine hc.continuousAt.continuousWithinAt.tendsto.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (hd y hy).fderiv.symm
  have hn := hasFDerivWithinAt_closure_of_tendsto_fderiv
    (fun y hy => (hd y hy).differentiableAt.differentiableWithinAt) interiorNeg_convex
    interiorNeg_open (fun y _ => (m.continuous_ext hf j).continuousAt.continuousWithinAt) hl
  rw [closure_interiorNeg] at hn
  have hp : HasFDerivWithinAt (m.ext j f) (L x) pos x := by
    by_cases h : x ∈ pos
    · exact m.pos_deriv hf j h
    · exact HasFDerivWithinAt.of_notMem_closure (by rwa [pos_closed.closure_eq])
  rw [← hasFDerivWithinAt_univ, ← cover]
  exact hp.union hn

lemma smooth_ext (n : ℕ) {f : Plane → ℝ} (hf : Good f) (j : ℕ) :
    ContDiff ℝ n (m.ext j f) := by
  induction n generalizing f j with
  | zero => simpa using m.continuous_ext hf j
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨fun x => (m.ext_deriv hf j x).differentiableAt, by simp, ?_⟩
    have e : fderiv ℝ (m.ext j f) = fun x =>
        grad (m.ext (j+1) (part (1,0) f) x) (m.ext j (part (0,1) f) x) :=
      funext (fun x => (m.ext_deriv hf j x).fderiv)
    rw [e]
    exact ((ih (hf.part (1,0)) _).smul contDiff_const).add ((ih (hf.part (0,1)) _).smul contDiff_const)

end Moments

end Kuramoto.T1.HalfLine
