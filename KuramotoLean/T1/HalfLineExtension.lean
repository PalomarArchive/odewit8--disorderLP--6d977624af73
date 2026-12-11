module

public import KuramotoLean.T1.HalfLineSeeley
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! # T1-6. A smooth periodic extension across initial time

A time cutoff limits how far the reflection samples into the positive
half-line. To prove smoothness at a given angle we insert a second bump
which equals one near that angle. Reflection preserves the angle, so the
localized and unlocalized series agree throughout this neighborhood.
-/

@[expose] public section

noncomputable section

open Set Real Filter Topology Metric

namespace Kuramoto.T1.HalfLine

def cutoffBump (c : ℝ) : ContDiffBump c := ⟨1/2, 1, by norm_num, by norm_num⟩

def timeCut (f : Plane → ℝ) (x : Plane) := cutoffBump 0 x.1 * f x

private def localized (f : Plane → ℝ) (c : ℝ) (x : Plane) := cutoffBump c x.2 * timeCut f x

private lemma localized_good {f : Plane → ℝ} (hf : ∀ n : ℕ, ContDiffOn ℝ n f pos)
    (c : ℝ) : Good (localized f c) := by
  constructor
  · intro n
    exact (((cutoffBump c).contDiff.comp contDiff_snd).contDiffOn).mul
      ((((cutoffBump 0).contDiff.comp contDiff_fst).contDiffOn).mul (hf n))
  · refine ⟨closedBall (0 : ℝ) 1 ×ˢ closedBall c 1,
      (isCompact_closedBall _ _).prod (isCompact_closedBall _ _), ?_⟩
    intro x _ hx
    by_cases h : x.1 ∈ closedBall (0 : ℝ) 1
    · have h' : x.2 ∉ closedBall c 1 := fun H => hx ⟨h,H⟩
      simp only [mem_closedBall, not_le] at h'
      simp [localized, (cutoffBump c).zero_of_le_dist h'.le]
    · simp only [mem_closedBall, not_le] at h
      simp [localized, timeCut, (cutoffBump 0).zero_of_le_dist h.le]

namespace Moments

/-- Seeley extension with support in negative time contained in [-1,0]. -/
def cutoffExtension (m : Moments) (f : Plane → ℝ) (x : Plane) : ℝ :=
  if 0 ≤ x.1 then f x else m.series 0 (timeCut f) x

lemma cutoffExtension_eq (m : Moments) (f : Plane → ℝ) {x : Plane} (hx : 0 ≤ x.1) :
    m.cutoffExtension f x = f x := ite_eq_left hx

lemma cutoffExtension_zero (m : Moments) (f : Plane → ℝ) {x : Plane} (hx : x.1 ≤ -1) :
    m.cutoffExtension f x = 0 := by
  rw [cutoffExtension, ite_eq_right (by linarith)]
  unfold series
  convert (tsum_zero (β := ℕ) (α := ℝ)) using 1
  apply tsum_congr; intro i
  have ht : 1 ≤ (-m.b i) * x.1 := by
    calc 1 ≤ m.b i := m.one_le i
         _ ≤ m.b i * (-x.1) := le_mul_of_one_le_right (zero_le_one.trans (m.one_le i)) (by linarith)
         _ = _ := by ring
  have hdist : (cutoffBump 0).rOut ≤ dist ((m.refl i x).1) 0 := by
    change 1 ≤ dist ((-m.b i)*x.1) 0
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (zero_le_one.trans ht)]
    exact ht
  simp [timeCut, (cutoffBump 0).zero_of_le_dist hdist]

lemma cutoffExtension_periodic (m : Moments) (f : Plane → ℝ) (T : ℝ)
    (hf : ∀ t, 0 ≤ t → ∀ θ, f (t, θ + T) = f (t, θ)) (t θ : ℝ) :
    m.cutoffExtension f (t, θ + T) = m.cutoffExtension f (t, θ) := by
  by_cases ht : 0 ≤ t
  · simpa only [cutoffExtension, ite_eq_left ht] using hf t ht θ
  simp only [cutoffExtension, ite_eq_right ht, series]
  apply tsum_congr; intro i
  have hbt : 0 ≤ -m.b i * t :=
    mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (zero_le_one.trans (m.one_le i))) (le_of_not_ge ht)
  change _ * (cutoffBump 0 _ * f (-m.b i * t, θ + T)) = _ * (cutoffBump 0 _ * f (-m.b i * t, θ))
  rw [hf _ hbt]
  rfl

/-- Every jointly smooth function on the closed half-plane has a smooth
extension to the plane. For periodic data the construction preserves the period. -/
theorem cutoffExtension_contDiff (m : Moments) {f : Plane → ℝ} (hf : ∀ n : ℕ, ContDiffOn ℝ n f pos)
    (n : ℕ) : ContDiff ℝ n (m.cutoffExtension f) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases ht : 0 < x.1
  · have U : {y : Plane | 0 < y.1} ∈ 𝓝 x :=
      (isOpen_lt continuous_const continuous_fst).mem_nhds ht
    have Upos : pos ∈ 𝓝 x := mem_of_superset U (fun y hy => show 0 ≤ y.1 from le_of_lt hy)
    apply ((hf n).contDiffAt Upos).congr_of_eventuallyEq
    filter_upwards [U] with y hy
    exact m.cutoffExtension_eq f hy.le
  · let c := x.2
    have H := (m.smooth_ext n (localized_good hf c) 0).contDiffAt (x := x)
    apply H.congr_of_eventuallyEq
    have U : {y : Plane | y.1 < 1 / 2} ∈ 𝓝 x :=
      (isOpen_lt continuous_fst continuous_const).mem_nhds (lt_of_le_of_lt (le_of_not_gt ht) (by norm_num))
    have V : ∀ᶠ y : Plane in 𝓝 x, cutoffBump c y.2 = 1 :=
      (continuous_snd.continuousAt.tendsto.eventually ((cutoffBump c).eventuallyEq_one))
    filter_upwards [U,V] with y hy hθ
    by_cases h : 0 ≤ y.1
    · have hy' : y.1 < 1/2 := hy
      have hball : y.1 ∈ closedBall (0 : ℝ) (cutoffBump 0).rIn := by
        change dist y.1 0 ≤ 1 / 2
        simpa [Real.dist_eq, abs_of_nonneg h] using hy'.le
      simp [cutoffExtension, ext, h, localized, timeCut, hθ, (cutoffBump 0).one_of_mem_closedBall hball]
    · simp only [cutoffExtension, ext, ite_eq_right h, series]
      apply tsum_congr
      intro i
      have hθ' : cutoffBump c (m.refl i y).2 = 1 := hθ
      simp [localized, hθ']

end Moments

end Kuramoto.T1.HalfLine
