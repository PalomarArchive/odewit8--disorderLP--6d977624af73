module

public import KuramotoLean.T2.Bridge

/-!
# T2-3: the Itô-interface fields from the generator martingale theorem
-/

@[expose] public section

noncomputable section

namespace Kuramoto.T2

open MeasureTheory ProbabilityTheory Filter Topology Set Ito
open scoped NNReal ENNReal

section Helpers

lemma martingale_of_local {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → ℝ}
    (h : ∀ T : ℝ≥0, ∃ G : ℝ≥0 → Ω → ℝ, Martingale G ℱ μ ∧ ∀ t ≤ T, G t = X t) :
    Martingale X ℱ μ := by
  refine ⟨fun t => ?_, fun s t hst => ?_⟩
  · obtain ⟨G, hG, hGt⟩ := h t
    rw [← hGt t le_rfl]; exact hG.1 t
  · obtain ⟨G, hG, hGt⟩ := h t
    rw [← hGt t le_rfl, ← hGt s hst]
    exact hG.2 s t hst

section Line

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma hasDerivAt_line {f : E → ℝ} (hf : Differentiable ℝ f) (y v : E) (s : ℝ) :
    HasDerivAt (fun s : ℝ => f (y + s • v)) (fderiv ℝ f (y + s • v) v) s := by
  have hl : HasDerivAt (fun s : ℝ => y + s • v) v s := by
    simpa using ((hasDerivAt_id s).smul_const v).const_add y
  exact (hf (y + s • v)).hasFDerivAt.comp_hasDerivAt s hl

lemma fderiv_line {f : E → ℝ} (hf : Differentiable ℝ f) (y v : E) :
    fderiv ℝ f y v = _root_.deriv (fun s : ℝ => f (y + s • v)) 0 := by
  simpa using (hasDerivAt_line hf y v 0).deriv.symm

lemma fderiv2_line {f : E → ℝ} (hf : ContDiff ℝ 2 f) (y v : E) :
    fderiv ℝ (fderiv ℝ f) y v v = _root_.deriv (_root_.deriv (fun s : ℝ => f (y + s • v))) 0 := by
  have hd : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hd1 : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have e : _root_.deriv (fun s : ℝ => f (y + s • v)) = fun s => fderiv ℝ f (y + s • v) v :=
    funext fun s => (hasDerivAt_line hd y v s).deriv
  rw [e]
  have hl : HasDerivAt (fun s : ℝ => y + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y
  have h1 := (hd1 (y + (0 : ℝ) • v)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hl
  have h2 := h1.clm_apply (hasDerivAt_const (0 : ℝ) v)
  simpa using h2.deriv.symm

end Line

section GenLines

variable {n k : ℕ}

/-- The generator through directional derivatives. -/
lemma genF_eq_lines {F : ℝ → (Fin n → ℝ) × (Fin k → ℝ) → ℝ} (hF : Smooth2 F)
    (β : ℝ → (Fin n → ℝ) × (Fin k → ℝ) → (Fin n → ℝ) × (Fin k → ℝ)) (r : ℝ)
    (y : (Fin n → ℝ) × (Fin k → ℝ)) :
    genF F β (ContinuousLinearMap.inl ℝ (Fin n → ℝ) (Fin k → ℝ)) r y =
      _root_.deriv (fun s => F s y) r
        + 1 / 2 * ∑ l : Fin n, _root_.deriv (_root_.deriv (fun s : ℝ =>
            F r (y + s • ((Pi.single l (1 : ℝ) : Fin n → ℝ), (0 : Fin k → ℝ))))) 0
        + _root_.deriv (fun s : ℝ => F r (y + s • β r y)) 0 := by
  unfold genF gen1
  rw [fderiv_line ((hF.c2 r).differentiable (by norm_num)) y (β r y)]
  have hs : ∑ l : Fin n, fderiv ℝ (fderiv ℝ (F r)) y
        (ContinuousLinearMap.inl ℝ (Fin n → ℝ) (Fin k → ℝ) (Pi.single l 1))
        (ContinuousLinearMap.inl ℝ (Fin n → ℝ) (Fin k → ℝ) (Pi.single l 1)) =
      ∑ l : Fin n, _root_.deriv (_root_.deriv (fun s : ℝ =>
            F r (y + s • ((Pi.single l (1 : ℝ) : Fin n → ℝ), (0 : Fin k → ℝ))))) 0 := by
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [fderiv2_line (hF.c2 r)]
    simp
  rw [hs]

end GenLines

end Helpers

section TestFacts

variable {P : Params} {δ : ℝ} {w : ℕ → Idx P.d} {N : ℕ}

lemma periodic_deriv' {f : ℝ → ℝ} (hf : Function.Periodic f (2 * Real.pi)) :
    Function.Periodic (_root_.deriv f) (2 * Real.pi) := fun x => by
  have e : (fun x => f (x + 2 * Real.pi)) = f := funext hf
  have := deriv_comp_add_const (f := f) (a := 2 * Real.pi) (x := x)
  rw [e] at this
  exact this.symm

lemma per_int {f : ℝ → ℝ} (h : Function.Periodic f (2 * Real.pi)) (x : ℝ) (n : ℤ) :
    f (x + 2 * Real.pi * n) = f x := by
  have := (h.int_mul n) x
  rwa [show (n : ℝ) * (2 * Real.pi) = 2 * Real.pi * n by ring] at this

variable {g : ℝ → ℝ → ℝ}

lemma test_per_g (hg : IsTest g) (t : ℝ) : Function.Periodic (g t) (2 * Real.pi) :=
  fun θ => hg.2.1 t θ

lemma test_per_dθ (hg : IsTest g) (t : ℝ) : Function.Periodic (dθ g t) (2 * Real.pi) :=
  periodic_deriv' (test_per_g hg t)

lemma test_per_dθθ (hg : IsTest g) (t : ℝ) : Function.Periodic (dθθ g t) (2 * Real.pi) :=
  periodic_deriv' (periodic_deriv' (test_per_g hg t))

lemma test_per_dt (hg : IsTest g) (t : ℝ) : Function.Periodic (dt g t) (2 * Real.pi) := fun θ => by
  have e : (fun u => g u (θ + 2 * Real.pi)) = fun u => g u θ := funext fun u => hg.2.1 u θ
  unfold dt
  rw [e]

lemma drift_shift (x : Fin N → ℝ) (cc : Fin N → ℤ) :
    drift P δ w N (x + fun i => 2 * Real.pi * (cc i)) = drift P δ w N x := by
  funext j
  unfold drift
  congr 2
  refine Finset.sum_congr rfl fun l _ => ?_
  have := Real.sin_add_int_mul_two_pi (x j - x l) (cc j - cc l)
  rw [← this]
  congr 1
  simp only [Pi.add_apply]
  push_cast
  ring

/-- The pointwise Itô drift `(∂_s g + ½ ∂²_θ g + drift_j ∂_θ g)(s, x_j)`. -/
def gi (P : Params) (δ : ℝ) (w : ℕ → Idx P.d) (N : ℕ) (g : ℝ → ℝ → ℝ) (j : Fin N) (r : ℝ)
    (x : Fin N → ℝ) : ℝ :=
  dt g r (x j) + 1 / 2 * dθθ g r (x j) + drift P δ w N x j * dθ g r (x j)

lemma test_continuous_gi (hg : IsTest g) (j : Fin N) :
    Continuous fun p : ℝ × (Fin N → ℝ) => gi P δ w N g j p.1 p.2 := by
  have hx : Continuous fun p : ℝ × (Fin N → ℝ) => (p.1, p.2 j) :=
    continuous_fst.prodMk ((continuous_apply j).comp continuous_snd)
  have h1 := (continuous_dt hg.1).comp hx
  have h2 := (continuous_dθθ hg.1).comp hx
  have h3 := (continuous_dθ hg.1).comp hx
  have h4 : Continuous fun p : ℝ × (Fin N → ℝ) => drift P δ w N p.2 j :=
    (continuous_apply j).comp ((drift_lipschitz P δ w N).continuous.comp continuous_snd)
  exact (h1.add (continuous_const.mul h2)).add (h4.mul h3)

lemma test_per_gi (hg : IsTest g) (j : Fin N) (r : ℝ) :
    ∀ (x : Fin N → ℝ) (cc : Fin N → ℤ),
      gi P δ w N g j r (x + fun i => 2 * Real.pi * (cc i)) = gi P δ w N g j r x := by
  intro x cc
  unfold gi
  rw [drift_shift]
  simp only [Pi.add_apply]
  rw [per_int (test_per_dt hg r) (x j) (cc j), per_int (test_per_dθθ hg r) (x j) (cc j),
    per_int (test_per_dθ hg r) (x j) (cc j)]

lemma line_g (hg : ContDiff ℝ 2 (Function.uncurry g)) (t x a s : ℝ) :
    HasDerivAt (fun s => g t (x + s * a)) (dθ g t (x + s * a) * a) s := by
  have h1 : HasDerivAt (fun s : ℝ => x + s * a) a s := by
    simpa using ((hasDerivAt_id s).mul_const a).const_add x
  exact (hasDerivAt_g_θ hg t (x + s * a)).comp s h1

lemma line_dθ (hg : ContDiff ℝ 2 (Function.uncurry g)) (t x a s : ℝ) :
    HasDerivAt (fun s => dθ g t (x + s * a) * a) (dθθ g t (x + s * a) * a * a) s := by
  have h1 : HasDerivAt (fun s : ℝ => x + s * a) a s := by
    simpa using ((hasDerivAt_id s).mul_const a).const_add x
  exact ((hasDerivAt_dθ hg t (x + s * a)).comp s h1).mul_const a

lemma integral_clamp {β : Type*} (H : ℝ → β → ℝ) (z : ℝ → β) {T t : ℝ≥0} (ht : t ≤ T) :
    ∫ r in (0 : ℝ)..t, H (clampT T r) (z r) = ∫ r in (0 : ℝ)..t, H r (z r) :=
  intervalIntegral.integral_congr fun r hr => by
    rw [uIcc_of_le t.coe_nonneg] at hr
    rw [clampT_of_mem ⟨hr.1, hr.2.trans (by exact_mod_cast ht)⟩]

end TestFacts

section Case1

variable {P : Params} {δ : ℝ} {w : ℕ → Idx P.d} {N : ℕ} {g : ℝ → ℝ → ℝ}

/-- `F(t, (x, u)) = g_t(x_j) - u₀`. -/
def F1 (g : ℝ → ℝ → ℝ) (j : Fin N) : ℝ → Est N 1 → ℝ := fun t y => g t (y.1 j) - y.2 0

lemma contDiff_F1 (hg : ContDiff ℝ 2 (Function.uncurry g)) (j : Fin N) :
    ContDiff ℝ 2 (Function.uncurry (F1 g j)) := by
  have hp : ContDiff ℝ 2 fun p : ℝ × Est N 1 => p.2.1 j :=
    by fun_prop
  have h1 : ContDiff ℝ 2 fun p : ℝ × Est N 1 => Function.uncurry g (p.1, p.2.1 j) :=
    hg.comp (contDiff_fst.prodMk hp)
  exact h1.sub (by fun_prop : ContDiff ℝ 2 fun p : ℝ × Est N 1 => p.2.2 0)

lemma xper_F1 (hg : IsTest g) (j : Fin N) : XPer (F1 g j) := by
  intro t y cc
  simp only [F1, shiftX, Prod.fst_add, Prod.snd_add, Pi.add_apply, Pi.zero_apply, add_zero]
  rw [per_int (test_per_g hg t) (y.1 j) (cc j)]

lemma F1_dir (hg : ContDiff ℝ 2 (Function.uncurry g)) (j : Fin N) (r : ℝ) (y v : Est N 1) :
    _root_.deriv (fun s : ℝ => F1 g j r (y + s • v)) 0 = dθ g r (y.1 j) * v.1 j - v.2 0 := by
  have hs : (fun s : ℝ => F1 g j r (y + s • v)) =
      fun s => g r (y.1 j + s * v.1 j) - (y.2 0 + s * v.2 0) := by
    funext s; simp [F1]
  rw [hs]
  have h2 : HasDerivAt (fun s : ℝ => y.2 0 + s * v.2 0) (v.2 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v.2 0)).const_add (y.2 0)
  have := (line_g hg r (y.1 j) (v.1 j) 0).sub h2
  have h3 := this.deriv
  simp only [zero_mul, add_zero] at h3
  exact h3

lemma F1_dir2 (hg : ContDiff ℝ 2 (Function.uncurry g)) (j : Fin N) (r : ℝ) (y v : Est N 1) :
    _root_.deriv (_root_.deriv (fun s : ℝ => F1 g j r (y + s • v))) 0 =
      dθθ g r (y.1 j) * v.1 j * v.1 j := by
  have hs : _root_.deriv (fun s : ℝ => F1 g j r (y + s • v)) =
      fun s => dθ g r (y.1 j + s * v.1 j) * v.1 j - v.2 0 := by
    funext s
    have hs0 : (fun s : ℝ => F1 g j r (y + s • v)) =
        fun s => g r (y.1 j + s * v.1 j) - (y.2 0 + s * v.2 0) := by
      funext s; simp [F1]
    rw [hs0]
    have h2 : HasDerivAt (fun s : ℝ => y.2 0 + s * v.2 0) (v.2 0) s := by
      simpa using ((hasDerivAt_id s).mul_const (v.2 0)).const_add (y.2 0)
    exact ((line_g hg r (y.1 j) (v.1 j) s).sub h2).deriv
  rw [hs]
  simpa using ((line_dθ hg r (y.1 j) (v.1 j) 0).sub_const (v.2 0)).deriv

end Case1

section Case1b

variable {P : Params} {δ : ℝ} {w : ℕ → Idx P.d} {N : ℕ} {g : ℝ → ℝ → ℝ}
  {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def c1 (g : ℝ → ℝ → ℝ) (j : Fin N) : (Fin N → ℝ) → Fin 1 → ℝ := fun x _ => g 0 (x j)

def h1 (P : Params) (δ : ℝ) (w : ℕ → Idx P.d) (N : ℕ) (g : ℝ → ℝ → ℝ) (j : Fin N) :
    ℝ → (Fin N → ℝ) → Fin 1 → ℝ := fun r x _ => gi P δ w N g j r x

lemma hL_case1 (hg : IsTest g) (j : Fin N) (T : ℝ≥0) :
    ∀ r ∈ Icc (0 : ℝ) T, ∀ y, genF (F1 g j) (betaT P δ w N (h1 P δ w N g j) T)
      (ContinuousLinearMap.inl ℝ (Fin N → ℝ) (Fin 1 → ℝ)) r y = 0 := by
  intro r hr y
  have hF : Smooth2 (F1 g j) := Smooth2.of_contDiff (contDiff_F1 hg.1 j)
  rw [genF_eq_lines hF]
  have t1 : _root_.deriv (fun s => F1 g j s y) r = dt g r (y.1 j) :=
    ((hasDerivAt_g_t hg.1 r (y.1 j)).sub_const (y.2 0)).deriv
  have t2 : ∑ l : Fin N, _root_.deriv (_root_.deriv (fun s : ℝ =>
      F1 g j r (y + s • ((Pi.single l (1 : ℝ) : Fin N → ℝ), (0 : Fin 1 → ℝ))))) 0 =
        dθθ g r (y.1 j) := by
    simp_rw [F1_dir2 hg.1]
    simp [Pi.single_apply]
  have t3 : _root_.deriv (fun s : ℝ => F1 g j r (y + s • betaT P δ w N (h1 P δ w N g j) T r y)) 0
      = dθ g r (y.1 j) * drift P δ w N y.1 j - gi P δ w N g j r y.1 := by
    rw [F1_dir hg.1]
    simp [betaT, h1, clampT_of_mem hr]
  rw [t1, t2, t3]
  unfold gi
  ring

/-- **`partMart_mart`** for any filtered particle system. -/
theorem partMart_mart_of {S : ParticleSystem P δ w N μ} (FD : FiltData S) (hg : IsTest g)
    (j : Fin N) : Martingale (partProc S g j) FD.ℱ μ := by
  refine martingale_of_local fun T => ?_
  have hF : Smooth2 (F1 g j) := Smooth2.of_contDiff (contDiff_F1 hg.1 j)
  obtain ⟨G, hG, hGt⟩ := master FD (c := c1 g j) (h := h1 P δ w N g j)
    (continuous_pi fun _ => (hg.1.continuous.comp (continuous_const.prodMk
      ((continuous_apply j)))))
    (fun x cc => funext fun _ => by
      simp only [c1, Pi.add_apply]; exact per_int (test_per_g hg 0) (x j) (cc j))
    (continuous_pi fun _ => test_continuous_gi hg j)
    (fun r x cc => funext fun _ => test_per_gi hg j r x cc)
    hF (xper_F1 hg j) T (hL_case1 hg j T)
  refine ⟨G, hG, fun t ht => funext fun ω => ?_⟩
  rw [hGt t ht ω]
  simp only [F1, Yst, Ust, c1, h1, partProc, partMart]
  rw [integral_clamp (fun r x => gi P δ w N g j r x) (fun r => S.φ r.toNNReal ω) ht]
  have e : (∫ r in (0 : ℝ)..t, gi P δ w N g j r (S.φ r.toNNReal ω)) =
      ∫ s in (0 : ℝ)..t, genInt P δ w N g (fun s => S.φ s ω) j s := rfl
  rw [e]
  simp
  ring

end Case1b

section Case2

variable {P : Params} {δ : ℝ} {w : ℕ → Idx P.d} {N : ℕ} {g g' : ℝ → ℝ → ℝ}
  {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

lemma lineP (hg : ContDiff ℝ 2 (Function.uncurry g)) (r x a u b s : ℝ) :
    HasDerivAt (fun s => g r (x + s * a) - (u + s * b)) (dθ g r (x + s * a) * a - b) s := by
  have h2 : HasDerivAt (fun s : ℝ => u + s * b) b s := by
    simpa using ((hasDerivAt_id s).mul_const b).const_add u
  exact (line_g hg r x a s).sub h2

lemma lineP' (hg : ContDiff ℝ 2 (Function.uncurry g)) (r x a b s : ℝ) :
    HasDerivAt (fun s => dθ g r (x + s * a) * a - b) (dθθ g r (x + s * a) * a * a) s := by
  simpa using (line_dθ hg r x a s).sub_const b

lemma sum_single_mul (j j' : Fin N) :
    ∑ l : Fin N, ((Pi.single l (1 : ℝ) : Fin N → ℝ) j * (Pi.single l (1 : ℝ) : Fin N → ℝ) j') =
      if j = j' then 1 else 0 := by
  by_cases h : j = j'
  · subst h; simp [Pi.single_apply]
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hl : j = l
    · subst hl; simp [Pi.single_apply, Ne.symm h]
    · simp [Pi.single_apply, hl, Ne.symm hl]

/-- `F(t,(x,u)) = (g_t(x_j) - u₀)(g'_t(x_{j'}) - u₁) - u₂`. -/
def F2 (g g' : ℝ → ℝ → ℝ) (j j' : Fin N) : ℝ → Est N 3 → ℝ := fun t y =>
  (g t (y.1 j) - y.2 0) * (g' t (y.1 j') - y.2 1) - y.2 2

lemma contDiff_F2 (hg : ContDiff ℝ 2 (Function.uncurry g)) (hg' : ContDiff ℝ 2 (Function.uncurry g'))
    (j j' : Fin N) : ContDiff ℝ 2 (Function.uncurry (F2 g g' j j')) := by
  have hp : ContDiff ℝ 2 fun p : ℝ × Est N 3 => p.2.1 j := by fun_prop
  have hp' : ContDiff ℝ 2 fun p : ℝ × Est N 3 => p.2.1 j' := by fun_prop
  have h1 : ContDiff ℝ 2 fun p : ℝ × Est N 3 => Function.uncurry g (p.1, p.2.1 j) :=
    hg.comp (contDiff_fst.prodMk hp)
  have h1' : ContDiff ℝ 2 fun p : ℝ × Est N 3 => Function.uncurry g' (p.1, p.2.1 j') :=
    hg'.comp (contDiff_fst.prodMk hp')
  have u0 : ContDiff ℝ 2 fun p : ℝ × Est N 3 => p.2.2 0 := by fun_prop
  have u1 : ContDiff ℝ 2 fun p : ℝ × Est N 3 => p.2.2 1 := by fun_prop
  have u2 : ContDiff ℝ 2 fun p : ℝ × Est N 3 => p.2.2 2 := by fun_prop
  exact ((h1.sub u0).mul (h1'.sub u1)).sub u2

lemma xper_F2 (hg : IsTest g) (hg' : IsTest g') (j j' : Fin N) : XPer (F2 g g' j j') := by
  intro t y cc
  simp only [F2, shiftX, Prod.fst_add, Prod.snd_add, Pi.add_apply, Pi.zero_apply, add_zero]
  rw [per_int (test_per_g hg t) (y.1 j) (cc j), per_int (test_per_g hg' t) (y.1 j') (cc j')]

lemma F2_line (j j' : Fin N) (r : ℝ) (y v : Est N 3) :
    (fun s : ℝ => F2 g g' j j' r (y + s • v)) = fun s =>
      (g r (y.1 j + s * v.1 j) - (y.2 0 + s * v.2 0)) *
        (g' r (y.1 j' + s * v.1 j') - (y.2 1 + s * v.2 1)) - (y.2 2 + s * v.2 2) := by
  funext s; simp [F2]

lemma F2_dir (hg : ContDiff ℝ 2 (Function.uncurry g)) (hg' : ContDiff ℝ 2 (Function.uncurry g'))
    (j j' : Fin N) (r : ℝ) (y v : Est N 3) :
    _root_.deriv (fun s : ℝ => F2 g g' j j' r (y + s • v)) 0 =
      (dθ g r (y.1 j) * v.1 j - v.2 0) * (g' r (y.1 j') - y.2 1) +
        (g r (y.1 j) - y.2 0) * (dθ g' r (y.1 j') * v.1 j' - v.2 1) - v.2 2 := by
  rw [F2_line]
  have h3 : HasDerivAt (fun s : ℝ => y.2 2 + s * v.2 2) (v.2 2) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v.2 2)).const_add (y.2 2)
  have := (((lineP hg r (y.1 j) (v.1 j) (y.2 0) (v.2 0) 0).mul
    (lineP hg' r (y.1 j') (v.1 j') (y.2 1) (v.2 1) 0)).sub h3)
  have h4 := this.deriv
  simp only [zero_mul, add_zero] at h4
  exact h4

lemma F2_dir2 (hg : ContDiff ℝ 2 (Function.uncurry g)) (hg' : ContDiff ℝ 2 (Function.uncurry g'))
    (j j' : Fin N) (r : ℝ) (y v : Est N 3) :
    _root_.deriv (_root_.deriv (fun s : ℝ => F2 g g' j j' r (y + s • v))) 0 =
      dθθ g r (y.1 j) * v.1 j * v.1 j * (g' r (y.1 j') - y.2 1) +
        2 * ((dθ g r (y.1 j) * v.1 j - v.2 0) * (dθ g' r (y.1 j') * v.1 j' - v.2 1)) +
        (g r (y.1 j) - y.2 0) * (dθθ g' r (y.1 j') * v.1 j' * v.1 j') := by
  rw [F2_line]
  have hd : ∀ s : ℝ, HasDerivAt (fun s : ℝ =>
      (g r (y.1 j + s * v.1 j) - (y.2 0 + s * v.2 0)) *
        (g' r (y.1 j' + s * v.1 j') - (y.2 1 + s * v.2 1)) - (y.2 2 + s * v.2 2))
      ((dθ g r (y.1 j + s * v.1 j) * v.1 j - v.2 0) *
          (g' r (y.1 j' + s * v.1 j') - (y.2 1 + s * v.2 1)) +
        (g r (y.1 j + s * v.1 j) - (y.2 0 + s * v.2 0)) *
          (dθ g' r (y.1 j' + s * v.1 j') * v.1 j' - v.2 1) - v.2 2) s := by
    intro s
    have h3 : HasDerivAt (fun s : ℝ => y.2 2 + s * v.2 2) (v.2 2) s := by
      simpa using ((hasDerivAt_id s).mul_const (v.2 2)).const_add (y.2 2)
    exact ((lineP hg r (y.1 j) (v.1 j) (y.2 0) (v.2 0) s).mul
      (lineP hg' r (y.1 j') (v.1 j') (y.2 1) (v.2 1) s)).sub h3
  have e : _root_.deriv (fun s : ℝ =>
      (g r (y.1 j + s * v.1 j) - (y.2 0 + s * v.2 0)) *
        (g' r (y.1 j' + s * v.1 j') - (y.2 1 + s * v.2 1)) - (y.2 2 + s * v.2 2)) =
      fun s => (dθ g r (y.1 j + s * v.1 j) * v.1 j - v.2 0) *
          (g' r (y.1 j' + s * v.1 j') - (y.2 1 + s * v.2 1)) +
        (g r (y.1 j + s * v.1 j) - (y.2 0 + s * v.2 0)) *
          (dθ g' r (y.1 j' + s * v.1 j') * v.1 j' - v.2 1) - v.2 2 :=
    funext fun s => (hd s).deriv
  rw [e]
  have h5 := ((((lineP' hg r (y.1 j) (v.1 j) (v.2 0) 0).mul
      (lineP hg' r (y.1 j') (v.1 j') (y.2 1) (v.2 1) 0)).add
    ((lineP hg r (y.1 j) (v.1 j) (y.2 0) (v.2 0) 0).mul
      (lineP' hg' r (y.1 j') (v.1 j') (v.2 1) 0))).sub_const (v.2 2)).deriv
  refine h5.trans ?_
  simp only [zero_mul, add_zero]
  ring

end Case2

section Case2b

variable {P : Params} {δ : ℝ} {w : ℕ → Idx P.d} {N : ℕ} {g g' : ℝ → ℝ → ℝ}
  {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def c2 (g g' : ℝ → ℝ → ℝ) (j j' : Fin N) : (Fin N → ℝ) → Fin 3 → ℝ :=
  fun x => ![g 0 (x j), g' 0 (x j'), 0]

/-- The cross-variation integrand `𝟙_{j=j'} ∂_θ g ∂_θ g' (x_j)`. -/
def cv (g g' : ℝ → ℝ → ℝ) (j j' : Fin N) (r : ℝ) (x : Fin N → ℝ) : ℝ :=
  if j = j' then dθ g r (x j) * dθ g' r (x j) else 0

def h2 (P : Params) (δ : ℝ) (w : ℕ → Idx P.d) (N : ℕ) (g g' : ℝ → ℝ → ℝ) (j j' : Fin N) :
    ℝ → (Fin N → ℝ) → Fin 3 → ℝ :=
  fun r x => ![gi P δ w N g j r x, gi P δ w N g' j' r x, cv g g' j j' r x]

lemma continuous_cv (hg : IsTest g) (hg' : IsTest g') (j j' : Fin N) :
    Continuous fun p : ℝ × (Fin N → ℝ) => cv g g' j j' p.1 p.2 := by
  unfold cv
  by_cases h : j = j'
  · simp only [h, if_true]
    have hx : Continuous fun p : ℝ × (Fin N → ℝ) => (p.1, p.2 j') :=
      continuous_fst.prodMk ((continuous_apply j').comp continuous_snd)
    exact ((continuous_dθ hg.1).comp hx).mul ((continuous_dθ hg'.1).comp hx)
  · simp only [h, if_false]; exact continuous_const

lemma per_cv (hg : IsTest g) (hg' : IsTest g') (j j' : Fin N) (r : ℝ) :
    PerX (cv g g' j j' r) := by
  intro x cc
  unfold cv
  simp only [Pi.add_apply]
  rw [per_int (test_per_dθ hg r) (x j) (cc j), per_int (test_per_dθ hg' r) (x j) (cc j)]

lemma hL_case2 (hg : IsTest g) (hg' : IsTest g') (j j' : Fin N) (T : ℝ≥0) :
    ∀ r ∈ Icc (0 : ℝ) T, ∀ y, genF (F2 g g' j j') (betaT P δ w N (h2 P δ w N g g' j j') T)
      (ContinuousLinearMap.inl ℝ (Fin N → ℝ) (Fin 3 → ℝ)) r y = 0 := by
  intro r hr y
  have hF : Smooth2 (F2 g g' j j') := Smooth2.of_contDiff (contDiff_F2 hg.1 hg'.1 j j')
  rw [genF_eq_lines hF]
  have t1 : _root_.deriv (fun s => F2 g g' j j' s y) r =
      dt g r (y.1 j) * (g' r (y.1 j') - y.2 1) + (g r (y.1 j) - y.2 0) * dt g' r (y.1 j') := by
    have := (((hasDerivAt_g_t hg.1 r (y.1 j)).sub_const (y.2 0)).mul
      ((hasDerivAt_g_t hg'.1 r (y.1 j')).sub_const (y.2 1))).sub_const (y.2 2)
    exact this.deriv
  have t2 : ∑ l : Fin N, _root_.deriv (_root_.deriv (fun s : ℝ =>
      F2 g g' j j' r (y + s • ((Pi.single l (1 : ℝ) : Fin N → ℝ), (0 : Fin 3 → ℝ))))) 0 =
        dθθ g r (y.1 j) * (g' r (y.1 j') - y.2 1) +
          2 * ((if j = j' then 1 else 0) * (dθ g r (y.1 j) * dθ g' r (y.1 j'))) +
          (g r (y.1 j) - y.2 0) * dθθ g' r (y.1 j') := by
    have key : ∀ l : Fin N, _root_.deriv (_root_.deriv (fun s : ℝ =>
        F2 g g' j j' r (y + s • ((Pi.single l (1 : ℝ) : Fin N → ℝ), (0 : Fin 3 → ℝ))))) 0 =
        (dθθ g r (y.1 j) * (g' r (y.1 j') - y.2 1)) *
            ((Pi.single l (1 : ℝ) : Fin N → ℝ) j * (Pi.single l (1 : ℝ) : Fin N → ℝ) j) +
          (2 * (dθ g r (y.1 j) * dθ g' r (y.1 j'))) *
            ((Pi.single l (1 : ℝ) : Fin N → ℝ) j * (Pi.single l (1 : ℝ) : Fin N → ℝ) j') +
          ((g r (y.1 j) - y.2 0) * dθθ g' r (y.1 j')) *
            ((Pi.single l (1 : ℝ) : Fin N → ℝ) j' * (Pi.single l (1 : ℝ) : Fin N → ℝ) j') :=
      fun l => by
        rw [F2_dir2 hg.1 hg'.1]
        simp only [Pi.zero_apply, sub_zero]
        ring
    simp_rw [key]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, sum_single_mul, sum_single_mul, sum_single_mul]
    simp
  have t3 : _root_.deriv (fun s : ℝ =>
      F2 g g' j j' r (y + s • betaT P δ w N (h2 P δ w N g g' j j') T r y)) 0 =
      (dθ g r (y.1 j) * drift P δ w N y.1 j - gi P δ w N g j r y.1) * (g' r (y.1 j') - y.2 1) +
        (g r (y.1 j) - y.2 0) * (dθ g' r (y.1 j') * drift P δ w N y.1 j' -
          gi P δ w N g' j' r y.1) - cv g g' j j' r y.1 := by
    rw [F2_dir hg.1 hg'.1]
    simp [betaT, h2, clampT_of_mem hr]
  rw [t1, t2, t3]
  unfold gi cv
  by_cases h : j = j'
  · subst h; simp only [ite_true]; ring
  · simp only [h, ite_false]; ring

/-- **`covariation`** for any filtered particle system. -/
theorem covariation_of {S : ParticleSystem P δ w N μ} (FD : FiltData S) (hg : IsTest g)
    (hg' : IsTest g') (j j' : Fin N) : Martingale (covProc S g g' j j') FD.ℱ μ := by
  refine martingale_of_local fun T => ?_
  have hF : Smooth2 (F2 g g' j j') := Smooth2.of_contDiff (contDiff_F2 hg.1 hg'.1 j j')
  obtain ⟨G, hG, hGt⟩ := master FD (c := c2 g g' j j') (h := h2 P δ w N g g' j j')
    (continuous_pi fun i => by
      fin_cases i
      · exact hg.1.continuous.comp (continuous_const.prodMk (continuous_apply j))
      · exact hg'.1.continuous.comp (continuous_const.prodMk (continuous_apply j'))
      · exact continuous_const)
    (fun x cc => funext fun i => by
      fin_cases i
      · simp only [c2, Pi.add_apply]; exact per_int (test_per_g hg 0) (x j) (cc j)
      · simp only [c2, Pi.add_apply]; exact per_int (test_per_g hg' 0) (x j') (cc j')
      · simp [c2])
    (continuous_pi fun i => by
      fin_cases i
      · exact test_continuous_gi hg j
      · exact test_continuous_gi hg' j'
      · exact continuous_cv hg hg' j j')
    (fun r x cc => funext fun i => by
      fin_cases i
      · exact test_per_gi hg j r x cc
      · exact test_per_gi hg' j' r x cc
      · exact per_cv hg hg' j j' r x cc)
    hF (xper_F2 hg hg' j j') T (hL_case2 hg hg' j j' T)
  refine ⟨G, hG, fun t ht => funext fun ω => ?_⟩
  rw [hGt t ht ω]
  simp only [F2, Yst, Ust, c2, h2, covProc, partProc, partMart]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Nat.reduceAdd]
  rw [integral_clamp (fun r x => gi P δ w N g j r x) (fun r => S.φ r.toNNReal ω) ht,
    integral_clamp (fun r x => gi P δ w N g' j' r x) (fun r => S.φ r.toNNReal ω) ht,
    integral_clamp (fun r x => cv g g' j j' r x) (fun r => S.φ r.toNNReal ω) ht]
  have e1 : (∫ r in (0 : ℝ)..t, gi P δ w N g j r (S.φ r.toNNReal ω)) =
      ∫ s in (0 : ℝ)..t, genInt P δ w N g (fun s => S.φ s ω) j s := rfl
  have e2 : (∫ r in (0 : ℝ)..t, gi P δ w N g' j' r (S.φ r.toNNReal ω)) =
      ∫ s in (0 : ℝ)..t, genInt P δ w N g' (fun s => S.φ s ω) j' s := rfl
  rw [e1, e2]
  by_cases h : j = j'
  · subst h
    simp [cv]
    ring
  · simp [cv, h]
    ring

end Case2b

section Case3

variable {P : Params} {δ : ℝ} {w : ℕ → Idx P.d} {N : ℕ}
  {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  (W : Fin N → ℝ) (α : ℝ) (G : Fin N → ℝ → ℝ → ℝ)

lemma lineM (hG : ∀ j, ContDiff ℝ 2 (Function.uncurry (G j))) (r : ℝ) (x a : Fin N → ℝ)
    (u b s : ℝ) :
    HasDerivAt (fun s => ∑ j, W j * G j r (x j + s * a j) - (u + s * b))
      (∑ j, W j * (dθ (G j) r (x j + s * a j) * a j) - b) s := by
  have h2 : HasDerivAt (fun s : ℝ => u + s * b) b s := by
    simpa using ((hasDerivAt_id s).mul_const b).const_add u
  have h1 := HasDerivAt.fun_sum (u := Finset.univ) (fun j _ =>
    (line_g (hG j) r (x j) (a j) s).const_mul (W j))
  exact h1.sub h2

lemma lineM' (hG : ∀ j, ContDiff ℝ 2 (Function.uncurry (G j))) (r : ℝ) (x a : Fin N → ℝ)
    (b s : ℝ) :
    HasDerivAt (fun s => ∑ j, W j * (dθ (G j) r (x j + s * a j) * a j) - b)
      (∑ j, W j * (dθθ (G j) r (x j + s * a j) * a j * a j)) s := by
  have h1 := HasDerivAt.fun_sum (u := Finset.univ) (fun j _ =>
    (line_dθ (hG j) r (x j) (a j) s).const_mul (W j))
  simpa using h1.sub_const b

/-- `F(t,(x,u)) = exp(α (∑_j W_j G_j(t,x_j) - u₀) - α²/2 u₁)`. -/
def F3 : ℝ → Est N 2 → ℝ := fun t y =>
  Real.exp (α * (∑ j, W j * G j t (y.1 j) - y.2 0) - α ^ 2 / 2 * y.2 1)

variable {W α G}

lemma contDiff_F3 (hG : ∀ j, ContDiff ℝ 2 (Function.uncurry (G j))) :
    ContDiff ℝ 2 (Function.uncurry (F3 W α G)) := by
  have hs : ContDiff ℝ 2 fun p : ℝ × Est N 2 =>
      ∑ j, W j * Function.uncurry (G j) (p.1, p.2.1 j) :=
    by
      refine ContDiff.sum fun j _ => ?_
      exact contDiff_const.mul ((hG j).comp (contDiff_fst.prodMk (by fun_prop)))
  have u0 : ContDiff ℝ 2 fun p : ℝ × Est N 2 => p.2.2 0 := by fun_prop
  have u1 : ContDiff ℝ 2 fun p : ℝ × Est N 2 => p.2.2 1 := by fun_prop
  exact ContDiff.exp ((contDiff_const.mul (hs.sub u0)).sub (contDiff_const.mul u1))

lemma xper_F3 (hG : ∀ j, IsTest (G j)) : XPer (F3 W α G) := by
  intro t y cc
  simp only [F3, shiftX, Prod.fst_add, Prod.snd_add, Pi.add_apply, Pi.zero_apply, add_zero]
  have e : ∀ j ∈ (Finset.univ : Finset (Fin N)),
      W j * G j t (y.1 j + 2 * Real.pi * (cc j)) = W j * G j t (y.1 j) := fun j _ => by
    rw [per_int (test_per_g (hG j) t) (y.1 j) (cc j)]
  rw [Finset.sum_congr rfl e]

lemma F3_line (r : ℝ) (y v : Est N 2) :
    (fun s : ℝ => F3 W α G r (y + s • v)) = fun s =>
      Real.exp (α * (∑ j, W j * G j r (y.1 j + s * v.1 j) - (y.2 0 + s * v.2 0)) -
        α ^ 2 / 2 * (y.2 1 + s * v.2 1)) := by
  funext s; simp [F3]

lemma F3_hasDeriv (hG : ∀ j, ContDiff ℝ 2 (Function.uncurry (G j))) (r : ℝ) (y v : Est N 2)
    (s : ℝ) :
    HasDerivAt (fun s : ℝ => Real.exp (α * (∑ j, W j * G j r (y.1 j + s * v.1 j) -
        (y.2 0 + s * v.2 0)) - α ^ 2 / 2 * (y.2 1 + s * v.2 1)))
      (Real.exp (α * (∑ j, W j * G j r (y.1 j + s * v.1 j) - (y.2 0 + s * v.2 0)) -
          α ^ 2 / 2 * (y.2 1 + s * v.2 1)) *
        (α * (∑ j, W j * (dθ (G j) r (y.1 j + s * v.1 j) * v.1 j) - v.2 0) -
          α ^ 2 / 2 * v.2 1)) s := by
  have hM := lineM W G hG r y.1 v.1 (y.2 0) (v.2 0) s
  have h1 : HasDerivAt (fun s : ℝ => y.2 1 + s * v.2 1) (v.2 1) s := by
    simpa using ((hasDerivAt_id s).mul_const (v.2 1)).const_add (y.2 1)
  exact ((hM.const_mul α).sub (h1.const_mul (α ^ 2 / 2))).exp

lemma F3_dir (hG : ∀ j, ContDiff ℝ 2 (Function.uncurry (G j))) (r : ℝ) (y v : Est N 2) :
    _root_.deriv (fun s : ℝ => F3 W α G r (y + s • v)) 0 =
      Real.exp (α * (∑ j, W j * G j r (y.1 j) - y.2 0) - α ^ 2 / 2 * y.2 1) *
        (α * (∑ j, W j * (dθ (G j) r (y.1 j) * v.1 j) - v.2 0) - α ^ 2 / 2 * v.2 1) := by
  rw [F3_line]
  have := (F3_hasDeriv (W := W) (α := α) hG r y v 0).deriv
  simpa using this

lemma F3_dir2 (hG : ∀ j, ContDiff ℝ 2 (Function.uncurry (G j))) (r : ℝ) (y v : Est N 2) :
    _root_.deriv (_root_.deriv (fun s : ℝ => F3 W α G r (y + s • v))) 0 =
      Real.exp (α * (∑ j, W j * G j r (y.1 j) - y.2 0) - α ^ 2 / 2 * y.2 1) *
        ((α * (∑ j, W j * (dθ (G j) r (y.1 j) * v.1 j) - v.2 0) - α ^ 2 / 2 * v.2 1) ^ 2 +
          α * ∑ j, W j * (dθθ (G j) r (y.1 j) * v.1 j * v.1 j)) := by
  rw [F3_line]
  have e : _root_.deriv (fun s : ℝ => Real.exp (α * (∑ j, W j * G j r (y.1 j + s * v.1 j) -
        (y.2 0 + s * v.2 0)) - α ^ 2 / 2 * (y.2 1 + s * v.2 1))) =
      fun s => Real.exp (α * (∑ j, W j * G j r (y.1 j + s * v.1 j) - (y.2 0 + s * v.2 0)) -
          α ^ 2 / 2 * (y.2 1 + s * v.2 1)) *
        (α * (∑ j, W j * (dθ (G j) r (y.1 j + s * v.1 j) * v.1 j) - v.2 0) -
          α ^ 2 / 2 * v.2 1) := funext fun s => (F3_hasDeriv (W := W) (α := α) hG r y v s).deriv
  rw [e]
  have hL' := ((lineM' W G hG r y.1 v.1 (v.2 0) 0).const_mul α).sub_const (α ^ 2 / 2 * v.2 1)
  have h5 := ((F3_hasDeriv (W := W) (α := α) hG r y v 0).mul hL').deriv
  refine h5.trans ?_
  simp only [zero_mul, add_zero]
  ring

end Case3

section Case3b

variable {P : Params} {δ : ℝ} {w : ℕ → Idx P.d} {N : ℕ}
  {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : Fin N → ℝ} {α : ℝ} {G : Fin N → ℝ → ℝ → ℝ}

lemma sum_mul_single (f : Fin N → ℝ) (l : Fin N) :
    ∑ j, f j * (Pi.single l (1 : ℝ) : Fin N → ℝ) j = f l := by
  simp [Pi.single_apply]

lemma conv_t3 (E a c : ℝ) (A B C : Fin N → ℝ) :
    E * (a * (∑ j, A j - ∑ j, B j) - c * ∑ j, C j) =
      ∑ j, E * (a * (A j - B j) - c * C j) := by
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum]

def c3 (W : Fin N → ℝ) (G : Fin N → ℝ → ℝ → ℝ) : (Fin N → ℝ) → Fin 2 → ℝ :=
  fun x => ![∑ j, W j * G j 0 (x j), 0]

def h3 (P : Params) (δ : ℝ) (w : ℕ → Idx P.d) (N : ℕ) (W : Fin N → ℝ)
    (G : Fin N → ℝ → ℝ → ℝ) : ℝ → (Fin N → ℝ) → Fin 2 → ℝ :=
  fun r x => ![∑ j, W j * gi P δ w N (G j) j r x, ∑ j, W j ^ 2 * (dθ (G j) r (x j)) ^ 2]

lemma c3_cont (hG : ∀ j, IsTest (G j)) : Continuous (c3 W G) := by
  refine continuous_pi fun i => ?_
  fin_cases i
  · change Continuous fun a : Fin N → ℝ => ∑ j, W j * G j 0 (a j)
    exact continuous_finsetSum _ fun j _ => continuous_const.mul
      ((hG j).1.continuous.comp (continuous_const.prodMk (continuous_apply j)))
  · exact continuous_const

lemma c3_per (hG : ∀ j, IsTest (G j)) : PerX (c3 W G) := by
  intro x cc
  funext i
  fin_cases i
  · change ∑ j, W j * G j 0 ((x + fun i => 2 * Real.pi * (cc i)) j) = ∑ j, W j * G j 0 (x j)
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.add_apply]
    rw [per_int (test_per_g (hG j) 0) (x j) (cc j)]
  · rfl

lemma h3_cont (hG : ∀ j, IsTest (G j)) :
    Continuous fun p : ℝ × (Fin N → ℝ) => h3 P δ w N W G p.1 p.2 := by
  refine continuous_pi fun i => ?_
  fin_cases i
  · change Continuous fun p : ℝ × (Fin N → ℝ) => ∑ j, W j * gi P δ w N (G j) j p.1 p.2
    exact continuous_finsetSum _ fun j _ => continuous_const.mul ((test_continuous_gi (hG j) j))
  · change Continuous fun p : ℝ × (Fin N → ℝ) => ∑ j, W j ^ 2 * (dθ (G j) p.1 (p.2 j)) ^ 2
    exact continuous_finsetSum _ fun j _ => continuous_const.mul
      (((continuous_dθ (hG j).1).comp (continuous_fst.prodMk
        ((continuous_apply j : Continuous fun a : Fin N → ℝ => a j).comp continuous_snd))).pow 2)

lemma h3_per (hG : ∀ j, IsTest (G j)) (r : ℝ) : PerX (h3 P δ w N W G r) := by
  intro x cc
  funext i
  fin_cases i
  · change ∑ j, W j * gi P δ w N (G j) j r (x + fun i => 2 * Real.pi * (cc i)) =
      ∑ j, W j * gi P δ w N (G j) j r x
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [test_per_gi (hG j) j r x cc]
  · change ∑ j, W j ^ 2 * (dθ (G j) r ((x + fun i => 2 * Real.pi * (cc i)) j)) ^ 2 =
      ∑ j, W j ^ 2 * (dθ (G j) r (x j)) ^ 2
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.add_apply]
    rw [per_int (test_per_dθ (hG j) r) (x j) (cc j)]

lemma hL_case3 (hG : ∀ j, IsTest (G j)) (T : ℝ≥0) :
    ∀ r ∈ Icc (0 : ℝ) T, ∀ y, genF (F3 W α G) (betaT P δ w N (h3 P δ w N W G) T)
      (ContinuousLinearMap.inl ℝ (Fin N → ℝ) (Fin 2 → ℝ)) r y = 0 := by
  intro r hr y
  have hG1 : ∀ j, ContDiff ℝ 2 (Function.uncurry (G j)) := fun j => (hG j).1
  have hF : Smooth2 (F3 W α G) := Smooth2.of_contDiff (contDiff_F3 hG1)
  rw [genF_eq_lines hF]
  set E := Real.exp (α * (∑ j, W j * G j r (y.1 j) - y.2 0) - α ^ 2 / 2 * y.2 1) with hE
  have t1 : _root_.deriv (fun s => F3 W α G s y) r =
      ∑ j, E * (α * (W j * dt (G j) r (y.1 j))) := by
    have h1 : HasDerivAt (fun s => ∑ j, W j * G j s (y.1 j)) (∑ j, W j * dt (G j) r (y.1 j)) r :=
      HasDerivAt.fun_sum fun j _ => (hasDerivAt_g_t (hG1 j) r (y.1 j)).const_mul (W j)
    have h2 := ((((h1.sub_const (y.2 0)).const_mul α).sub_const (α ^ 2 / 2 * y.2 1)).exp).deriv
    have e : (fun s => F3 W α G s y) = fun s => Real.exp (α * (∑ j, W j * G j s (y.1 j) - y.2 0)
        - α ^ 2 / 2 * y.2 1) := by funext s; simp [F3]
    rw [e, h2, ← hE]
    simp only [Finset.mul_sum]
  have t2 : ∑ l : Fin N, _root_.deriv (_root_.deriv (fun s : ℝ =>
      F3 W α G r (y + s • ((Pi.single l (1 : ℝ) : Fin N → ℝ), (0 : Fin 2 → ℝ))))) 0 =
        ∑ l : Fin N, E * ((α * (W l * dθ (G l) r (y.1 l))) ^ 2 +
          α * (W l * dθθ (G l) r (y.1 l))) := by
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [F3_dir2 hG1]
    have a1 : ∑ j, W j * (dθ (G j) r (y.1 j) * (Pi.single l (1 : ℝ) : Fin N → ℝ) j) =
        W l * dθ (G l) r (y.1 l) := by
      have := sum_mul_single (fun j => W j * dθ (G j) r (y.1 j)) l
      simpa [mul_assoc] using this
    have a2 : ∑ j, W j * (dθθ (G j) r (y.1 j) * (Pi.single l (1 : ℝ) : Fin N → ℝ) j *
        (Pi.single l (1 : ℝ) : Fin N → ℝ) j) = W l * dθθ (G l) r (y.1 l) := by
      simp [Pi.single_apply]
    simp only [Pi.zero_apply, sub_zero, mul_zero]
    rw [a1, a2]
  have t3 : _root_.deriv (fun s : ℝ =>
      F3 W α G r (y + s • betaT P δ w N (h3 P δ w N W G) T r y)) 0 =
      ∑ j, E * (α * (W j * (dθ (G j) r (y.1 j) * drift P δ w N y.1 j) -
          W j * gi P δ w N (G j) j r y.1) - α ^ 2 / 2 * (W j ^ 2 * dθ (G j) r (y.1 j) ^ 2)) := by
    rw [F3_dir hG1]
    simp only [betaT, h3, clampT_of_mem hr, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons]
    exact conv_t3 E α (α ^ 2 / 2) (fun j => W j * (dθ (G j) r (y.1 j) * drift P δ w N y.1 j))
      (fun j => W j * gi P δ w N (G j) j r y.1) (fun j => W j ^ 2 * dθ (G j) r (y.1 j) ^ 2)
  rw [t1, t2, t3, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j _ => ?_
  unfold gi
  ring

end Case3b

section Case3c

variable {P : Params} {δ : ℝ} {w : ℕ → Idx P.d} {N : ℕ}
  {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The `j`-th rotator's test function `F^{w j}`. -/
def Gf (w : ℕ → Idx P.d) (N : ℕ) (F : ℝ → Idx P.d → ℝ → ℝ) : Fin N → ℝ → ℝ → ℝ :=
  fun j s θ => F s (w j) θ

lemma continuous_gi_path (S : ParticleSystem P δ w N μ) {g : ℝ → ℝ → ℝ} (hg : IsTest g)
    (j : Fin N) (ω : Ω) :
    Continuous fun r : ℝ => gi P δ w N g j r (S.φ r.toNNReal ω) :=
  (test_continuous_gi hg j).comp
    (continuous_id.prodMk ((S.continuous_φ ω).comp continuous_real_toNNReal))

lemma continuous_dθ_path (S : ParticleSystem P δ w N μ) {g : ℝ → ℝ → ℝ} (hg : IsTest g)
    (j : Fin N) (ω : Ω) :
    Continuous fun r : ℝ => (dθ g r (S.φ r.toNNReal ω j)) ^ 2 :=
  (((continuous_dθ hg.1).comp (continuous_id.prodMk
    ((continuous_apply j).comp ((S.continuous_φ ω).comp continuous_real_toNNReal))))).pow 2

lemma Mproc_formula (S : ParticleSystem P δ w N μ) {F : ℝ → Idx P.d → ℝ → ℝ} (hF : IsTestVec F)
    (t : ℝ≥0) (ω : Ω) :
    Mproc S F t ω =
      ∑ j, wt P w N j * Gf w N F j t (S.φ t ω j) -
        (∑ j, wt P w N j * Gf w N F j 0 (S.φ 0 ω j) +
          ∫ r in (0 : ℝ)..t, ∑ j, wt P w N j *
            gi P δ w N (Gf w N F j) j r (S.φ r.toNNReal ω)) := by
  have hg : ∀ j, IsTest (Gf w N F j) := fun j => hF (w j)
  rw [ItoInterface.Mproc_eq_sum]
  rw [intervalIntegral.integral_finsetSum (fun (j : Fin N) _ =>
    ((continuous_gi_path S (hg j) j ω).const_mul (wt P w N j)).intervalIntegrable _ _)]
  simp only [partProc, partMart, intervalIntegral.integral_const_mul]
  have e : ∀ j : Fin N, (∫ s in (0 : ℝ)..t, genInt P δ w N (fun s θ => F s (w j) θ) (fun s => S.φ s ω) j s)
      = ∫ r in (0 : ℝ)..t, gi P δ w N (Gf w N F j) j r (S.φ r.toNNReal ω) :=
    fun j => rfl
  simp only [e, mul_sub, Finset.sum_sub_distrib, mul_add, Finset.sum_add_distrib, Gf]
  ring

lemma Aproc_formula (S : ParticleSystem P δ w N μ) {F : ℝ → Idx P.d → ℝ → ℝ} (hF : IsTestVec F)
    (t : ℝ≥0) (ω : Ω) :
    Aproc S F t ω = ∫ r in (0 : ℝ)..t, ∑ j, wt P w N j ^ 2 *
      (dθ (Gf w N F j) r (S.φ r.toNNReal ω j)) ^ 2 := by
  have hg : ∀ j, IsTest (Gf w N F j) := fun j => hF (w j)
  rw [Aproc, brPath_eq_sum]
  rw [intervalIntegral.integral_finsetSum (fun (j : Fin N) _ =>
    ((continuous_dθ_path S (hg j) j ω).const_mul (wt P w N j ^ 2)).intervalIntegrable _ _)]
  simp only [intervalIntegral.integral_const_mul]
  rfl

/-- **`expMart`** for any filtered particle system. -/
theorem expMart_of {S : ParticleSystem P δ w N μ} (FD : FiltData S)
    {F : ℝ → Idx P.d → ℝ → ℝ} (hF : IsTestVec F) (α : ℝ) :
    Supermartingale
      (fun t ω => Real.exp (α * Mproc S F t ω - α ^ 2 / 2 * Aproc S F t ω)) FD.ℱ μ := by
  have hG : ∀ j, IsTest (Gf w N F j) := fun j => hF (w j)
  refine Martingale.supermartingale ?_
  refine martingale_of_local fun T => ?_
  have hF3 : Smooth2 (F3 (wt P w N) α (Gf w N F)) :=
    Smooth2.of_contDiff (contDiff_F3 fun j => (hG j).1)
  obtain ⟨G', hG', hGt⟩ := master FD (c := c3 (wt P w N) (Gf w N F))
    (h := h3 P δ w N (wt P w N) (Gf w N F)) (c3_cont hG) (c3_per hG) (h3_cont hG) (h3_per hG)
    hF3 (xper_F3 hG) T (hL_case3 hG T)
  refine ⟨G' + fun _ _ => 1, hG'.add (martingale_const _ _ 1), fun t ht => funext fun ω => ?_⟩
  show G' t ω + 1 = _
  rw [hGt t ht ω, Mproc_formula S hF, Aproc_formula S hF]
  simp only [F3, Yst, Ust, c3, h3, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons]
  rw [integral_clamp (fun r x => ∑ j, wt P w N j * gi P δ w N (Gf w N F j) j r x)
      (fun r => S.φ r.toNNReal ω) ht,
    integral_clamp (fun r x => ∑ j, wt P w N j ^ 2 * (dθ (Gf w N F j) r (x j)) ^ 2)
      (fun r => S.φ r.toNNReal ω) ht]
  simp

end Case3c

end Kuramoto.T2

namespace Kuramoto
namespace Ito

open T2 MeasureTheory ProbabilityTheory

variable {P : Params} {δ : ℝ} {w : ℕ → Idx P.d} {N : ℕ} {Ω : Type*} [m : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **The Itô interface of any filtered particle system**: all the T2 fields are proved from the
generator martingale theorem. -/
def ofFiltration (S : ParticleSystem P δ w N μ) (FD : FiltData S) : ItoInterface S where
  ℱ := FD.ℱ
  adapted_B := FD.adapted_B
  adapted_φ := FD.adapted_φ
  indep_incr j s t hst := by
    refine indep_of_indep_of_le_left (FD.indep_vec s t hst) ?_
    refine measurable_iff_comap_le.1 ?_
    exact (measurable_pi_apply j).comp
      (comap_measurable (fun ω (j : Fin N) => S.B j t ω - S.B j s ω))
  partMart_mart g hg j := partMart_mart_of FD hg j
  covariation g g' hg hg' j j' := covariation_of FD hg hg' j j'
  expMart F hF α := expMart_of FD hF α

/-- The Itô interface of the particle system for its augmented natural filtration. -/
def aug (S : ParticleSystem P δ w N μ) : ItoInterface S :=
  ofFiltration S (FiltData.aug S)

end Ito
end Kuramoto
