module

public import KuramotoLean.T2.Corollaries
public import KuramotoLean.T2.CoshHessian
public import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-!
# T2-4b, part 1: the generator of the Pinelis cosh functional is nonpositive

For the augmented state `(φ, (V, Q₁, …, Qₙ))` the function
`F4 t (x, (V, Q)) = cosh (λ ‖(Σ_j W_j g_{ij}(t, x_j) - Q_i)_i‖) · exp (-(λ²/2) V)`
has generator `≤ 0` along the dynamics `dQ_i = Σ_j W_j gi_{ij} dt`, `dV = Σ_{i,j} W_j² (∂_θ g_{ij})² dt`.
-/

@[expose] public section

noncomputable section

namespace Kuramoto.T2

open MeasureTheory ProbabilityTheory Filter Topology Set Ito
open scoped NNReal ENNReal

section Line

abbrev EV (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {n : ℕ}

lemma hasDerivAt_vec {f : ℝ → Fin n → ℝ} {f' : Fin n → ℝ} {s : ℝ}
    (h : ∀ i, HasDerivAt (fun s => f s i) (f' i) s) :
    HasDerivAt (fun s => (WithLp.toLp 2 (f s) : EV n)) (WithLp.toLp 2 f' : EV n) s :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm.hasFDerivAt.comp_hasDerivAt s
    (hasDerivAt_pi.2 h)

/-- Chain rule for `cosh (λ‖·‖)` along a `C²` curve (first derivative). -/
lemma hasDerivAt_cosh_curve (lam : ℝ) {Φ : ℝ → EV n} {d : EV n} {s : ℝ}
    (hΦ : HasDerivAt Φ d s) :
    HasDerivAt (fun s => coshFun lam (Φ s)) (fderiv ℝ (coshFun lam) (Φ s) d) s :=
  (((coshFun_contDiff lam).differentiable (by simp)) (Φ s)).hasFDerivAt.comp_hasDerivAt s hΦ

/-- Chain rule for `cosh (λ‖·‖)` along a `C²` curve (second derivative). -/
lemma hasDerivAt_cosh_curve' (lam : ℝ) {Φ a b : ℝ → EV n} {s : ℝ}
    (hΦ : HasDerivAt Φ (a s) s) (ha : HasDerivAt a (b s) s) :
    HasDerivAt (fun s => fderiv ℝ (coshFun lam) (Φ s) (a s))
      (fderiv ℝ (fderiv ℝ (coshFun lam)) (Φ s) (a s) (a s) +
        fderiv ℝ (coshFun lam) (Φ s) (b s)) s := by
  have hd1 : Differentiable ℝ (fderiv ℝ (coshFun lam) : EV n → EV n →L[ℝ] ℝ) :=
    ((coshFun_contDiff lam).fderiv_right (m := 1) (by simp)).differentiable (by simp)
  have h1 := (hd1 (Φ s)).hasFDerivAt.comp_hasDerivAt s hΦ
  have h2 := h1.clm_apply ha
  simpa using h2

end Line


section Defs

variable {N n : ℕ} (W : Fin N → ℝ) (lam : ℝ) (G : Fin n → Fin N → ℝ → ℝ → ℝ)

/-- The vector `(Σ_j W_j g_{ij}(t, x_j) - Q_i)_i` of the state `(x, (V, Q))`. -/
def mvec (t : ℝ) (y : Est N (n + 1)) : EV n :=
  WithLp.toLp 2 fun i => ∑ j, W j * G i j t (y.1 j) - y.2 i.succ

/-- The Pinelis functional `cosh (λ ‖m‖) · exp (-(λ²/2) V)`. -/
def F4 : ℝ → Est N (n + 1) → ℝ := fun t y =>
  coshFun lam (mvec W G t y) * Real.exp (-(lam ^ 2 / 2) * y.2 0)

variable {W lam G}

lemma contDiff_mvec (hG : ∀ i j, ContDiff ℝ 2 (Function.uncurry (G i j))) :
    ContDiff ℝ 2 fun p : ℝ × Est N (n + 1) => mvec W G p.1 p.2 := by
  refine (contDiff_piLp 2).2 (fun i => ?_)
  have hs : ContDiff ℝ 2 fun p : ℝ × Est N (n + 1) =>
      ∑ j, W j * Function.uncurry (G i j) (p.1, p.2.1 j) := by
    refine ContDiff.sum fun j _ => ?_
    exact contDiff_const.mul ((hG i j).comp (contDiff_fst.prodMk (by fun_prop)))
  have u : ContDiff ℝ 2 fun p : ℝ × Est N (n + 1) => p.2.2 i.succ := by fun_prop
  exact hs.sub u

lemma contDiff_F4 (hG : ∀ i j, ContDiff ℝ 2 (Function.uncurry (G i j))) :
    ContDiff ℝ 2 (Function.uncurry (F4 W lam G)) := by
  have h1 : ContDiff ℝ 2 fun p : ℝ × Est N (n + 1) => coshFun lam (mvec W G p.1 p.2) :=
    ((coshFun_contDiff lam).of_le (by simp)).comp (contDiff_mvec hG)
  have u0 : ContDiff ℝ 2 fun p : ℝ × Est N (n + 1) => p.2.2 0 := by fun_prop
  exact h1.mul (ContDiff.exp (contDiff_const.mul u0))

lemma xper_F4 (hG : ∀ i j, IsTest (G i j)) : XPer (F4 W lam G) := by
  intro t y cc
  have e : mvec W G t (y + shiftX cc) = mvec W G t y := by
    unfold mvec
    congr 1
    funext i
    simp only [shiftX, Prod.fst_add, Prod.snd_add, Pi.add_apply, Pi.zero_apply, add_zero]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [per_int (test_per_g (hG i j) t) (y.1 j) (cc j)]
  have e0 : (y + shiftX cc).2 0 = y.2 0 := by simp [shiftX]
  simp only [F4, e, e0]

end Defs


section Lines

variable {N n : ℕ} {W : Fin N → ℝ} {lam : ℝ} {G : Fin n → Fin N → ℝ → ℝ → ℝ}

/-- First directional derivative vector of `mvec`. -/
def aV (W : Fin N → ℝ) (G : Fin n → Fin N → ℝ → ℝ → ℝ) (r : ℝ) (y v : Est N (n + 1)) : EV n :=
  WithLp.toLp 2 fun i => ∑ j, W j * (dθ (G i j) r (y.1 j) * v.1 j) - v.2 i.succ

/-- Second directional derivative vector of `mvec`. -/
def bV (W : Fin N → ℝ) (G : Fin n → Fin N → ℝ → ℝ → ℝ) (r : ℝ) (y v : Est N (n + 1)) : EV n :=
  WithLp.toLp 2 fun i => ∑ j, W j * (dθθ (G i j) r (y.1 j) * v.1 j * v.1 j)

/-- Time derivative vector of `mvec`. -/
def tV (W : Fin N → ℝ) (G : Fin n → Fin N → ℝ → ℝ → ℝ) (r : ℝ) (y : Est N (n + 1)) : EV n :=
  WithLp.toLp 2 fun i => ∑ j, W j * dt (G i j) r (y.1 j)

lemma mvec_line (r s : ℝ) (y v : Est N (n + 1)) :
    mvec W G r (y + s • v) = WithLp.toLp 2 fun i =>
      ∑ j, W j * G i j r (y.1 j + s * v.1 j) - (y.2 i.succ + s * v.2 i.succ) := by
  simp [mvec]

lemma hasDerivAt_mvec_line (hG : ∀ i j, ContDiff ℝ 2 (Function.uncurry (G i j))) (r s : ℝ)
    (y v : Est N (n + 1)) :
    HasDerivAt (fun s => mvec W G r (y + s • v))
      (WithLp.toLp 2 fun i => ∑ j, W j * (dθ (G i j) r (y.1 j + s * v.1 j) * v.1 j) - v.2 i.succ) s := by
  simp only [mvec_line]
  exact hasDerivAt_vec fun i => lineM W (G i) (hG i) r y.1 v.1 (y.2 i.succ) (v.2 i.succ) s

lemma hasDerivAt_mvec_line' (hG : ∀ i j, ContDiff ℝ 2 (Function.uncurry (G i j))) (r s : ℝ)
    (y v : Est N (n + 1)) :
    HasDerivAt (fun s : ℝ => (WithLp.toLp 2 fun i => ∑ j, W j * (dθ (G i j) r (y.1 j + s * v.1 j) *
        v.1 j) - v.2 i.succ : EV n))
      (WithLp.toLp 2 fun i => ∑ j, W j * (dθθ (G i j) r (y.1 j + s * v.1 j) * v.1 j * v.1 j) : EV n)
      s :=
  hasDerivAt_vec fun i => lineM' W (G i) (hG i) r y.1 v.1 (v.2 i.succ) s

lemma F4_line (r s : ℝ) (y v : Est N (n + 1)) :
    F4 W lam G r (y + s • v) = coshFun lam (mvec W G r (y + s • v)) *
      Real.exp (-(lam ^ 2 / 2) * (y.2 0 + s * v.2 0)) := by
  simp [F4]

lemma F4_dir (hG : ∀ i j, ContDiff ℝ 2 (Function.uncurry (G i j))) (r : ℝ) (y v : Est N (n + 1)) :
    _root_.deriv (fun s : ℝ => F4 W lam G r (y + s • v)) 0 =
      Real.exp (-(lam ^ 2 / 2) * y.2 0) *
        (fderiv ℝ (coshFun lam) (mvec W G r y) (aV W G r y v) +
          coshFun lam (mvec W G r y) * (-(lam ^ 2 / 2) * v.2 0)) := by
  simp only [F4_line]
  have h1 := hasDerivAt_cosh_curve lam (hasDerivAt_mvec_line (W := W) hG r 0 y v)
  have h2 : HasDerivAt (fun s : ℝ => Real.exp (-(lam ^ 2 / 2) * (y.2 0 + s * v.2 0)))
      (Real.exp (-(lam ^ 2 / 2) * (y.2 0 + 0 * v.2 0)) * (-(lam ^ 2 / 2) * v.2 0)) 0 := by
    have : HasDerivAt (fun s : ℝ => y.2 0 + s * v.2 0) (v.2 0) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v.2 0)).const_add (y.2 0)
    exact (this.const_mul (-(lam ^ 2 / 2))).exp
  have := (h1.fun_mul h2).deriv
  rw [this]
  simp only [aV, zero_smul, add_zero, zero_mul]
  ring

lemma F4_dir2 (hG : ∀ i j, ContDiff ℝ 2 (Function.uncurry (G i j))) (r : ℝ) (y v : Est N (n + 1))
    (hv : v.2 = 0) :
    _root_.deriv (_root_.deriv (fun s : ℝ => F4 W lam G r (y + s • v))) 0 =
      Real.exp (-(lam ^ 2 / 2) * y.2 0) *
        (fderiv ℝ (fderiv ℝ (coshFun lam)) (mvec W G r y) (aV W G r y v) (aV W G r y v) +
          fderiv ℝ (coshFun lam) (mvec W G r y) (bV W G r y v)) := by
  have e : (fun s : ℝ => F4 W lam G r (y + s • v)) = fun s =>
      coshFun lam (mvec W G r (y + s • v)) * Real.exp (-(lam ^ 2 / 2) * y.2 0) := by
    funext s; rw [F4_line, hv]; simp
  rw [e]
  have h1 : ∀ s : ℝ, HasDerivAt (fun s => coshFun lam (mvec W G r (y + s • v)) *
      Real.exp (-(lam ^ 2 / 2) * y.2 0))
      (fderiv ℝ (coshFun lam) (mvec W G r (y + s • v))
        (WithLp.toLp 2 fun i => ∑ j, W j * (dθ (G i j) r (y.1 j + s * v.1 j) * v.1 j) - v.2 i.succ) *
        Real.exp (-(lam ^ 2 / 2) * y.2 0)) s := fun s =>
    (hasDerivAt_cosh_curve lam (hasDerivAt_mvec_line (W := W) hG r s y v)).mul_const _
  have e2 := funext fun s => (h1 s).deriv
  rw [e2]
  have h3 := (hasDerivAt_cosh_curve' lam (Φ := fun s => mvec W G r (y + s • v))
    (a := fun s : ℝ => (WithLp.toLp 2 fun i => ∑ j, W j * (dθ (G i j) r (y.1 j + s * v.1 j) *
      v.1 j) - v.2 i.succ : EV n)) (b := fun s : ℝ => (WithLp.toLp 2 fun i => ∑ j, W j *
      (dθθ (G i j) r (y.1 j + s * v.1 j) * v.1 j * v.1 j) : EV n)) (s := 0)
    (hasDerivAt_mvec_line (W := W) hG r 0 y v) (hasDerivAt_mvec_line' (W := W) hG r 0 y v)).mul_const
    (Real.exp (-(lam ^ 2 / 2) * y.2 0))
  rw [h3.deriv]
  simp only [aV, bV, zero_smul, add_zero, zero_mul]
  ring

lemma F4_t (hG : ∀ i j, ContDiff ℝ 2 (Function.uncurry (G i j))) (r : ℝ) (y : Est N (n + 1)) :
    _root_.deriv (fun s : ℝ => F4 W lam G s y) r =
      Real.exp (-(lam ^ 2 / 2) * y.2 0) * fderiv ℝ (coshFun lam) (mvec W G r y) (tV W G r y) := by
  have h0 : HasDerivAt (fun s => mvec W G s y) (tV W G r y) r := by
    refine hasDerivAt_vec fun i => ?_
    exact (HasDerivAt.fun_sum fun j _ =>
      (hasDerivAt_g_t (hG i j) r (y.1 j)).const_mul (W j)).sub_const (y.2 i.succ)
  have h1 := (hasDerivAt_cosh_curve lam h0).mul_const (Real.exp (-(lam ^ 2 / 2) * y.2 0))
  have e : (fun s : ℝ => F4 W lam G s y) = fun s =>
      coshFun lam (mvec W G s y) * Real.exp (-(lam ^ 2 / 2) * y.2 0) := rfl
  rw [e, h1.deriv]
  ring

end Lines


section Gen

variable {P : Params} {δ : ℝ} {w : ℕ → Idx P.d} {N n : ℕ} {W : Fin N → ℝ} {lam : ℝ}
  {G : Fin n → Fin N → ℝ → ℝ → ℝ}

/-- The integrands of the augmented components: `(V', Q')`. -/
def Hc (P : Params) (δ : ℝ) (w : ℕ → Idx P.d) (N : ℕ) (W : Fin N → ℝ)
    (G : Fin n → Fin N → ℝ → ℝ → ℝ) : ℝ → (Fin N → ℝ) → Fin (n + 1) → ℝ := fun r x =>
  Fin.cons (∑ i, ∑ j, W j ^ 2 * (dθ (G i j) r (x j)) ^ 2)
    (fun i => ∑ j, W j * gi P δ w N (G i j) j r x)

lemma aV_single (r : ℝ) (y : Est N (n + 1)) (l : Fin N) :
    aV W G r y ((Pi.single l (1 : ℝ) : Fin N → ℝ), (0 : Fin (n + 1) → ℝ)) =
      WithLp.toLp 2 fun i => W l * dθ (G i l) r (y.1 l) := by
  unfold aV
  congr 1
  funext i
  simp [Pi.single_apply]

lemma bV_single (r : ℝ) (y : Est N (n + 1)) (l : Fin N) :
    bV W G r y ((Pi.single l (1 : ℝ) : Fin N → ℝ), (0 : Fin (n + 1) → ℝ)) =
      WithLp.toLp 2 fun i => W l * dθθ (G i l) r (y.1 l) := by
  unfold bV
  congr 1
  funext i
  simp [Pi.single_apply]

lemma vec_identity (r : ℝ) (y : Est N (n + 1)) :
    tV W G r y + (1 / 2 : ℝ) • ∑ l : Fin N, bV W G r y
        ((Pi.single l (1 : ℝ) : Fin N → ℝ), (0 : Fin (n + 1) → ℝ)) +
      aV W G r y (drift P δ w N y.1, Hc P δ w N W G r y.1) = 0 := by
  ext i
  simp only [tV, aV, bV_single, PiLp.add_apply, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply,
    PiLp.zero_apply, smul_eq_mul, Hc, Fin.cons_succ, gi]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun j _ => by ring



lemma hL_cosh (hG : ∀ i j, IsTest (G i j)) (T : ℝ≥0) :
    ∀ r ∈ Icc (0 : ℝ) T, ∀ y, genF (F4 W lam G) (betaT P δ w N (Hc P δ w N W G) T)
      (ContinuousLinearMap.inl ℝ (Fin N → ℝ) (Fin (n + 1) → ℝ)) r y ≤ 0 := by
  intro r hr y
  have hG1 : ∀ i j, ContDiff ℝ 2 (Function.uncurry (G i j)) := fun i j => (hG i j).1
  have hF : Smooth2 (F4 W lam G) := Smooth2.of_contDiff (contDiff_F4 hG1)
  have hb : betaT P δ w N (Hc P δ w N W G) T r y =
      (drift P δ w N y.1, Hc P δ w N W G r y.1) := by
    unfold betaT; rw [clampT_of_mem hr]
  rw [genF_eq_lines hF, hb]
  set E := Real.exp (-(lam ^ 2 / 2) * y.2 0) with hE
  set q := mvec W G r y with hq
  set V : ℝ := ∑ i, ∑ j, W j ^ 2 * (dθ (G i j) r (y.1 j)) ^ 2 with hV
  have t1 := F4_t (W := W) (lam := lam) hG1 r y
  have t2 : ∑ l : Fin N, _root_.deriv (_root_.deriv (fun s : ℝ =>
      F4 W lam G r (y + s • ((Pi.single l (1 : ℝ) : Fin N → ℝ), (0 : Fin (n + 1) → ℝ))))) 0 =
        ∑ l : Fin N, E * (fderiv ℝ (fderiv ℝ (coshFun lam)) q
          (aV W G r y ((Pi.single l (1 : ℝ) : Fin N → ℝ), (0 : Fin (n + 1) → ℝ)))
          (aV W G r y ((Pi.single l (1 : ℝ) : Fin N → ℝ), (0 : Fin (n + 1) → ℝ))) +
          fderiv ℝ (coshFun lam) q
            (bV W G r y ((Pi.single l (1 : ℝ) : Fin N → ℝ), (0 : Fin (n + 1) → ℝ)))) :=
    Finset.sum_congr rfl fun l _ => F4_dir2 hG1 r y _ rfl
  have t3 := F4_dir (W := W) (lam := lam) hG1 r y (drift P δ w N y.1, Hc P δ w N W G r y.1)
  have hlin := congrArg (fderiv ℝ (coshFun lam) q) (vec_identity (P := P) (δ := δ) (w := w) (W := W) (G := G) r y)
  simp only [map_add, map_smul, map_sum, smul_eq_mul, map_zero] at hlin
  have hnorm : ∑ l : Fin N, ‖aV W G r y ((Pi.single l (1 : ℝ) : Fin N → ℝ),
      (0 : Fin (n + 1) → ℝ))‖ ^ 2 = V := by
    simp only [aV_single, norm_sq_eq_sum', hV]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hH := sum_hessian_coshFun_le (Finset.univ : Finset (Fin N)) (fun l => aV W G r y
    ((Pi.single l (1 : ℝ) : Fin N → ℝ), (0 : Fin (n + 1) → ℝ))) lam q
  rw [hnorm] at hH
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hH' := mul_le_mul_of_nonneg_left hH hE0
  have hβ2 : (drift P δ w N y.1, Hc P δ w N W G r y.1).2 0 = V := by
    simp [Hc, hV]
  rw [hβ2] at t3
  rw [t1, t2, t3]
  simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [← hE, ← hq]
  have hlinE := congrArg (fun z => E * z) hlin
  simp only [mul_zero] at hlinE
  nlinarith [hlinE, hH']



/-- The initial values `c(x) = (0, (Σ_j W_j g_{ij}(0, x_j))_i)`. -/
def Cc (W : Fin N → ℝ) (G : Fin n → Fin N → ℝ → ℝ → ℝ) : (Fin N → ℝ) → Fin (n + 1) → ℝ := fun x =>
  Fin.cons 0 (fun i => ∑ j, W j * G i j 0 (x j))

lemma Cc_cont (hG : ∀ i j, IsTest (G i j)) : Continuous (Cc W G) := by
  refine continuous_pi fun i => ?_
  refine Fin.cases ?_ (fun i => ?_) i
  · exact continuous_const
  · change Continuous fun a : Fin N → ℝ => ∑ j, W j * G i j 0 (a j)
    exact continuous_finsetSum _ fun j _ => continuous_const.mul
      ((hG i j).1.continuous.comp (continuous_const.prodMk (continuous_apply j)))

lemma Cc_per (hG : ∀ i j, IsTest (G i j)) : PerX (Cc W G) := by
  intro x cc
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · rfl
  · change ∑ j, W j * G i j 0 ((x + fun i => 2 * Real.pi * (cc i)) j) = ∑ j, W j * G i j 0 (x j)
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.add_apply]
    rw [per_int (test_per_g (hG i j) 0) (x j) (cc j)]

lemma Hc_cont (hG : ∀ i j, IsTest (G i j)) :
    Continuous fun p : ℝ × (Fin N → ℝ) => Hc P δ w N W G p.1 p.2 := by
  refine continuous_pi fun i => ?_
  refine Fin.cases ?_ (fun i => ?_) i
  · change Continuous fun p : ℝ × (Fin N → ℝ) => ∑ i, ∑ j, W j ^ 2 * (dθ (G i j) p.1 (p.2 j)) ^ 2
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      continuous_const.mul (((continuous_dθ (hG i j).1).comp (continuous_fst.prodMk
        ((continuous_apply j : Continuous fun a : Fin N → ℝ => a j).comp continuous_snd))).pow 2)
  · change Continuous fun p : ℝ × (Fin N → ℝ) => ∑ j, W j * gi P δ w N (G i j) j p.1 p.2
    exact continuous_finsetSum _ fun j _ => continuous_const.mul (test_continuous_gi (hG i j) j)

lemma Hc_per (hG : ∀ i j, IsTest (G i j)) (r : ℝ) : PerX (Hc P δ w N W G r) := by
  intro x cc
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · change ∑ i, ∑ j, W j ^ 2 * (dθ (G i j) r ((x + fun i => 2 * Real.pi * (cc i)) j)) ^ 2 =
      ∑ i, ∑ j, W j ^ 2 * (dθ (G i j) r (x j)) ^ 2
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.add_apply]
    rw [per_int (test_per_dθ (hG i j) r) (x j) (cc j)]
  · change ∑ j, W j * gi P δ w N (G i j) j r (x + fun i => 2 * Real.pi * (cc i)) =
      ∑ j, W j * gi P δ w N (G i j) j r x
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [test_per_gi (hG i j) j r x cc]

end Gen

end Kuramoto.T2
