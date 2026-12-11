module

public import KuramotoLean.T1.SemigroupVolterra
public import KuramotoLean.T1.Heat
public import KuramotoLean.T1.Operators
public import KuramotoLean.T1.Consistency

/-!
# The Dyson-Duhamel semigroup on `Hd P` (T1-3)

On level `s` the operator `L = -½N² + N B` (`N` = multiplication by `freq`, `B = Bop s`/`Badj s`)
is the perturbation of the heat semigroup by the first-order term; the kernel
`K(t) = N e^{tΔ/2}` satisfies `‖K(t)‖ ≤ t^{-1/2}`. `semi B` is the abstract `Volt.Data`.
-/

@[expose] public section

noncomputable section

namespace Kuramoto
namespace T1

open Real Set Filter Topology

variable {P : Params}

/-- The multiplier `freq n * e^{-freq² t / 2}` of `K(t) = N e^{tΔ/2}`. -/
def kMult (t : ℝ) (n : ℕ) : ℂ := (freq n : ℂ) * Heat.heatMult t n

lemma norm_kMult_le {t : ℝ} (ht : 0 < t) (n : ℕ) : ‖kMult t n‖ ≤ t ^ (-(1 / 2 : ℝ)) := by
  have hx := freq_pos n
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have e1 : ‖kMult t n‖ = freq n * Real.exp (-(freq n ^ 2) * t / 2) := by
    rw [kMult, norm_mul, Heat.heatMult, max_eq_left ht.le]
    simp only [Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_pos hx, abs_of_pos (Real.exp_pos _)]
  have e2 : t ^ (-(1 / 2 : ℝ)) = (Real.sqrt t)⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg ht.le]
  rw [e1, e2, ← one_div, le_div_iff₀ hs]
  set y := freq n * Real.sqrt t with hy
  have hy2 : y ^ 2 = freq n ^ 2 * t := by
    rw [hy, mul_pow, Real.sq_sqrt ht.le]
  have h1 : y ≤ Real.exp (y ^ 2 / 2) := by
    have := Real.add_one_le_exp (y ^ 2 / 2)
    nlinarith [sq_nonneg (y - 1)]
  have h2 : Real.exp (-(freq n ^ 2) * t / 2) * Real.exp (y ^ 2 / 2) = 1 := by
    rw [← Real.exp_add]
    have : -(freq n ^ 2) * t / 2 + y ^ 2 / 2 = 0 := by rw [hy2]; ring
    rw [this, Real.exp_zero]
  calc freq n * Real.exp (-(freq n ^ 2) * t / 2) * Real.sqrt t
      = Real.exp (-(freq n ^ 2) * t / 2) * y := by rw [hy]; ring
    _ ≤ Real.exp (-(freq n ^ 2) * t / 2) * Real.exp (y ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    _ = 1 := h2

/-- `K(t)` on `L2` (`0` for `t ≤ 0`). -/
def kL2 (t : ℝ) : L2 →L[ℂ] L2 :=
  if h : 0 < t then mult (kMult t) (t ^ (-(1 / 2 : ℝ))) (fun n => norm_kMult_le h n) else 0

lemma kL2_apply {t : ℝ} (ht : 0 < t) (a : L2) (n : ℕ) : kL2 t a n = kMult t n * a n := by
  simp [kL2, ht]

lemma norm_kL2_le {t : ℝ} (ht : 0 < t) : ‖kL2 t‖ ≤ t ^ (-(1 / 2 : ℝ)) := by
  have hc : 0 ≤ t ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg ht.le _
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun a => ?_
  simp only [kL2, ht, dif_pos]
  exact norm_mult_le (kMult t) _ (fun n => norm_kMult_le ht n) a

variable (P) in
/-- `K(t)` on `Hd P`, as a real-linear operator. -/
def kop (t : ℝ) : Hd P →L[ℝ] Hd P := (mapH P (kL2 t)).restrictScalars ℝ

lemma kop_apply {t : ℝ} (ht : 0 < t) (u : Hd P) (k : Idx P.d) (n : ℕ) :
    WithLp.ofLp (kop P t u) k n = kMult t n * WithLp.ofLp u k n := by
  show kL2 t (WithLp.ofLp u k) n = _
  exact kL2_apply ht _ n

lemma norm_kop_le {t : ℝ} (ht : 0 < t) : ‖kop P t‖ ≤ t ^ (-(1 / 2 : ℝ)) := by
  unfold kop
  rw [ContinuousLinearMap.norm_restrictScalars]
  exact (Heat.norm_mapH_le P _).trans (norm_kL2_le ht)

variable (P) in
/-- The heat semigroup as real-linear operators. -/
def sop (t : ℝ) : Hd P →L[ℝ] Hd P := (Heat.heat P t).restrictScalars ℝ

variable (P) in
/-- **The Volterra data** of the heat semigroup perturbed by the bounded operator `B`. -/
def semi (B : Hd P →L[ℝ] Hd P) : Volt.Data (Hd P) where
  S := sop P
  K := kop P
  B := B
  c := 1
  c_nonneg := zero_le_one
  S_zero := by
    ext u : 1
    simp [sop, Heat.heat_zero]
  S_add := fun t s ht hs => by
    ext u : 1
    simp [sop, Heat.heat_add P ht hs]
  S_norm := fun t _ => by
    unfold sop
    rw [ContinuousLinearMap.norm_restrictScalars]
    exact Heat.norm_heat_le P t
  S_cont := fun x => (Heat.continuousOn_heat P x)
  K_norm := fun t ht => by simpa using norm_kop_le (P := P) ht
  K_S := fun t s ht hs => by
    ext u k n
    have h1 : 0 < t + s := by linarith
    simp only [ContinuousLinearMap.comp_apply]
    rw [kop_apply h1]
    show _ = WithLp.ofLp (Heat.heat P s (kop P t u)) k n
    rw [Heat.heat_apply, kop_apply ht, kMult, kMult, Heat.heatMult_add ht.le hs]
    ring


/-! ### Commutation of multipliers -/

lemma sop_apply (t : ℝ) (u : Hd P) (k : Idx P.d) (n : ℕ) :
    WithLp.ofLp (sop P t u) k n = Heat.heatMult t n * WithLp.ofLp u k n :=
  Heat.heat_apply P t u k n

lemma inclH_apply {s t : ℝ} (h : t ≤ s) (u : Hd P) (k : Idx P.d) (n : ℕ) :
    WithLp.ofLp (inclH P s t h u) k n = ((freq n ^ (t - s) : ℝ) : ℂ) * WithLp.ofLp u k n := by
  simp [inclH, mapH_apply, incl, mult_apply]

lemma rotH_apply' (ψ : ℝ) (u : Hd P) (k : Idx P.d) (n : ℕ) :
    WithLp.ofLp (rotH P ψ u) k n =
      Complex.exp (((-(freq n * ψ) : ℝ) : ℂ) * Complex.I) * WithLp.ofLp u k n := by
  simp [rotH, mapH_apply, rot_apply]

/-- The two inclusions `s → t` and `s - 1 → t - 1` are the same multiplier. -/
lemma inclH_shift {s t : ℝ} (h : t ≤ s) (h' : t - 1 ≤ s - 1) :
    inclH P (s - 1) (t - 1) h' = inclH P s t h := by
  ext u k n
  rw [inclH_apply, inclH_apply]
  congr 3; ring

/-- A multiplier `m` (given by coefficients) commutes with `sop` and `kop`. -/
lemma comm_sop_kop (J : Hd P →L[ℝ] Hd P) (m : ℕ → ℂ)
    (hJ : ∀ u k n, WithLp.ofLp (J u) k n = m n * WithLp.ofLp u k n) :
    (∀ t, J.comp (sop P t) = (sop P t).comp J) ∧
    (∀ t, 0 < t → J.comp (kop P t) = (kop P t).comp J) := by
  refine ⟨fun t => ?_, fun t ht => ?_⟩
  · ext u k n
    simp only [ContinuousLinearMap.comp_apply]
    rw [hJ, sop_apply, sop_apply, hJ]
    ring
  · ext u k n
    simp only [ContinuousLinearMap.comp_apply]
    rw [hJ, kop_apply ht, kop_apply ht, hJ]
    ring

/-- Intertwining of the semigroup with a multiplier `J` which intertwines `B` and `B'`. -/
theorem semi_intertwine (B B' J : Hd P →L[ℝ] Hd P) (m : ℕ → ℂ)
    (hJ : ∀ u k n, WithLp.ofLp (J u) k n = m n * WithLp.ofLp u k n)
    (hB : J.comp B = B'.comp J) {t : ℝ} (ht : 0 ≤ t) (x : Hd P) :
    J ((semi P B).Tmap t x) = (semi P B').Tmap t (J x) := by
  obtain ⟨h1, h2⟩ := comm_sop_kop J m hJ
  exact (semi P B).intertwine B' J (fun t _ => h1 t) (fun t ht => h2 t ht) hB ht x


/-! ### Level covariance of `B` and `B*` -/

lemma Mfun_inclH {s t : ℝ} (h : t ≤ s) (u : Hd P) : Mfun t (inclH P s t h u) = Mfun s u := by
  unfold Mfun
  simp only [coeff_inclH]

namespace Prof

variable (Q : Prof P) (δ : ℝ)

/-- **Level covariance of `B`**: `B_t (incl u) = incl (B_s u)` (the same multiplier `freq^{t-s}`). -/
theorem Bop_incl {s t : ℝ} (h : t ≤ s) (u : Hd P) :
    Q.Bop δ t (inclH P s t h u) = inclH P s t h (Q.Bop δ s u) := by
  have h' : t - 1 ≤ s - 1 := by linarith
  refine Hd_ext_coeff (τ := t - 1) fun k n => ?_
  have e : inclH P s t h (Q.Bop δ s u) = inclH P (s - 1) (t - 1) h' (Q.Bop δ s u) := by
    rw [inclH_shift h h']
  rw [e, coeff_inclH, coeff_Bop, coeff_Bop, Mfun_inclH h]
  simp only [coeff_inclH]

lemma inclH_Yc {s t : ℝ} (h : t ≤ s) : inclH P (-t) (-s) (by linarith) (Q.Yc t) = Q.Yc s := by
  ext k n
  rw [inclH_apply, Yc_apply, Yc_apply]
  have hf := freq_pos n
  have e : freq n ^ (-s - -t) * freq n ^ (1 - t) = freq n ^ (1 - s) := by
    rw [← Real.rpow_add hf]; congr 1; ring
  have e' : ((freq n ^ (-s - -t) : ℝ) : ℂ) * ((freq n ^ (1 - t) : ℝ) : ℂ) = ((freq n ^ (1 - s) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, e]
  linear_combination
    ((Real.sqrt (P.lam k) : ℝ) : ℂ) * (-Complex.I / 2) *
      (Q.qc k ((n : ℤ) + 1 + -1) + Q.qc k ((n : ℤ) + 1 + 1)) * e'

lemma inclH_Ys {s t : ℝ} (h : t ≤ s) : inclH P (-t) (-s) (by linarith) (Q.Ys t) = Q.Ys s := by
  ext k n
  rw [inclH_apply, Ys_apply, Ys_apply]
  have hf := freq_pos n
  have e : freq n ^ (-s - -t) * freq n ^ (1 - t) = freq n ^ (1 - s) := by
    rw [← Real.rpow_add hf]; congr 1; ring
  have e' : ((freq n ^ (-s - -t) : ℝ) : ℂ) * ((freq n ^ (1 - t) : ℝ) : ℂ) = ((freq n ^ (1 - s) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, e]
  linear_combination
    ((-(Real.sqrt (P.lam k)) / 2 : ℝ) : ℂ) *
      (Q.qc k ((n : ℤ) + 1 + -1) - Q.qc k ((n : ℤ) + 1 + 1)) * e'

lemma inner_Yc_inclH {s t : ℝ} (h : t ≤ s) (v : Hd P) :
    inner ℝ (Q.Yc t) (inclH P s t h v) = inner ℝ (Q.Yc s) v := by
  have h2 : -s ≤ -t := by linarith
  rw [← re_inner_Hd, ← re_inner_Hd, ← ProfileData.inner_inclH_swap s t h h2, inclH_Yc Q h]

lemma inner_Ys_inclH {s t : ℝ} (h : t ≤ s) (v : Hd P) :
    inner ℝ (Q.Ys t) (inclH P s t h v) = inner ℝ (Q.Ys s) v := by
  have h2 : -s ≤ -t := by linarith
  rw [← re_inner_Hd, ← re_inner_Hd, ← ProfileData.inner_inclH_swap s t h h2, inclH_Ys Q h]

theorem Badj_incl {s t : ℝ} (h : t ≤ s) (u : Hd P) :
    Q.Badj δ t (inclH P s t h u) = inclH P s t h (Q.Badj δ s u) := by
  have h' : t - 1 ≤ s - 1 := by linarith
  refine Hd_ext_coeff (τ := t - 1) fun k n => ?_
  have e : inclH P s t h (Q.Badj δ s u) = inclH P (s - 1) (t - 1) h' (Q.Badj δ s u) := by
    rw [inclH_shift h h']
  rw [e, coeff_inclH, coeff_Badj, coeff_Badj, inner_Yc_inclH Q h, inner_Ys_inclH Q h]
  simp only [coeff_inclH]

end Prof

end T1
end Kuramoto
