module

public import KuramotoLean.FunEmbed
public import KuramotoLean.StationaryBranch

/-!
# Linking the abstract semigroups of `LinearInputs` to the concrete operator `Lop`

Luçon–Poquet, arXiv:1505.00497, §2.3 (`sec:lin stab`), Prop. `prop:SPDE_weak`, App. B.

`LinearInputs P δ` (in `LinearInputs.lean`) keeps the semigroups `T` (`= e^{tL_ψ}`) and `Tadj`
(`= e^{tL*_ψ}`) and the vectors `prof.dq` (`∂_θ q`), `prof.v0` (`v_0`) abstract. The structure
`LinearInputsFor P δ r hr` extends it by the missing links, using the embedding `funH` of smooth
periodic function vectors into `Hd P` (`FunEmbed.lean`):

* `V0Data` (T1): a kernel vector `raw` of `L*` (modulo constants) with `⟨raw, ∂_θ q⟩ ≠ 0`; the
  normalised `v0fun` and `V0Data.prof : ProfileData` (dq = `funH ∂_θ q`, v0 = `funH v0fun`, `pdq`
  proved) are constructed, so `dq_eq`, `v0_eq` are `rfl`;
* `generator`, `generator_adj`: `T` and `Tadj` have, on smooth mean-zero data, the generators
  `Lop` and `Ladj` around the rotated profile `q_ψ = R_ψ q`.

**Conventions.**
* `rotv ψ v k t = v k (t - ψ)` is read by `rotH ψ` (checked in `funH_rot`); the profile at phase
  `ψ` is `rotv ψ q`, and `∂_θ q_ψ = rotv ψ ∂_θ q`, matching `T_dq`/`rotH ψ (prof.dq s)`.
* `Ladj` of `Linear.lean` does not contain the constant `-∫ (∂_θ v^i ∑ λ^k J∗q^k) dθ` of
  [LP, (B.3)/`eq:L_delta_psi0_ast`], which makes `L*` map into mean-zero functions. Constants are
  invisible in `Hd P` (only the modes `m ≥ 1` are stored), so `generator_adj` is unaffected, but
  the kernel condition is `Ladj v0 = c` (a constant per class) instead of `Ladj v0 = 0`.
* `pdq` (in `ProfileData`) says `Re ⟨v_0, ∂_θ q⟩_{Hd} = 1` (`T`, `Tadj`, `p_ψ` are only
  `ℝ`-linear, so that `generator` is consistent with `Lop` not commuting with the Hilbert transform); by `funH_pairing` this is
  `∑ λ ∫ v_0 ∂_θ q dθ = 4π`, i.e. `v0fun` is the paper's `v_0` rescaled by `4π`.
* The levels: `generator` for every `s ≤ -1` (the paper uses `H^{-1}`, `H^{-2}`), `generator_adj`
  for every `s ≥ 1`.
-/

@[expose] public section

noncomputable section

open Real MeasureTheory intervalIntegral

namespace Kuramoto

variable {P : Params}

/-! ## Smoothness of the profile and of its rotations -/

lemma smoothPer_qvec (δ x : ℝ) : SmoothPer P (qvec P δ x) :=
  fun _ => ⟨fun n => q_contDiff _ _ _ n, q_periodic _ _ _⟩

lemma smoothPer_dqvec (δ x : ℝ) : SmoothPer P (fun k => _root_.deriv (qvec P δ x k)) :=
  fun k => (smoothPer_qvec δ x k).deriv

lemma SmoothPer.rot_vec {u : Idx P.d → ℝ → ℝ} (hu : SmoothPer P u) (ψ : ℝ) :
    SmoothPer P (rotv P ψ u) := fun k => (hu k).rot ψ

/-- The mean of a rotated derivative vanishes. -/
lemma integral_deriv_rot {f : ℝ → ℝ} (hf : SPer f) (ψ : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * π), _root_.deriv f (θ - ψ) = 0 := by
  have hd : Differentiable ℝ f := cd_diff (n := 0) (by simpa using hf.cd 1)
  rw [intervalIntegral.integral_comp_sub_right (fun t => _root_.deriv f t) ψ,
    intervalIntegral.integral_deriv_eq_sub (fun x _ => hd x)
      (hf.deriv.cont.intervalIntegrable _ _)]
  have := hf.per (0 - ψ)
  rw [show 0 - ψ + 2 * π = 2 * π - ψ by ring] at this
  rw [this, sub_self]

/-- A vector of constants has no nonzero Fourier mode: `funH` kills it. -/
lemma funH_const (c : Idx P.d → ℝ) (s : ℝ)
    (hc : SmoothPer P (fun k (_ : ℝ) => c k) := fun k => ⟨fun _ => contDiff_const, fun _ => rfl⟩) :
    funH P s (fun k _ => c k) hc = 0 := by
  ext k n
  rw [funH_apply hc]
  have hz : fc (fun _ => c k) ((n : ℤ) + 1) = 0 := by
    have h := fc_deriv (hc k) ((n : ℤ) + 1)
    have e : _root_.deriv (fun _ : ℝ => c k) = fun _ => 0 := funext fun x => deriv_const x (c k)
    rw [e, fc_zero] at h
    have hI : Complex.I * (((n : ℤ) + 1 : ℤ) : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (by
      rw [cast_idx_c]; exact_mod_cast (freq_pos n).ne')
    exact (mul_eq_zero.mp h.symm).resolve_left hI
  rw [hz]; simp

/-! ## Smoothness of `Lop`, `Ladj` (needed to apply `funH`) -/

lemma SPer.mul {f g : ℝ → ℝ} (hf : SPer f) (hg : SPer g) : SPer (fun x => f x * g x) :=
  ⟨fun n => (hf.cd n).mul (hg.cd n), fun x => by simp [hf.per x, hg.per x]⟩

lemma SPer.const (c : ℝ) : SPer (fun _ : ℝ => c) := ⟨fun _ => contDiff_const, fun _ => rfl⟩

lemma SPer.sum {ι : Type*} (t : Finset ι) {f : ι → ℝ → ℝ} (h : ∀ i ∈ t, SPer (f i)) :
    SPer (fun x => ∑ i ∈ t, f i x) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using SPer.zero
  | insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma SPer.jc (K : ℝ) {v : ℝ → ℝ} (hv : Continuous v) : SPer (Kuramoto.Jc K v) := by
  have : Kuramoto.Jc K v = fun θ => -K * (sin θ * (∫ t in (0 : ℝ)..(2 * π), cos t * v t)
      - cos θ * (∫ t in (0 : ℝ)..(2 * π), sin t * v t)) := funext (Jc_eq K hv)
  rw [this]
  refine ⟨fun n => by fun_prop, fun x => ?_⟩
  simp [sin_add_two_pi, cos_add_two_pi]

lemma SPer.jstar {v : Idx P.d → ℝ → ℝ} (hv : SmoothPer P v) : SPer (Kuramoto.Jstar P v) := by
  have : Kuramoto.Jstar P v = fun θ => ∑ j, P.lam j * Kuramoto.Jc P.K (v j) θ := rfl
  rw [this]
  exact SPer.sum _ fun j _ => (SPer.const _).mul (SPer.jc P.K (hv j).cont)

lemma SmoothPer.lop {qv u : Idx P.d → ℝ → ℝ} (hq : SmoothPer P qv) (hu : SmoothPer P u) (δ : ℝ) :
    SmoothPer P (Lop P δ qv u) := fun k => by
  have h1 : SPer (fun t => u k t * (δ * P.ω k + Jstar P qv t)) :=
    (hu k).mul ((SPer.const _).add (SPer.jstar hq))
  have h2 : SPer (fun t => qv k t * Jstar P u t) := (hq k).mul (SPer.jstar hu)
  exact (((hu k).deriv.deriv.const_mul (1 / 2 : ℝ)).sub h1.deriv).sub h2.deriv

lemma SmoothPer.ladj {qv v : Idx P.d → ℝ → ℝ} (hq : SmoothPer P qv) (hv : SmoothPer P v)
    (δ : ℝ) : SmoothPer P (Ladj P δ qv v) := fun k => by
  have h3 : SPer (fun t => ∑ i, P.lam i * (qv i t * _root_.deriv (v i) t)) :=
    SPer.sum _ fun i _ => (SPer.const _).mul ((hq i).mul (hv i).deriv)
  have h4 : SPer (Kuramoto.Jc P.K (fun t => ∑ i, P.lam i * (qv i t * _root_.deriv (v i) t))) :=
    SPer.jc P.K h3.cont
  exact (((hv k).deriv.deriv.const_mul (1 / 2 : ℝ)).add
    (((SPer.const _).add (SPer.jstar hq)).mul (hv k).deriv)).sub h4

/-! ## The stationary translation mode, from `Lop_deriv_q` -/

/-- `∂_θ q_ψ` is in the kernel of `L_ψ`, at the level of `Hd`: from `Lop_deriv_q` and rotation
covariance. -/
theorem funH_Lop_dq (δ r : ℝ) (hr : momC P (qvec P δ (2 * P.K * r)) = r) (s ψ : ℝ) :
    funH P s (Lop P δ (rotv P ψ (qvec P δ (2 * P.K * r)))
      (rotv P ψ (fun k => _root_.deriv (qvec P δ (2 * P.K * r) k))))
      (SmoothPer.lop ((smoothPer_qvec δ _).rot_vec ψ) ((smoothPer_dqvec δ _).rot_vec ψ) δ) = 0 := by
  have h : Lop P δ (rotv P ψ (qvec P δ (2 * P.K * r)))
      (rotv P ψ (fun k => _root_.deriv (qvec P δ (2 * P.K * r) k))) = fun _ _ => 0 := by
    funext k θ
    rw [Lop_rotate P δ ψ (qv := qvec P δ (2 * P.K * r))
      (u := fun k => _root_.deriv (qvec P δ (2 * P.K * r) k)) (fun _ => q_periodic _ _ _)
      (fun _ => (q_periodic _ _ _).deriv), Lop_deriv_q P δ r hr]
  have := funH_zero (P := P) s (fun _ => SPer.zero)
  simp only [h]
  exact this

/-! ## The refined structure -/

/-- `r` is a fixed point of `Ψ_δ(2K ·)`: the branch equation `r = Ψ_δ(2Kr)`. -/
def SelfCons (P : Params) (δ r : ℝ) : Prop := r = Ψδ P δ (2 * P.K * r)

/-- The self-consistency `∑ λ ∫ cos q = r` of the stationary profile (a theorem: it follows
from the branch equation `hr`). -/
theorem SelfCons.momC_qvec {P : Params} {δ r : ℝ} (hr : SelfCons P δ r) :
    momC P (qvec P δ (2 * P.K * r)) = r :=
  qProf_cos_selfconsistent P δ r hr

/-- `Ladj` is homogeneous in `v`. -/
lemma Ladj_smul (δ : ℝ) (qv v : Idx P.d → ℝ → ℝ) (a : ℝ) (k : Idx P.d) (θ : ℝ) :
    Ladj P δ qv (fun j t => a * v j t) k θ = a * Ladj P δ qv v k θ := by
  have e : ∀ j, _root_.deriv (fun t => a * v j t) = fun t => a * _root_.deriv (v j) t :=
    fun j => deriv_const_mul_field' a
  have e2 : ∀ j, _root_.deriv (fun t => a * _root_.deriv (v j) t) =
      fun t => a * _root_.deriv (_root_.deriv (v j)) t :=
    fun j => deriv_const_mul_field' a
  simp only [Ladj, e, e2]
  have h1 : (fun t => ∑ i, P.lam i * (qv i t * (a * _root_.deriv (v i) t))) =
      fun t => a * ∑ i, P.lam i * (qv i t * _root_.deriv (v i) t) := by
    funext t; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [h1]
  have hJ : ∀ (F : ℝ → ℝ), Kuramoto.Jc P.K (fun t => a * F t) θ = a * Kuramoto.Jc P.K F θ := by
    intro F; unfold Kuramoto.Jc
    rw [← intervalIntegral.integral_const_mul]; congr 1; funext t; ring
  rw [hJ]; ring

/-- `Re ⟨a, b⟩` in `Hd` is the real inner product. -/
lemma re_inner_Hd (a b : Hd P) : (inner ℂ a b).re = inner ℝ a b := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum, Complex.re_tsum (lp.summable_inner _ _)]
  refine tsum_congr fun n => ?_
  simp [Complex.inner]

/-- `∂_θ q` for the stationary profile `q = qvec P δ (2Kr)`, as a function vector. -/
def dqfun (P : Params) (δ r : ℝ) : Idx P.d → ℝ → ℝ :=
  fun k => _root_.deriv (qvec P δ (2 * P.K * r) k)

/-- **Trust boundary T1: the kernel vector of `L*_δ`** [LP, App. B, p. 1768] (no closed formula
for `δ ≠ 0`): a smooth periodic `raw` with `L* raw = const` (the paper's `L*` differs from `Ladj`
by a constant, [LP, (B.3)]) and non-degenerate pairing `∑ λ ∫ raw ∂_θ q ≠ 0` (this is the
non-degeneracy of the simple eigenvalue `0`; the paper normalises it to `1`). The normalised
`v_0` is then *constructed* (`V0Data.v0fun`) and the profile data `V0Data.prof` built from it. -/
structure V0Data (P : Params) (δ r : ℝ) where
  /-- The unnormalised kernel vector. -/
  raw : Idx P.d → ℝ → ℝ
  smooth : SmoothPer P raw
  ker : ∃ c : Idx P.d → ℝ, ∀ k θ, Ladj P δ (qvec P δ (2 * P.K * r)) raw k θ = c k
  pair_ne : ∑ k, P.lam k * ∫ θ in (0 : ℝ)..(2 * π), raw k θ * dqfun P δ r k θ ≠ 0

namespace V0Data

variable {δ r : ℝ} (V : V0Data P δ r)

/-- The pairing `∑ λ ∫ raw ∂_θ q`. -/
def pairing : ℝ := ∑ k, P.lam k * ∫ θ in (0 : ℝ)..(2 * π), V.raw k θ * dqfun P δ r k θ

/-- The normalised `v_0`: `raw` rescaled so that `∑ λ ∫ v_0 ∂_θ q = 4π`. -/
def v0fun : Idx P.d → ℝ → ℝ := fun k θ => (4 * π / V.pairing) * V.raw k θ

lemma v0fun_smooth : SmoothPer P V.v0fun := fun k => (V.smooth k).const_mul _

lemma v0fun_ker : ∃ c : Idx P.d → ℝ, ∀ k θ,
    Ladj P δ (qvec P δ (2 * P.K * r)) V.v0fun k θ = c k := by
  obtain ⟨c, hc⟩ := V.ker
  exact ⟨fun k => (4 * π / V.pairing) * c k, fun k θ => by
    unfold v0fun; rw [Ladj_smul, hc]⟩

lemma pairing_v0fun :
    ∑ k, P.lam k * ∫ θ in (0 : ℝ)..(2 * π), V.v0fun k θ * dqfun P δ r k θ = 4 * π := by
  have h : ∀ k, ∫ θ in (0 : ℝ)..(2 * π), V.v0fun k θ * dqfun P δ r k θ =
      (4 * π / V.pairing) * ∫ θ in (0 : ℝ)..(2 * π), V.raw k θ * dqfun P δ r k θ := fun k => by
    rw [← intervalIntegral.integral_const_mul]; congr 1; funext θ; unfold v0fun; ring
  simp_rw [h]
  have : ∑ k, P.lam k * ((4 * π / V.pairing) * ∫ θ in (0 : ℝ)..(2 * π),
      V.raw k θ * dqfun P δ r k θ) = (4 * π / V.pairing) * V.pairing := by
    unfold pairing; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hp : V.pairing ≠ 0 := V.pair_ne
  rw [this]; exact div_mul_cancel₀ _ hp

lemma smooth_dqfun : SmoothPer P (dqfun P δ r) := smoothPer_dqvec δ _

/-- **The profile data, constructed** from the concrete `∂_θ q` and the normalised `v_0`;
the normalisation `pdq` is proved from `pairing_v0fun`. -/
def prof : ProfileData P where
  dq s := funH P s (dqfun P δ r) (smoothPer_dqvec δ _)
  dq_incl s t h := funH_incl _ s t h
  v0 s := funH P s V.v0fun V.v0fun_smooth
  v0_incl s t h := funH_incl _ s t h
  pdq s hs := by
    have hm : ∀ k, ∫ θ in (0 : ℝ)..(2 * π), dqfun P δ r k θ = 0 := fun k =>
      (smoothPer_qvec (P := P) δ _ k).integral_deriv
    have h := inner_funH_funH_lvl (P := P) (σ := s) V.v0fun_smooth (smoothPer_dqvec δ _) hm
    rw [re_inner_Hd]
    have h3 : 4 * π * inner ℝ (funH P (-s) V.v0fun V.v0fun_smooth)
        (funH P s (dqfun P δ r) (smoothPer_dqvec δ _)) = 4 * π * 1 := by
      exact (h.trans V.pairing_v0fun).trans (mul_one _).symm
    exact mul_left_cancel₀ (by positivity) h3

end V0Data

/-- **`LinearInputs` linked to the concrete operator.** Extends `LinearInputs P δ V.prof` (the
profile data built from the concrete `∂_θ q` and `V.v0fun`) by:
the stationary profile is `q = qvec P δ (2Kr)` with the self-consistency `∑ λ ∫ cos q = r`;
and `T`, `Tadj` have the generators `Lop`, `Ladj` around the rotated profile `rotv ψ q`. -/
structure LinearInputsFor (P : Params) (δ r : ℝ) (hr : SelfCons P δ r) (V : V0Data P δ r)
    extends LinearInputs P δ V.prof where
  /-- **`T` is generated by `L_ψ`**: for smooth mean-zero `u` and `s ≤ -1`,
  `d/dt|_{t=0⁺} e^{tL_ψ} u = L_ψ u`, where `L_ψ = Lop` around `rotv ψ q`. -/
  generator : ∀ s, s ≤ -1 → ∀ (ψ : ℝ) (u : Idx P.d → ℝ → ℝ) (hu : SmoothPer P u),
    (∀ k, ∫ θ in (0 : ℝ)..(2 * π), u k θ = 0) →
    HasDerivWithinAt (fun t => T s ψ t (funH P s u hu))
      (funH P s (Lop P δ (rotv P ψ (qvec P δ (2 * P.K * r))) u)
        (SmoothPer.lop ((smoothPer_qvec δ _).rot_vec ψ) hu δ)) (Set.Ici 0) 0
  /-- **`Tadj` is generated by `L*_ψ`**: same for `Ladj` and levels `s ≥ 1`. -/
  generator_adj : ∀ s, 1 ≤ s → ∀ (ψ : ℝ) (u : Idx P.d → ℝ → ℝ) (hu : SmoothPer P u),
    (∀ k, ∫ θ in (0 : ℝ)..(2 * π), u k θ = 0) →
    HasDerivWithinAt (fun t => Tadj s ψ t (funH P s u hu))
      (funH P s (Ladj P δ (rotv P ψ (qvec P δ (2 * P.K * r))) u)
        (SmoothPer.ladj ((smoothPer_qvec δ _).rot_vec ψ) hu δ)) (Set.Ici 0) 0

namespace LinearInputsFor

variable {δ r : ℝ} {hr : SelfCons P δ r} {V : V0Data P δ r} (I : LinearInputsFor P δ r hr V)

/-- The normalised `v_0` (constructed). -/
abbrev v0fun (_ : LinearInputsFor P δ r hr V) : Idx P.d → ℝ → ℝ := V.v0fun
abbrev v0fun_smooth (_ : LinearInputsFor P δ r hr V) : SmoothPer P V.v0fun := V.v0fun_smooth
lemma v0fun_ker (_ : LinearInputsFor P δ r hr V) : ∃ c : Idx P.d → ℝ, ∀ k θ, Ladj P δ (qvec P δ (2 * P.K * r)) V.v0fun k θ = c k :=
  V.v0fun_ker

/-- `prof.dq` is `∂_θ q` (by construction). -/
lemma dq_eq (s : ℝ) : I.prof.dq s =
    funH P s (fun k => _root_.deriv (qvec P δ (2 * P.K * r) k)) (smoothPer_dqvec δ _) := rfl

/-- `prof.v0` is `v0fun` (by construction). -/
lemma v0_eq (s : ℝ) : I.prof.v0 s = funH P s V.v0fun V.v0fun_smooth := rfl

/-- `∂_θ q_ψ = R_ψ ∂_θ q` as an element of `Hd`: `rotH ψ (prof.dq s) = funH (rotv ψ ∂q)`. -/
lemma rotH_dq (s ψ : ℝ) :
    rotH P ψ (I.prof.dq s) =
      funH P s (rotv P ψ (fun k => _root_.deriv (qvec P δ (2 * P.K * r) k)))
        ((smoothPer_dqvec δ _).rot_vec ψ) := by
  rw [I.dq_eq, funH_rot (smoothPer_dqvec δ _)]

/-- `T_dq` (`S(t) ∂_θ q_ψ = ∂_θ q_ψ`) gives a vanishing derivative at `0` on the orbit of
`∂_θ q_ψ`. -/
theorem hasDeriv_dq (s ψ : ℝ) :
    HasDerivWithinAt (fun t => I.T s ψ t (rotH P ψ (I.prof.dq s))) (0 : Hd P) (Set.Ici 0) 0 :=
  (hasDerivWithinAt_const (0 : ℝ) (Set.Ici 0) (rotH P ψ (I.prof.dq s))).congr
    (fun t ht => I.T_dq s ψ t ht) (I.T_dq s ψ 0 le_rfl)

include I in
/-- **Consistency of `generator`, `T_dq` and `dq_eq`**: they force `funH (L_ψ ∂_θ q_ψ) = 0`,
which is exactly what `Lop_deriv_q` gives (`funH_Lop_dq`). -/
theorem funH_Lop_dq_of_fields {s : ℝ} (hs : s ≤ -1) (ψ : ℝ) :
    funH P s (Lop P δ (rotv P ψ (qvec P δ (2 * P.K * r)))
      (rotv P ψ (fun k => _root_.deriv (qvec P δ (2 * P.K * r) k))))
      (SmoothPer.lop ((smoothPer_qvec δ _).rot_vec ψ) ((smoothPer_dqvec δ _).rot_vec ψ) δ) = 0 := by
  have hu := (smoothPer_dqvec (P := P) δ (2 * P.K * r)).rot_vec ψ
  have hmean : ∀ k, ∫ θ in (0 : ℝ)..(2 * π),
      rotv P ψ (fun k => _root_.deriv (qvec P δ (2 * P.K * r) k)) k θ = 0 := fun k =>
    integral_deriv_rot (smoothPer_qvec δ _ k) ψ
  have h1 := I.generator s hs ψ _ hu hmean
  rw [← I.rotH_dq] at h1
  exact (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ h1 (I.hasDeriv_dq s ψ)

/-- Both routes agree: the fields do not contradict `Lop_deriv_q`. -/
theorem generator_dq {s : ℝ} (hs : s ≤ -1) (ψ : ℝ) :
    HasDerivWithinAt (fun t => I.T s ψ t (funH P s
      (rotv P ψ (fun k => _root_.deriv (qvec P δ (2 * P.K * r) k)))
      ((smoothPer_dqvec δ _).rot_vec ψ)))
      (funH P s (Lop P δ (rotv P ψ (qvec P δ (2 * P.K * r)))
        (rotv P ψ (fun k => _root_.deriv (qvec P δ (2 * P.K * r) k))))
        (SmoothPer.lop ((smoothPer_qvec δ _).rot_vec ψ) ((smoothPer_dqvec δ _).rot_vec ψ) δ))
      (Set.Ici 0) 0 :=
  I.generator s hs ψ _ ((smoothPer_dqvec (P := P) δ (2 * P.K * r)).rot_vec ψ) fun k =>
    integral_deriv_rot (smoothPer_qvec δ _ k) ψ

/-- The same, with the value computed from `Lop_deriv_q`: `d/dt e^{tL_ψ} ∂_θ q_ψ = 0`. -/
theorem generator_dq_zero {s : ℝ} (hs : s ≤ -1) (ψ : ℝ) :
    HasDerivWithinAt (fun t => I.T s ψ t (funH P s
      (rotv P ψ (fun k => _root_.deriv (qvec P δ (2 * P.K * r) k)))
      ((smoothPer_dqvec δ _).rot_vec ψ))) (0 : Hd P)
      (Set.Ici 0) 0 := by
  have := I.generator_dq hs ψ
  rwa [funH_Lop_dq δ r hr.momC_qvec s ψ] at this

/-- The mean of `v0fun` in class `k`, divided by `2π`. -/
def v0mean (k : Idx P.d) : ℝ := (1 / (2 * π)) * ∫ θ in (0 : ℝ)..(2 * π), I.v0fun k θ

/-- `v0fun` with its class means removed (constants are invisible in `Hd` and in `Ladj`). -/
def v0c : Idx P.d → ℝ → ℝ := fun k θ => I.v0fun k θ - I.v0mean k

lemma v0c_smooth : SmoothPer P I.v0c := fun k => ((I.v0fun_smooth k).sub
  ⟨fun _ => contDiff_const, fun _ => rfl⟩)

lemma v0c_mean (k : Idx P.d) : ∫ θ in (0 : ℝ)..(2 * π), I.v0c k θ = 0 := by
  have hi : IntervalIntegrable (I.v0fun k) MeasureTheory.volume 0 (2 * π) :=
    (I.v0fun_smooth k).cont.intervalIntegrable _ _
  simp only [v0c, v0mean]
  rw [intervalIntegral.integral_sub hi (by simp), intervalIntegral.integral_const]
  have : (2 * π) ≠ 0 := by positivity
  simp only [sub_zero, smul_eq_mul]
  field_simp
  ring

lemma funH_v0c (s : ℝ) : funH P s I.v0c I.v0c_smooth = funH P s I.v0fun I.v0fun_smooth := by
  have hc : SmoothPer P (fun k (_ : ℝ) => I.v0mean k) := fun k =>
    ⟨fun _ => contDiff_const, fun _ => rfl⟩
  have := funH_sub (I.v0fun_smooth) hc s
  rw [funH_const] at this
  rw [sub_zero] at this; exact this

lemma Ladj_v0c : ∃ c : Idx P.d → ℝ, ∀ k θ,
    Ladj P δ (qvec P δ (2 * P.K * r)) I.v0c k θ = c k := by
  obtain ⟨c, hc⟩ := I.v0fun_ker
  refine ⟨c, fun k θ => ?_⟩
  rw [← hc k θ]
  show Ladj P δ (qvec P δ (2 * P.K * r)) (fun k θ => I.v0fun k θ - I.v0mean k) k θ = _
  simp only [Ladj]
  have e : ∀ j, _root_.deriv (fun t => I.v0fun j t - I.v0mean j) = _root_.deriv (I.v0fun j) :=
    fun j => by funext t; simp
  simp only [e, deriv_sub_const]

/-- `v_0` is stationary for `S*` at phase `0`: `d/dt e^{tL*} v_0 = 0` at `t = 0⁺` (from
`generator_adj` and `v0fun_ker`; constants are invisible in `Hd`). -/
theorem generator_adj_v0 {s : ℝ} (hs : 1 ≤ s) :
    HasDerivWithinAt (fun t => I.Tadj s 0 t (funH P s I.v0fun I.v0fun_smooth)) (0 : Hd P)
      (Set.Ici 0) 0 := by
  have h := I.generator_adj s hs 0 I.v0c I.v0c_smooth I.v0c_mean
  obtain ⟨c, hc⟩ := I.Ladj_v0c
  have e : Ladj P δ (rotv P 0 (qvec P δ (2 * P.K * r))) I.v0c = fun k _ => c k := by
    funext k θ
    have : rotv P 0 (qvec P δ (2 * P.K * r)) = qvec P δ (2 * P.K * r) := by
      funext k t; simp [rotv]
    rw [this, hc]
  rw [I.funH_v0c] at h
  have h2 := funH_const (P := P) c s
  simp only [e] at h
  rwa [h2] at h

end LinearInputsFor

end Kuramoto
