module

public import KuramotoLean.Scheme
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# The scheme phases without a continuity hypothesis, and their measurability

`Scheme` carries a continuous path. For measurability of the phases `ψ_n` in `ω` one needs a
definition that makes sense for every `ω`. `RawScheme` is `Scheme` without `μ_cont`, with the exit
event of a block written through rational times (`BadQ`), which agrees with the real-time one when the
path is continuous (`Scheme.psi_toRaw`). Its phases are `ℱ_{T_i}`-measurable (`measurable_psi`).
-/

@[expose] public section

noncomputable section

namespace Kuramoto

open Set MeasureTheory

/-- `Scheme` without continuity of the path. -/
structure RawScheme (E : Type*) [NormedAddCommGroup E] extends ProjData E where
  t0 : ℝ
  T : ℝ
  nf : ℕ
  a0 : ℝ
  μ : ℝ → E

namespace RawScheme

variable {E : Type*} [NormedAddCommGroup E] (R : RawScheme E)

lemma ext' {R R' : RawScheme E} (h1 : R.toProjData = R'.toProjData) (h2 : R.t0 = R'.t0)
    (h3 : R.T = R'.T) (h4 : R.nf = R'.nf) (h5 : R.a0 = R'.a0) (h6 : R.μ = R'.μ) : R = R' := by
  cases R; cases R'
  simp only [RawScheme.mk.injEq]
  exact ⟨h1, h2, h3, h4, h5, h6⟩

def Tn (n : ℕ) : ℝ := R.t0 + n * R.T

def gam (n : ℕ) : ℝ :=
  Nat.rec (R.proj R.a0 (R.μ (R.Tn 0))) (fun m g => R.proj g (R.μ (R.Tn (m + 1)))) n

def dev (n : ℕ) (t : ℝ) : ℝ := ‖R.μ (R.Tn (n - 1) + t) - R.q (R.gam (n - 1))‖

/-- "The path leaves the tube during block `n`", through rational times: the supremum of the
deviation over the rationals of `[0,T]` is `≥ σ`. -/
def BadQ (n : ℕ) : Prop :=
  ∀ k : ℕ, ∃ r : ℚ, 0 ≤ (r : ℝ) ∧ (r : ℝ) ≤ R.T ∧ R.σ - 1 / ((k : ℝ) + 1) < R.dev n r

def BlockBad (n : ℕ) : Prop := 1 ≤ n ∧ n ≤ R.nf ∧ R.BadQ n

open Classical in
def nτ : ℕ := if h : ∃ n, R.BlockBad n then Nat.find h else R.nf + 1

def psi (n : ℕ) : ℝ := R.gam (min (n + 1) R.nτ - 1)

lemma nτ_spec (h : ∃ n, R.BlockBad n) : R.BlockBad R.nτ ∧ ∀ n < R.nτ, ¬ R.BlockBad n := by
  classical
  have e : R.nτ = Nat.find h := by unfold nτ; rw [dif_pos h]
  rw [e]
  exact ⟨Nat.find_spec h, fun n hn => Nat.find_min h hn⟩

lemma nτ_noStop (h : ¬ ∃ n, R.BlockBad n) : R.nτ = R.nf + 1 := by
  unfold nτ; rw [dif_neg h]

lemma nτ_le_iff (m : ℕ) :
    R.nτ ≤ m ↔ (∃ n ≤ m, R.BlockBad n) ∨ (R.nf + 1 ≤ m ∧ ∀ n, ¬ R.BlockBad n) := by
  by_cases h : ∃ n, R.BlockBad n
  · obtain ⟨hs, hmin⟩ := R.nτ_spec h
    constructor
    · intro hm; exact Or.inl ⟨R.nτ, hm, hs⟩
    · rintro (⟨n, hn, hb⟩ | ⟨-, hno⟩)
      · by_contra hc
        exact hmin n (by omega) hb
      · exact absurd h (by push Not; exact hno)
  · rw [R.nτ_noStop h]
    constructor
    · intro hm; exact Or.inr ⟨hm, by push Not at h; exact h⟩
    · rintro (⟨n, -, hb⟩ | ⟨hm, -⟩)
      · exact absurd ⟨n, hb⟩ h
      · exact hm

end RawScheme

namespace Scheme

variable {E : Type*} [NormedAddCommGroup E] (S : Scheme E)

def toRaw : RawScheme E where
  toProjData := S.toProjData
  t0 := S.t0
  T := S.T
  nf := S.nf
  a0 := S.a0
  μ := S.μ

lemma toRaw_Tn (n : ℕ) : S.toRaw.Tn n = S.Tn n := rfl

lemma toRaw_gam (n : ℕ) : S.toRaw.gam n = S.gam n := rfl

lemma toRaw_dev (n : ℕ) (t : ℝ) : S.toRaw.dev n t = S.dev n t := rfl

/-- For a continuous path the rational and real exit events agree. -/
lemma badQ_iff (n : ℕ) :
    S.toRaw.BadQ n ↔ ∃ t ∈ Icc (0 : ℝ) S.T, S.Bad n t := by
  have hT := S.T_pos
  constructor
  · intro h
    obtain ⟨t, ht, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hT.le)
      (S.continuous_dev n).continuousOn
    refine ⟨t, ht, ?_⟩
    unfold Scheme.Bad
    by_contra hc
    push Not at hc
    have hgap : 0 < S.σ - S.dev n t := by linarith
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hgap
    obtain ⟨r, hr0, hrT, hr⟩ := h k
    have := hmax (show (r : ℝ) ∈ Icc (0 : ℝ) S.T from ⟨hr0, hrT⟩)
    have h2 : S.dev n r ≤ S.dev n t := this
    have : S.toRaw.σ = S.σ := rfl
    rw [toRaw_dev, this] at hr
    linarith
  · rintro ⟨t, ht, hb⟩ k
    have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have hcont := (S.continuous_dev n).continuousAt (x := t)
    rw [Metric.continuousAt_iff] at hcont
    obtain ⟨δ, hδ, hδ'⟩ := hcont _ hk
    have hlo : max (t - δ) 0 < min (t + δ) S.T := by
      rw [max_lt_iff, lt_min_iff, lt_min_iff]
      refine ⟨⟨by linarith, by linarith [ht.2]⟩, by linarith [ht.1], hT⟩
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hlo
    rw [max_lt_iff] at hr1
    rw [lt_min_iff] at hr2
    refine ⟨r, hr1.2.le, hr2.2.le, ?_⟩
    have hd : dist (r : ℝ) t < δ := by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hr1.1, hr2.1]
    have := hδ' hd
    rw [Real.dist_eq, abs_lt] at this
    have hs : S.toRaw.σ = S.σ := rfl
    rw [toRaw_dev, hs]
    unfold Scheme.Bad at hb
    linarith [this.1]

lemma blockBad_iff (n : ℕ) : S.toRaw.BlockBad n ↔ S.BlockBad n := by
  unfold RawScheme.BlockBad Scheme.BlockBad
  rw [badQ_iff]
  rfl

lemma nτ_toRaw : S.toRaw.nτ = S.nτ := by
  by_cases h : ∃ n, S.BlockBad n
  · have h' : ∃ n, S.toRaw.BlockBad n := by
      obtain ⟨n, hn⟩ := h; exact ⟨n, (blockBad_iff S n).2 hn⟩
    obtain ⟨s1, m1⟩ := S.toRaw.nτ_spec h'
    obtain ⟨s2, m2⟩ := S.nτ_spec h
    rcases lt_trichotomy S.toRaw.nτ S.nτ with hl | he | hg
    · exact absurd ((blockBad_iff S _).1 s1) (m2 _ hl)
    · exact he
    · exact absurd ((blockBad_iff S _).2 s2) (m1 _ hg)
  · have h' : ¬ ∃ n, S.toRaw.BlockBad n := by
      rintro ⟨n, hn⟩; exact h ⟨n, (blockBad_iff S n).1 hn⟩
    rw [S.toRaw.nτ_noStop h', S.nτ_noStop h]
    rfl

/-- The phases of a scheme (with continuous path) are those of its raw version. -/
lemma psi_toRaw (n : ℕ) : S.toRaw.psi n = S.psi n := by
  unfold RawScheme.psi Scheme.psi
  rw [nτ_toRaw]
  rfl

end Scheme

/-! ## Measurability -/

section Meas

variable {E : Type*} [NormedAddCommGroup E] {Ω : Type*} [m : MeasurableSpace Ω]
  {Y : Type*} [MeasurableSpace Y] (pd : ProjData E) (Φ : Y → E)
  (F : ℝ → MeasurableSpace Ω) (hFm : Monotone F) (hF : ∀ s, F s ≤ m)
  (t0 T : ℝ) (hT : 0 ≤ T) (nf : ℕ) (a0 : Ω → ℝ) (x : ℝ → Ω → Y)

/-- The raw scheme of the sample point `ω`. -/
def rawOf (ω : Ω) : RawScheme E where
  toProjData := pd
  t0 := t0
  T := T
  nf := nf
  a0 := a0 ω
  μ := fun s => Φ (x s ω)

include hFm hT in
lemma tn_mono {i j : ℕ} (h : i ≤ j) : F (t0 + i * T) ≤ F (t0 + j * T) := by
  apply hFm
  have : (i : ℝ) ≤ j := by exact_mod_cast h
  nlinarith

variable (hproj : Measurable fun p : ℝ × Y => pd.proj p.1 (Φ p.2))
  (hdev : Measurable fun p : ℝ × Y => ‖Φ p.2 - pd.q p.1‖)
  (hx : ∀ s, Measurable[F s] (x s)) (ha : Measurable[F t0] a0)

include hFm hT hproj ha hx in
lemma measurable_gam (n : ℕ) :
    Measurable[F (t0 + n * T)] (fun ω => (rawOf pd Φ t0 T nf a0 x ω).gam n) := by
  induction n with
  | zero =>
    have h0 : Measurable[F t0] (fun ω => pd.proj (a0 ω) (Φ (x t0 ω))) :=
      hproj.comp (ha.prodMk (hx t0))
    have e : t0 + ((0 : ℕ) : ℝ) * T = t0 := by simp
    have hg : (fun ω => (rawOf pd Φ t0 T nf a0 x ω).gam 0) =
        fun ω => pd.proj (a0 ω) (Φ (x t0 ω)) := by
      funext ω
      simp [rawOf, RawScheme.gam, RawScheme.Tn]
    rw [e, hg]
    exact h0
  | succ n ih =>
    have h1 : Measurable[F (t0 + ((n + 1 : ℕ) : ℝ) * T)]
        (fun ω => (rawOf pd Φ t0 T nf a0 x ω).gam n) :=
      ih.mono (tn_mono F hFm t0 T hT (Nat.le_succ n)) le_rfl
    have h2 : Measurable[F (t0 + ((n + 1 : ℕ) : ℝ) * T)] (x (t0 + ((n + 1 : ℕ) : ℝ) * T)) :=
      hx _
    exact hproj.comp (h1.prodMk h2)

include hFm hT hproj hdev ha hx in
lemma measurableSet_blockBad (n : ℕ) :
    MeasurableSet[F (t0 + n * T)] {ω | (rawOf pd Φ t0 T nf a0 x ω).BlockBad n} := by
  by_cases hn : 1 ≤ n ∧ n ≤ nf
  swap
  · have : {ω | (rawOf pd Φ t0 T nf a0 x ω).BlockBad n} = ∅ := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨h1, h2, -⟩
      exact hn ⟨h1, h2⟩
    rw [this]
    exact @MeasurableSet.empty _ (F _)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hg := measurable_gam pd Φ F hFm t0 T hT nf a0 x hproj hx ha m
  have hset : {ω | (rawOf pd Φ t0 T nf a0 x ω).BlockBad (m + 1)} =
      ⋂ k : ℕ, ⋃ r : ℚ, ⋃ (_ : 0 ≤ (r : ℝ) ∧ (r : ℝ) ≤ T),
        {ω | pd.σ - 1 / ((k : ℝ) + 1) <
          ‖Φ (x (t0 + (m : ℝ) * T + r) ω) - pd.q ((rawOf pd Φ t0 T nf a0 x ω).gam m)‖} := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_iUnion, exists_prop,
      RawScheme.BlockBad, RawScheme.BadQ, RawScheme.dev, rawOf, RawScheme.Tn, Nat.add_sub_cancel]
    constructor
    · rintro ⟨-, -, h⟩ k
      obtain ⟨r, a, b, c⟩ := h k
      exact ⟨r, ⟨a, b⟩, c⟩
    · intro h
      refine ⟨hn.1, hn.2, fun k => ?_⟩
      obtain ⟨r, ⟨a, b⟩, c⟩ := h k
      exact ⟨r, a, b, c⟩
  rw [hset]
  refine MeasurableSet.iInter fun k => MeasurableSet.iUnion fun r => MeasurableSet.iUnion fun hr => ?_
  have h1 : Measurable[F (t0 + ((m + 1 : ℕ) : ℝ) * T)]
      (fun ω => (rawOf pd Φ t0 T nf a0 x ω).gam m) :=
    hg.mono (tn_mono F hFm t0 T hT (Nat.le_succ m)) le_rfl
  have h2 : Measurable[F (t0 + ((m + 1 : ℕ) : ℝ) * T)] (x (t0 + (m : ℝ) * T + r)) :=
    (hx _).mono (hFm (by push_cast; linarith [hr.2])) le_rfl
  exact measurableSet_lt measurable_const (hdev.comp (h1.prodMk h2))

include hFm hT hproj hdev ha hx in
lemma measurableSet_nτ_le (i m : ℕ) (hm : m ≤ i) :
    MeasurableSet[F (t0 + i * T)] {ω | (rawOf pd Φ t0 T nf a0 x ω).nτ ≤ m} := by
  have hB : ∀ n ≤ i, MeasurableSet[F (t0 + i * T)]
      {ω | (rawOf pd Φ t0 T nf a0 x ω).BlockBad n} := fun n hn =>
    (tn_mono F hFm t0 T hT hn) _
      (measurableSet_blockBad pd Φ F hFm t0 T hT nf a0 x hproj hdev hx ha n)
  have hset : {ω | (rawOf pd Φ t0 T nf a0 x ω).nτ ≤ m} =
      (⋃ n : ℕ, ⋃ (_ : n ≤ m), {ω | (rawOf pd Φ t0 T nf a0 x ω).BlockBad n}) ∪
      {ω | nf + 1 ≤ m ∧ ∀ n, ¬ (rawOf pd Φ t0 T nf a0 x ω).BlockBad n} := by
    ext ω
    simp only [Set.mem_setOf_eq, RawScheme.nτ_le_iff, Set.mem_union, Set.mem_iUnion,
      exists_prop]
    exact Iff.rfl
  rw [hset]
  refine MeasurableSet.union (MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun hn =>
    hB n (hn.trans hm)) ?_
  by_cases hnf : nf + 1 ≤ m
  · have : {ω | nf + 1 ≤ m ∧ ∀ n, ¬ (rawOf pd Φ t0 T nf a0 x ω).BlockBad n} =
        ⋂ n : ℕ, ⋂ (_ : n ≤ nf), {ω | (rawOf pd Φ t0 T nf a0 x ω).BlockBad n}ᶜ := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_compl_iff]
      constructor
      · rintro ⟨-, h⟩ n -; exact h n
      · intro h
        refine ⟨hnf, fun n hb => ?_⟩
        exact h n hb.2.1 hb
    rw [this]
    exact MeasurableSet.iInter fun n => MeasurableSet.iInter fun hn =>
      (hB n (by omega)).compl
  · have : {ω | nf + 1 ≤ m ∧ ∀ n, ¬ (rawOf pd Φ t0 T nf a0 x ω).BlockBad n} = ∅ := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      exact fun h => hnf h.1
    rw [this]
    exact @MeasurableSet.empty _ (F _)

include hFm hT hproj hdev ha hx in
/-- **The phases are `ℱ_{T_i}`-measurable**: `ψ_i = γ_{(i+1) ∧ n_τ - 1}` depends only on the path up
to `T_i`. -/
theorem measurable_psi (i : ℕ) :
    Measurable[F (t0 + i * T)] (fun ω => (rawOf pd Φ t0 T nf a0 x ω).psi i) := by
  set k : Ω → ℕ := fun ω => min (i + 1) (rawOf pd Φ t0 T nf a0 x ω).nτ with hk
  have hkm : Measurable[F (t0 + i * T)] k := by
    letI : MeasurableSpace Ω := F (t0 + i * T)
    refine measurable_of_Iic fun m => ?_
    by_cases hm : m ≤ i
    · have : k ⁻¹' Set.Iic m = {ω | (rawOf pd Φ t0 T nf a0 x ω).nτ ≤ m} := by
        ext ω
        simp only [hk, Set.mem_preimage, Set.mem_Iic, Set.mem_setOf_eq]
        omega
      rw [this]
      exact measurableSet_nτ_le pd Φ F hFm t0 T hT nf a0 x hproj hdev hx ha i m hm
    · have : k ⁻¹' Set.Iic m = Set.univ := by
        ext ω
        simp only [hk, Set.mem_preimage, Set.mem_Iic, Set.mem_univ, iff_true]
        omega
      rw [this]
      exact @MeasurableSet.univ _ (F _)
  letI : MeasurableSpace Ω := F (t0 + i * T)
  have hG : Measurable (fun p : ℕ × Ω =>
      (rawOf pd Φ t0 T nf a0 x p.2).gam (min p.1 (i + 1) - 1)) := by
    refine measurable_from_prod_countable_right fun n => ?_
    have h := measurable_gam pd Φ F hFm t0 T hT nf a0 x hproj hx ha (min n (i + 1) - 1)
    exact h.mono (tn_mono F hFm t0 T hT (by omega)) le_rfl
  have hc := hG.comp (hkm.prodMk measurable_id)
  have e : (fun ω => (rawOf pd Φ t0 T nf a0 x ω).psi i) =
      (fun p : ℕ × Ω => (rawOf pd Φ t0 T nf a0 x p.2).gam (min p.1 (i + 1) - 1)) ∘
        (fun ω => (k ω, ω)) := by
    funext ω
    simp only [Function.comp, hk, RawScheme.psi]
    congr 2
    omega
  rw [e]
  exact hc

end Meas

end Kuramoto
