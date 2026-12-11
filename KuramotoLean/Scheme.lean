module

public import KuramotoLean.MildBound
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Order.WellFounded
public import Mathlib.Topology.Order.Lattice
public import Mathlib.Order.Interval.Set.Basic

/-!
# The iterative scheme: times, stopping couple, phases, `ν_{n,t}` (block E1)

Luçon–Poquet, arXiv:1505.00497, §2.6.1 (`eq:hyp_bound_T`, `eq:stopping_couple`, `eq:tau_n`,
`eq:psi_n`, `eq:nu_stopped`, `eq:mild_nu_n`) and Lemma 2.8 (`lem:existence projM`).

Everything is deterministic: a fixed continuous path `μ : ℝ → E` (later `E = Hd P`, level `-1`).
The random variables of the paper are obtained by evaluating these definitions on the sample path.

**Indexing.** The paper's `T_n = N^{1/2} t_0^N + nT` is `Scheme.Tn n` (with `t0 = N^{1/2} t_0^N`).
Block `n ∈ {1,…,n_f}` is `[T_{n-1}, T_n]`. The unstopped phases are `γ_n = proj(μ_{T_n})`
(`gam n`), the stopping couple `(n_τ, τ)` is `(nτ, τ)`, the stopped phases `ψ_{n-1}` of `eq:psi_n`
are `psi (n-1)`, and `ν_{n,t}` is `nu n t`.

**Reading of `eq:psi_n`.** The displayed formula contains a stray `t`; we read `ψ_{n-1}` as the
phase of the projection at the start of block `n ∧ n_τ`, i.e. `ψ_{n-1} = γ_{(n∧n_τ)-1}`
(this agrees with `ψ_{n-1} = γ_{n-1}` for `n ≤ n_τ`, which is all that is used before stopping).
-/

@[expose] public section

noncomputable section

namespace Kuramoto

open Set

/-- **Abstraction of `proj_M`** (block C6), as used in [LP, §2.6.1, §5] (Lemma 2.8,
`lem:existence projM`): a family `q : ℝ → E` of points of `M` (here `q ψ = q_ψ`), a radius `σ > 0`
and a map `proj : ℝ → E → ℝ`: `proj a h` is the phase of the projection of `h` *near the hint
`a`* (a real lift of `𝕋`; a single global real lift of the phase does not exist, since `M` is a
circle). It comes with the facts the paper uses: the orthogonality `P^0_ψ(h - q_ψ) = 0` for
`ψ = proj a h` (with `p ψ` the functional `p_ψ` of `P^0_ψ u = p_ψ(u) ∂_θ q_ψ`) when `h` is within
`σ` of `q_a`, the Lipschitz bound coming from smoothness of `proj_M` (used in
`eq:bound_delta_psi`) on such a ball, and consistency of the hint. -/
structure ProjData (E : Type*) [NormedAddCommGroup E] where
  /-- The manifold `M`: `ψ ↦ q_ψ`. -/
  q : ℝ → E
  /-- The functional `p_ψ`. -/
  p : ℝ → E → ℝ
  /-- The projection `proj_M` near a hint, valued in (a lift of) the phase circle. -/
  proj : ℝ → E → ℝ
  /-- The radius `σ` of Lemma 2.8. -/
  σ : ℝ
  σ_pos : 0 < σ
  /-- The Lipschitz constant of `proj_M` on the tube. -/
  Cproj : ℝ
  Cproj_nonneg : 0 ≤ Cproj
  /-- `P^0_ψ (h - q_ψ) = 0` for `ψ = proj_M h`, when `‖h - q_a‖ ≤ σ`. -/
  proj_spec : ∀ a h, ‖h - q a‖ ≤ σ → p (proj a h) (h - q (proj a h)) = 0
  /-- Smoothness of `proj_M` on the ball around `q_a` (Lipschitz bound, [LP, `eq:bound_delta_psi`]). -/
  proj_lip : ∀ a h h', ‖h - q a‖ ≤ σ → ‖h' - q a‖ ≤ σ →
    |proj a h - proj a h'| ≤ Cproj * ‖h - h'‖
  /-- Consistency of the hint: re-projecting `h` near its own projection returns it. -/
  proj_fix : ∀ a h, ‖h - q (proj a h)‖ ≤ σ → proj (proj a h) h = proj a h

/-- The data of the scheme: the projection, the initial time `t0 = N^{1/2} t_0^N`, the block
length `T > 0`, the number of blocks `n_f`, and the continuous path `μ`. -/
structure Scheme (E : Type*) [NormedAddCommGroup E] extends ProjData E where
  t0 : ℝ
  T : ℝ
  nf : ℕ
  T_pos : 0 < T
  /-- The hint for the first phase `γ_0 = proj a0 (μ_{T_0})` (the later phases use the previous one). -/
  a0 : ℝ
  μ : ℝ → E
  μ_cont : Continuous μ

namespace Scheme

open Classical

variable {E : Type*} [NormedAddCommGroup E] (S : Scheme E)

/-! ## Times -/

/-- `T_n = t0 + n T`. -/
def Tn (n : ℕ) : ℝ := S.t0 + n * S.T

lemma Tn_succ (n : ℕ) : S.Tn (n + 1) = S.Tn n + S.T := by
  unfold Scheme.Tn; push_cast; ring

lemma Tn_zero : S.Tn 0 = S.t0 := by simp [Scheme.Tn]

lemma Tn_mono {m n : ℕ} (h : m ≤ n) : S.Tn m ≤ S.Tn n := by
  unfold Scheme.Tn
  have := S.T_pos
  have : (m : ℝ) ≤ n := by exact_mod_cast h
  nlinarith

/-- **`n_f = ⌊(t_f - t_0)/T⌋`** [LP, §2.6.1], for a final time with `a = N^{1/2}(t_f - t_0^N)`:
the number of whole blocks that fit. -/
lemma floor_blocks_le (a : ℝ) (ha : 0 ≤ a) : (⌊a / S.T⌋₊ : ℝ) * S.T ≤ a := by
  have := S.T_pos
  have h := Nat.floor_le (div_nonneg ha this.le)
  calc (⌊a / S.T⌋₊ : ℝ) * S.T ≤ (a / S.T) * S.T := by gcongr
    _ = a := by field_simp

lemma lt_floor_blocks (a : ℝ) : a < ((⌊a / S.T⌋₊ : ℝ) + 1) * S.T := by
  have := S.T_pos
  have h := Nat.lt_floor_add_one (a / S.T)
  calc a = (a / S.T) * S.T := by field_simp
    _ < _ := by gcongr

/-- **The blocks tile `[T_0, T_{n_f}]`**: every `s` there lies in some block `[T_m, T_m + T]`,
`m < n_f` (block number `n = m + 1`), when `n_f ≥ 1`. -/
theorem blocks_cover (hnf : 1 ≤ S.nf) {s : ℝ} (hs : s ∈ Icc (S.Tn 0) (S.Tn S.nf)) :
    ∃ m < S.nf, ∃ t ∈ Icc 0 S.T, s = S.Tn m + t := by
  have hT := S.T_pos
  obtain ⟨hs0, hs1⟩ := hs
  rw [Tn_zero] at hs0
  set r := (s - S.t0) / S.T with hr
  have hr0 : 0 ≤ r := div_nonneg (by linarith) hT.le
  have hsr : s = S.t0 + r * S.T := by rw [hr]; field_simp; ring
  have hrn : r ≤ S.nf := by
    have : s - S.t0 ≤ S.nf * S.T := by unfold Scheme.Tn at hs1; linarith
    rw [hr, div_le_iff₀ hT]; exact this
  by_cases hk : ⌊r⌋₊ + 1 ≤ S.nf
  · refine ⟨⌊r⌋₊, by omega, s - S.Tn ⌊r⌋₊, ⟨?_, ?_⟩, by ring⟩
    · have := Nat.floor_le hr0
      unfold Scheme.Tn; nlinarith
    · have := Nat.lt_floor_add_one r
      unfold Scheme.Tn; nlinarith
  · have hkn : (S.nf : ℝ) ≤ ⌊r⌋₊ := by exact_mod_cast (by omega : S.nf ≤ ⌊r⌋₊)
    have hfl := Nat.floor_le hr0
    have hrn' : r = S.nf := le_antisymm hrn (hkn.trans hfl)
    refine ⟨S.nf - 1, by omega, s - S.Tn (S.nf - 1), ⟨?_, ?_⟩, by ring⟩
    · unfold Scheme.Tn
      rw [Nat.cast_sub hnf, hsr, hrn']; push_cast; nlinarith
    · unfold Scheme.Tn
      rw [Nat.cast_sub hnf, hsr, hrn']; push_cast; nlinarith

/-- Every point of a block lies in `[T_0, T_{n_f}]`. -/
lemma block_sub {m : ℕ} (hm : m < S.nf) {t : ℝ} (ht : t ∈ Icc 0 S.T) :
    S.Tn m + t ∈ Icc (S.Tn 0) (S.Tn S.nf) := by
  refine ⟨?_, ?_⟩
  · linarith [S.Tn_mono (Nat.zero_le m), ht.1]
  · linarith [S.Tn_mono (Nat.succ_le_of_lt hm), Tn_succ S m, ht.2]

/-- The blocks overlap only at endpoints: for `t, t' ∈ [0,T)`, `T_m + t = T_{m'} + t'` forces
`m = m'`. -/
lemma block_unique {m m' : ℕ} {t t' : ℝ} (ht : t ∈ Ico 0 S.T) (ht' : t' ∈ Ico 0 S.T)
    (h : S.Tn m + t = S.Tn m' + t') : m = m' := by
  have hT := S.T_pos
  unfold Scheme.Tn at h
  have h1 : (m : ℝ) < m' + 1 := by
    by_contra hc; push Not at hc
    nlinarith [ht.1, ht'.2]
  have h2 : (m' : ℝ) < m + 1 := by
    by_contra hc; push Not at hc
    nlinarith [ht'.1, ht.2]
  have h1' : m < m' + 1 := by exact_mod_cast h1
  have h2' : m' < m + 1 := by exact_mod_cast h2
  omega

/-! ## The stopping couple -/

/-- The deviation of the path in block `n` from `q_{γ_{n-1}}`:
`‖μ_{T_{n-1}+t} - q_{γ_{n-1}}‖_{-1,d}`, where `γ_n = proj_M(μ_{T_n})`. -/
def gam (n : ℕ) : ℝ :=
  Nat.rec (S.proj S.a0 (S.μ (S.Tn 0))) (fun m g => S.proj g (S.μ (S.Tn (m + 1)))) n

lemma gam_succ (n : ℕ) : S.gam (n + 1) = S.proj (S.gam n) (S.μ (S.Tn (n + 1))) := rfl

lemma gam_zero : S.gam 0 = S.proj S.a0 (S.μ S.t0) := by
  simp [gam, Tn_zero]

/-- For `1 ≤ n`: `γ_n = proj_{γ_{n-1}}(μ_{T_n})`. -/
lemma gam_eq_proj {n : ℕ} (h1 : 1 ≤ n) :
    S.gam n = S.proj (S.gam (n - 1)) (S.μ (S.Tn n)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp [gam_succ]

/-- `γ_n` is a fixed point of the re-projection of `μ_{T_n}` (when `μ_{T_n}` is in the tube
around `q_{γ_n}`). -/
lemma gam_fix (n : ℕ) (h : ‖S.μ (S.Tn n) - S.q (S.gam n)‖ ≤ S.σ) :
    S.proj (S.gam n) (S.μ (S.Tn n)) = S.gam n := by
  cases n with
  | zero => exact S.proj_fix S.a0 (S.μ (S.Tn 0)) h
  | succ n => rw [gam_succ] at h ⊢; exact S.proj_fix (S.gam n) (S.μ (S.Tn (n + 1))) h

/-- `‖μ_{T_{n-1}+t} - q_{γ_{n-1}}‖`. -/
def dev (n : ℕ) (t : ℝ) : ℝ := ‖S.μ (S.Tn (n - 1) + t) - S.q (S.gam (n - 1))‖

/-- The event inside the infimum of `eq:stopping_couple`. -/
def Bad (n : ℕ) (t : ℝ) : Prop := S.σ ≤ S.dev n t

/-- Block `n ∈ {1,…,n_f}` is left in `[0,T]`. -/
def BlockBad (n : ℕ) : Prop := 1 ≤ n ∧ n ≤ S.nf ∧ ∃ t ∈ Icc (0 : ℝ) S.T, S.Bad n t

/-- The set whose lexicographic infimum is the stopping couple `(n_τ, τ)` of
`eq:stopping_couple`. -/
def BadSet : Set (ℕ × ℝ) :=
  {p | 1 ≤ p.1 ∧ p.1 ≤ S.nf ∧ p.2 ∈ Icc (0 : ℝ) S.T ∧ S.Bad p.1 p.2}

lemma continuous_dev (n : ℕ) : Continuous (S.dev n) := by
  unfold Scheme.dev
  exact (S.μ_cont.comp (continuous_const.add continuous_id)).sub continuous_const |>.norm

lemma bdd_tauSet (n : ℕ) : BddBelow {t | t ∈ Icc (0 : ℝ) S.T ∧ S.Bad n t} :=
  ⟨0, fun _ hx => hx.1.1⟩

lemma isClosed_tauSet (n : ℕ) : IsClosed {t | t ∈ Icc (0 : ℝ) S.T ∧ S.Bad n t} := by
  have h : {t | t ∈ Icc (0 : ℝ) S.T ∧ S.Bad n t} = Icc 0 S.T ∩ {t | S.σ ≤ S.dev n t} := rfl
  rw [h]
  exact isClosed_Icc.inter (isClosed_le continuous_const (S.continuous_dev n))

/-- `n_τ`: the first block that is left; `n_f + 1` stands for `+∞` (no stopping). -/
def nτ : ℕ := if h : ∃ n, S.BlockBad n then Nat.find h else S.nf + 1

/-- `τ`: the first exit time in block `n_τ` (`T` if there is no stopping). -/
def τ : ℝ :=
  if h : {t | t ∈ Icc (0 : ℝ) S.T ∧ S.Bad S.nτ t}.Nonempty then
    sInf {t | t ∈ Icc (0 : ℝ) S.T ∧ S.Bad S.nτ t} else S.T

/-- `τ^n` of `eq:tau_n`: `T` if `n < n_τ`, and `τ` if `n ≥ n_τ`. -/
def tauN (n : ℕ) : ℝ := if n < S.nτ then S.T else S.τ

/-- Stopping is well defined (1): the first bad block exists and is minimal. -/
lemma nτ_spec (h : ∃ n, S.BlockBad n) : S.BlockBad S.nτ ∧ ∀ n < S.nτ, ¬ S.BlockBad n := by
  have e : S.nτ = Nat.find h := by unfold nτ; rw [dif_pos h]
  rw [e]
  exact ⟨Nat.find_spec h, fun n hn => Nat.find_min h hn⟩

lemma nτ_noStop (h : ¬ ∃ n, S.BlockBad n) : S.nτ = S.nf + 1 := by unfold nτ; rw [dif_neg h]

lemma nτ_pos_le (h : ∃ n, S.BlockBad n) : 1 ≤ S.nτ ∧ S.nτ ≤ S.nf :=
  ⟨(nτ_spec S h).1.1, (nτ_spec S h).1.2.1⟩

/-- No stopping before `n_τ`: for `1 ≤ n < n_τ` (and `n ≤ n_f`), the path stays `σ`-close to
`q_{γ_{n-1}}` on the whole block. -/
lemma dev_lt_of_lt {n : ℕ} (h1 : 1 ≤ n) (hn : n ≤ S.nf) (hnτ : n < S.nτ) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) S.T) : S.dev n t < S.σ := by
  by_contra hc
  push Not at hc
  by_cases h : ∃ n, S.BlockBad n
  · exact (nτ_spec S h).2 n hnτ ⟨h1, hn, t, ht, hc⟩
  · exact h ⟨n, h1, hn, t, ht, hc⟩

/-- **The stopping time is well defined** (2): if some block is left, then `(n_τ, τ)` is a bad
point (the infimum over `t` is attained, by continuity of the path), and at `n_τ` the path is
`σ`-close before `τ`. -/
theorem τ_spec (h : ∃ n, S.BlockBad n) :
    S.τ ∈ Icc (0 : ℝ) S.T ∧ S.Bad S.nτ S.τ ∧
      ∀ t ∈ Icc (0 : ℝ) S.T, t < S.τ → S.dev S.nτ t < S.σ := by
  obtain ⟨⟨h1, h2, t, ht, hb⟩, -⟩ := nτ_spec S h
  have hne : {t | t ∈ Icc (0 : ℝ) S.T ∧ S.Bad S.nτ t}.Nonempty := ⟨t, ht, hb⟩
  have hτ : S.τ = sInf {t | t ∈ Icc (0 : ℝ) S.T ∧ S.Bad S.nτ t} := by
    unfold τ; rw [dif_pos hne]
  have hbdd : BddBelow {t | t ∈ Icc (0 : ℝ) S.T ∧ S.Bad S.nτ t} := bdd_tauSet S _
  have hmem := (isClosed_tauSet S S.nτ).csInf_mem hne hbdd
  rw [← hτ] at hmem
  refine ⟨hmem.1, hmem.2, fun s hs hlt => ?_⟩
  by_contra hc
  push Not at hc
  have := csInf_le hbdd (show s ∈ {t | t ∈ Icc (0 : ℝ) S.T ∧ S.Bad S.nτ t} from ⟨hs, hc⟩)
  rw [← hτ] at this
  exact absurd hlt (not_lt.2 this)

/-- **`(n_τ, τ)` is the lexicographic infimum** of `eq:stopping_couple`, and it is attained. -/
theorem stoppingCouple_isLeast (h : ∃ n, S.BlockBad n) :
    (S.nτ, S.τ) ∈ S.BadSet ∧
      ∀ p ∈ S.BadSet, toLex (S.nτ, S.τ) ≤ toLex p := by
  obtain ⟨⟨h1, h2, -⟩, hmin⟩ := nτ_spec S h
  obtain ⟨hτ0, hτb, hτl⟩ := τ_spec S h
  refine ⟨⟨h1, h2, hτ0, hτb⟩, fun p hp => ?_⟩
  obtain ⟨p1, p2, p3, p4⟩ := hp
  rw [Prod.Lex.le_iff]
  simp only [ofLex_toLex]
  rcases lt_trichotomy S.nτ p.1 with hlt | heq | hgt
  · exact Or.inl hlt
  · right
    refine ⟨heq, ?_⟩
    by_contra hc
    push Not at hc
    have p3' : p.2 ∈ Icc (0 : ℝ) S.T := p3
    have p4' : S.Bad S.nτ p.2 := by rw [heq]; exact p4
    exact absurd p4' (not_le.2 (hτl p.2 p3' hc))
  · exact absurd ⟨p1, p2, p.2, p3, p4⟩ (hmin p.1 hgt)

lemma τ_nonneg : 0 ≤ S.τ := by
  unfold Scheme.τ
  split_ifs with h
  · exact le_csInf h (fun _ hx => hx.1.1)
  · exact S.T_pos.le

lemma tauN_nonneg (n : ℕ) : 0 ≤ S.tauN n := by
  unfold Scheme.tauN
  split_ifs
  · exact S.T_pos.le
  · exact τ_nonneg S

lemma tauN_le (n : ℕ) : S.tauN n ≤ S.T := by
  unfold Scheme.tauN
  split_ifs with h
  · exact le_rfl
  · unfold Scheme.τ
    split_ifs with hne
    · obtain ⟨t, ht⟩ := hne
      exact (csInf_le (bdd_tauSet S _) ht).trans ht.1.2
    · exact le_rfl

/-! ## Phases and the process `ν_{n,t}` -/

/-- The stopped phases `ψ_{n}` of `eq:psi_n`: `ψ_{n-1} = γ_{(n ∧ n_τ) - 1}`
(see the module docstring for the reading of `eq:psi_n`), i.e. `ψ_n = γ_{(n+1) ∧ n_τ - 1}`. -/
def psi (n : ℕ) : ℝ := S.gam (min (n + 1) S.nτ - 1)

/-- **`ν_{n,t}`** of `eq:nu_stopped`: `μ_{(n ∧ n_τ - 1)T + t ∧ τ^n} - q_{ψ_{n-1}}`
(with `T_0 = t0` added to the times, see `Tn`). -/
def nu (n : ℕ) (t : ℝ) : E :=
  S.μ (S.Tn (min n S.nτ - 1) + min t (S.tauN n)) - S.q (S.psi (n - 1))

lemma continuous_nu (n : ℕ) : Continuous (S.nu n) := by
  unfold Scheme.nu
  exact (S.μ_cont.comp (continuous_const.add (continuous_id.min continuous_const))).sub
    continuous_const

/-- For `1 ≤ n ≤ n_τ`: `ψ_{n-1} = γ_{n-1}`. -/
lemma psi_pred_eq {n : ℕ} (h1 : 1 ≤ n) (hn : n ≤ S.nτ) : S.psi (n - 1) = S.gam (n - 1) := by
  unfold Scheme.psi
  rw [Nat.sub_add_cancel h1, min_eq_left hn]

/-- Before stopping the process is the unstopped one: for `1 ≤ n < n_τ`, `t ∈ [0,T]`,
`ν_{n,t} = μ_{T_{n-1}+t} - q_{γ_{n-1}}`. -/
lemma nu_unstopped {n : ℕ} (h1 : 1 ≤ n) (hn : n < S.nτ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) S.T) :
    S.nu n t = S.μ (S.Tn (n - 1) + t) - S.q (S.gam (n - 1)) := by
  unfold Scheme.nu
  rw [min_eq_left hn.le, psi_pred_eq S h1 hn.le]
  have : S.tauN n = S.T := by simp [Scheme.tauN, hn]
  rw [this, min_eq_left ht.2]

/-- `‖ν_{n,t}‖ < σ` before stopping: the stopped process stays in the tube of Lemma 2.8. -/
lemma norm_nu_lt {n : ℕ} (h1 : 1 ≤ n) (hn : n ≤ S.nf) (hnτ : n < S.nτ) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) S.T) : ‖S.nu n t‖ < S.σ := by
  rw [nu_unstopped S h1 hnτ ht]
  exact dev_lt_of_lt S h1 hn hnτ ht

/-- `ν_{n,0}`: the start of block `n ∧ n_τ`, centred at `q_{ψ_{n-1}}`. -/
lemma nu_zero (n : ℕ) : S.nu n 0 = S.μ (S.Tn (min n S.nτ - 1)) - S.q (S.psi (n - 1)) := by
  unfold Scheme.nu
  rw [min_eq_left (tauN_nonneg S n), add_zero]

/-- **Re-centring identity** [LP, §5, before `decomp_nu0`]:
`ν_{n+1,0} = q_{ψ_{n-1}} + ν_{n,T} - q_{ψ_n}` (for `1 ≤ n`, `n + 1 ≤ n_τ`). -/
theorem nu_recentre {n : ℕ} (h1 : 1 ≤ n) (hn : n + 1 ≤ S.nτ) :
    S.nu (n + 1) 0 = S.q (S.psi (n - 1)) + S.nu n S.T - S.q (S.psi n) := by
  have hT : S.T ∈ Icc (0 : ℝ) S.T := ⟨S.T_pos.le, le_rfl⟩
  rw [nu_unstopped S h1 (by omega) hT, nu_zero, psi_pred_eq S h1 (by omega)]
  have e : min (n + 1) S.nτ - 1 = n := by rw [min_eq_left hn]; rfl
  have e2 : S.Tn (n - 1) + S.T = S.Tn n := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp [Tn_succ]
  have e4 : S.psi n = S.gam n := by
    have := psi_pred_eq S (n := n + 1) (by omega) hn
    simpa using this
  simp only [Nat.add_sub_cancel, e, e2, e4]
  abel

/-- The jump of the phase between consecutive blocks [LP, `eq:bound_delta_psi`]:
`|ψ_n - ψ_{n-1}| ≤ C (‖ν_{n,T}‖ + ‖ν_{n,0}‖)` (for `1 ≤ n`, `n + 1 ≤ n_τ`), given that both
`ν_{n,0}` and `ν_{n,T}` lie in the tube of Lemma 2.8. -/
theorem psi_jump_le {n : ℕ} (h1 : 1 ≤ n) (hn : n + 1 ≤ S.nτ)
    (h0 : ‖S.nu n 0‖ ≤ S.σ) (hT : ‖S.nu n S.T‖ ≤ S.σ) :
    |S.psi n - S.psi (n - 1)| ≤ S.Cproj * (‖S.nu n S.T‖ + ‖S.nu n 0‖) := by
  have hTm : S.T ∈ Icc (0 : ℝ) S.T := ⟨S.T_pos.le, le_rfl⟩
  have h0m : (0 : ℝ) ∈ Icc (0 : ℝ) S.T := ⟨le_rfl, S.T_pos.le⟩
  have hnτ : n < S.nτ := by omega
  have e2 : S.Tn (n - 1) + S.T = S.Tn n := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp [Tn_succ]
  have e4 : S.psi n = S.gam n := by
    have := psi_pred_eq S (n := n + 1) (by omega) hn
    simpa using this
  rw [e4, psi_pred_eq S h1 hnτ.le]
  have hA : S.nu n S.T = S.μ (S.Tn n) - S.q (S.gam (n - 1)) := by
    rw [nu_unstopped S h1 hnτ hTm, e2]
  have hB : S.nu n 0 = S.μ (S.Tn (n - 1)) - S.q (S.gam (n - 1)) := by
    rw [nu_unstopped S h1 hnτ h0m, add_zero]
  have hA' : ‖S.μ (S.Tn n) - S.q (S.gam (n - 1))‖ ≤ S.σ := by rw [← hA]; exact hT
  have hB' : ‖S.μ (S.Tn (n - 1)) - S.q (S.gam (n - 1))‖ ≤ S.σ := by rw [← hB]; exact h0
  have hfix := S.gam_fix (n - 1) hB'
  have := S.proj_lip (S.gam (n - 1)) (S.μ (S.Tn n)) (S.μ (S.Tn (n - 1))) hA' hB'
  rw [hfix, ← gam_eq_proj S h1] at this
  have hd : S.μ (S.Tn n) - S.μ (S.Tn (n - 1)) = S.nu n S.T - S.nu n 0 := by
    rw [hA, hB]; abel
  rw [hd] at this
  refine this.trans (mul_le_mul_of_nonneg_left (norm_sub_le _ _) S.Cproj_nonneg)


/-! ## Connection with `MildBlock` -/

section Mild

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (S : Scheme E)

/-- The mild equation `eq:mild_nu_n` in the paper's (stopped) form, for the block `n`, with
abstract linear propagators `S0 = e^{tL_ψ}`, `U`, `W`, drift `D = D_{ψ_{n-1}}`, nonlinearity
`R = R_{ψ_{n-1}}` and noise `Z`:
`ν_{n,t} = S0(t∧τ^n) ν_{n,0} + ∫_0^{t∧τ^n} U(t∧τ^n - s) D ds
  - ∫_0^{t∧τ^n} W(t∧τ^n - s) R(ν_{n,s}) ds + Z_{t∧τ^n}` (here `U = -e^{·L}`-type signs are
absorbed in `U`, `W`, as in `MildBlock`). -/
def MildStopped (n : ℕ) (S0 U W : ℝ → E → E) (D : E) (R : E → E) (Z : ℝ → E) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) S.T, S.nu n t =
    S0 (min t (S.tauN n)) (S.nu n 0)
      + (∫ s in (0 : ℝ)..(min t (S.tauN n)), U (min t (S.tauN n) - s) D)
      - (∫ s in (0 : ℝ)..(min t (S.tauN n)), W (min t (S.tauN n) - s) (R (S.nu n s)))
      + Z (min t (S.tauN n))

/-- Before stopping (`n < n_τ`, so `τ^n = T`) the stopped mild equation is the unstopped one on
`[0,T]`, which is what `MildBlock.mild` asks. -/
lemma mild_of_stopped {n : ℕ} (hn : n < S.nτ) {S0 U W : ℝ → E → E} {D : E} {R : E → E}
    {Z : ℝ → E} (h : MildStopped S n S0 U W D R Z) :
    ∀ t ∈ Icc (0 : ℝ) S.T, S.nu n t =
      S0 t (S.nu n 0) + (∫ s in (0 : ℝ)..t, U (t - s) D)
        - (∫ s in (0 : ℝ)..t, W (t - s) (R (S.nu n s))) + Z t := by
  intro t ht
  have e : min t (S.tauN n) = t := by
    have : S.tauN n = S.T := by simp [tauN, hn]
    rw [this, min_eq_left ht.2]
  have := h t ht
  rwa [e] at this

/-- **The scheme's `ν_{n,·}` fits `MildBlock`** (block E2) for every unstopped block
`n < n_τ`, once the mild equation `eq:mild_nu_n` and the linear/`D`/`R`/noise bounds hold. The
resulting block has `ν = ν_{n,·}` and `ν 0 = μ_{T_{n-1}} - q_{γ_{n-1}}` (`nu_zero`). -/
def mildBlock {n : ℕ} (hn : n < S.nτ) (K : BlockConsts) (η : ℝ) (hT : K.T = S.T)
    (S0 U W : ℝ → E → E) (D : E) (R : E → E) (Z : ℝ → E)
    (hmild : MildStopped S n S0 U W D R Z)
    (hS0 : ∀ t ∈ Icc 0 K.T, ‖S0 t (S.nu n 0)‖ ≤ K.CL * Real.exp (-(K.γ * t)) * ‖S.nu n 0‖)
    (hU : ∀ τ ∈ Icc 0 K.T, ∀ u, ‖U τ u‖ ≤ 2 * K.CL * ‖u‖)
    (hW : ∀ τ ∈ Ioc 0 K.T, ∀ u, ‖W τ u‖ ≤ K.CL * (1 + τ ^ (-(1 / 2 : ℝ))) * ‖u‖)
    (hD : ‖D‖ ≤ K.CD * η) (hR : ∀ u, ‖u‖ ≤ K.r0 → ‖R u‖ ≤ K.CR * (‖u‖ ^ 2 + η * ‖u‖))
    (hZ : ∀ t ∈ Icc 0 K.T, ‖Z t‖ ≤ Real.sqrt K.T * η) : MildBlock E K η where
  ν := S.nu n
  S0 := S0
  U := U
  W := W
  D := D
  R := R
  Z := Z
  cont := (continuous_nu S n).continuousOn
  mild := by rw [hT]; exact mild_of_stopped S hn hmild
  hS0 := hS0
  hU := hU
  hW := hW
  hD := hD
  hR := hR
  hZ := hZ

end Mild

end Scheme

end Kuramoto
