module

public import KuramotoLean.T1.ZeroDisorder
public import KuramotoLean.T1.SmallDecay
public import KuramotoLean.T1.PerturbLeftMode

/-! # T1-6: linear semigroup estimates from decay on the stable complement -/

@[expose] public section

noncomputable section

open Real Set

namespace Kuramoto.T1

/-- All analytic fields of the concrete forward and adjoint semigroups follow
from decay on the stable complement of a normalized stationary profile. -/
def linearInputsFor_of_decay {P : Params} {δ r g C : ℝ} (hr : SelfCons P δ r)
    (V : V0Data P δ r) (hg : 0 < g) (hC : 0 < C) (hd : StableDecay V g C) :
    LinearInputsFor P δ r hr V := by
  let hb := Tq_bound_of_decay V hr hg hC hd
  let M := hb.choose
  have hM : 0 < M := hb.choose_spec.1
  let hf := Tq_forward_fields_of_bound P δ r M hM hb.choose_spec.2
  let ha := Taq_regularity_of_decay P V hr hg hC hd
  let hi := Taq_adj_incr_field_of_bound P V M hM
    (fun _ ht x => Taq_bound_of_forward δ r M hM hb.choose_spec.2 ht x)
  let A := ha.choose_spec.2.choose
  exact {
    T := fun s ψ => Tq δ r ψ s
    Tadj := fun s ψ => Taq δ r ψ s
    T_zero := fun s ψ => Tq_zero δ r ψ s
    T_add := fun s ψ a b => Tq_add δ r ψ s a b
    T_incl := fun s t h ψ τ => Tq_incl δ r ψ h τ
    Tadj_incl := fun s t h ψ τ => Taq_incl δ r ψ h τ
    T_rot := fun s ψ τ => Tq_rot δ r ψ s τ
    T_dq := fun s ψ _ ht => Tq_dq_fixed V hr s ψ ht
    p_T := fun s ψ _ u _ ht => pCLM_Tq V s ψ ht u
    dual := fun s ψ _ u h ht => Tq_dual_field δ r ψ s ht u h
    γL := g
    γL_pos := hg
    CL := C
    CL_pos := hC
    decay := fun ψ t u ht => hd ψ t u ht.le
    Csm := hf.choose
    Csm_pos := hf.choose_spec.1
    smoothing := hf.choose_spec.2.1
    Ccont := fun _ => hf.choose
    Ccont_pos := fun _ _ _ => hf.choose_spec.1
    cont := hf.choose_spec.2.2
    γadj := ha.choose
    γadj_pos := ha.choose_spec.1
    Cadj := A
    Cadj_pos := ha.choose_spec.2.choose_spec.1
    adj_reg_proj := fun β hβ hβ₁ γ hγ hγg ψ t u ht =>
      (ha.choose_spec.2.choose_spec.2 β γ hβ hβ₁ hγ hγg ψ t u ht).1
    adj_reg := fun β hβ hβ₁ γ hγ hγg ψ t u ht =>
      (ha.choose_spec.2.choose_spec.2 β γ hβ hβ₁ hγ hγg ψ t u ht).2
    Cadj2 := hi.choose
    Cadj2_pos := hi.choose_spec.1
    adj_incr := hi.choose_spec.2
    Tadj_add := fun s ψ a b => Taq_add δ r ψ s a b
    Tadj_comm_P0adj := fun ψ _ ht => Taq_comm_P0adj V hr 1 ψ ht
    generator := fun s _ ψ _ hu hm => Tq_generator δ r ψ s hu hm
    generator_adj := fun s _ ψ _ hu hm => Taq_generator δ r ψ s hu hm }

/-- A common branch interval, normalized modes and transverse decay constants.
The same modes satisfy the base-relative Lipschitz bound in `LinearTheory`. -/
theorem exists_decay_family (P : Params) (hK : 1 < P.K) :
    let B := stBranch P hK
    ∃ (η : ℝ) (hη : 0 < η), η ≤ B.δ₀ ∧ ∃ L > (0:ℝ), ∃ g > (0:ℝ), ∃ C > (0:ℝ),
    ∃ V : ∀ (δ : ℝ), |δ| < η → V0Data P δ (B.rδ δ), ∀ δ h,
      StableDecay (V δ h) g C ∧
        ‖(V δ h).prof.v0 1 - (V 0 (by simpa using hη)).prof.v0 1‖ ≤ L*|δ| := by
  let B := stBranch P hK
  obtain ⟨ρ, hρ, L, hL, hmode⟩ := leftMode_stBranch P hK
  obtain ⟨σ, hσ, g, hg, C, hC, hdec⟩ := Tq_decay_stBranch P hK L hL.le
  let η := min (min ρ σ) B.δ₀
  have hη : 0 < η := lt_min (lt_min hρ hσ) (stBranch_spec P hK).1
  have hηρ : η ≤ ρ := (min_le_left _ _).trans (min_le_left _ _)
  have hησ : η ≤ σ := (min_le_left _ _).trans (min_le_right _ _)
  have hex (δ : ℝ) (h : |δ| < η) := hmode δ (h.trans_le hηρ)
  choose V hV using hex
  refine ⟨η, hη, min_le_right _ _, L, hL, g, hg, C, hC, V, fun δ h => ?_⟩
  have h0 := hV 0 (by simpa using hη)
  simp only [abs_zero, mul_zero, norm_le_zero_iff, sub_eq_zero] at h0
  exact ⟨hdec δ (h.trans_le hησ) (V δ h) (hV δ h), h0 ▸ hV δ h⟩

end Kuramoto.T1
