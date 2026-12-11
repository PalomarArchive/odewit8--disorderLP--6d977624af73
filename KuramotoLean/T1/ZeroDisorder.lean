module

public import KuramotoLean.T1.UniformForward
public import KuramotoLean.T1.UniformAdjIncrement

/-! # T1-5: the linear semigroup inputs on the zero-disorder stationary branch -/

@[expose] public section

noncomputable section

open Real Set

namespace Kuramoto.T1

open SpecEnergy

/-- At zero disorder the chosen branch solves the stationary equation at its base radius. -/
theorem selfCons_zero_stBranch (P : Params) (hK : 1 < P.K) : SelfCons P 0 (stBranch P hK).r₀ := by
  obtain ⟨hδ, _, _, h0, hsc, _⟩ := stBranch_spec P hK
  simpa only [h0] using hsc 0 ⟨by linarith, hδ⟩

/-- The concrete semigroup, its adjoint, and all their linear estimates at zero disorder.
Only the positive constants are selected by choice. -/
def linearInputsFor_zero (P : Params) (hK : 1 < P.K) :
    LinearInputsFor P 0 (stBranch P hK).r₀ (selfCons_zero_stBranch P hK) (v0Data_zero P hK) := by
  let r := (stBranch P hK).r₀
  let V := v0Data_zero P hK
  have hd := Tq_decay_zero_field P hK
  have hf := Tq_forward_zero_fields P hK
  have ha := Taq_regularity_zero_fields P hK
  have hi := Taq_adj_incr_zero_field P hK
  let γ := hd.choose
  let c := hd.choose_spec.2.choose
  let g := ha.choose
  let A := ha.choose_spec.2.choose
  exact {
    T := fun s ψ => Tq 0 r ψ s
    Tadj := fun s ψ => Taq 0 r ψ s
    T_zero := fun s ψ => Tq_zero 0 r ψ s
    T_add := fun s ψ a b => Tq_add 0 r ψ s a b
    T_incl := fun s t h ψ τ => Tq_incl 0 r ψ h τ
    Tadj_incl := fun s t h ψ τ => Taq_incl 0 r ψ h τ
    T_rot := fun s ψ τ => Tq_rot 0 r ψ s τ
    T_dq := fun s ψ _ ht => Tq_dq_fixed V (selfCons_zero_stBranch P hK) s ψ ht
    p_T := fun s ψ _ u _ ht => pCLM_Tq V s ψ ht u
    dual := fun s ψ _ u h ht => Tq_dual_field 0 r ψ s ht u h
    γL := γ
    γL_pos := hd.choose_spec.1
    CL := c
    CL_pos := hd.choose_spec.2.choose_spec.1
    decay := hd.choose_spec.2.choose_spec.2
    Csm := hf.choose
    Csm_pos := hf.choose_spec.1
    smoothing := hf.choose_spec.2.1
    Ccont := fun _ => hf.choose
    Ccont_pos := fun _ _ _ => hf.choose_spec.1
    cont := hf.choose_spec.2.2
    γadj := g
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
    Tadj_add := fun s ψ a b => Taq_add 0 r ψ s a b
    Tadj_comm_P0adj := fun ψ _ ht => Taq_comm_P0adj V (selfCons_zero_stBranch P hK) 1 ψ ht
    generator := fun s _ ψ _ hu hm => Tq_generator 0 r ψ s hu hm
    generator_adj := fun s _ ψ _ hu hm => Taq_generator 0 r ψ s hu hm }

end Kuramoto.T1
