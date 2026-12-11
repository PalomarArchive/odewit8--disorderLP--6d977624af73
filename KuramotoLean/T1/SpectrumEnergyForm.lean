module

public import KuramotoLean.T1.SpectrumEnergy
public import Mathlib.LinearAlgebra.SesquilinearForm.Basic

/-! # The continuous BGP form and the level-one Dirichlet energy -/

@[expose] public section

noncomputable section

open Real MeasureTheory intervalIntegral

namespace Kuramoto.SpecEnergy

variable {P : Params}

/-- The BGP pairing as a real bilinear form. -/
def formBGPBilin (K r : ℝ) : LinearMap.BilinForm ℝ (Hd P) :=
  LinearMap.mk₂ ℝ (formBGP K r) (formBGP_add_left K r) (formBGP_smul_left K r)
    (formBGP_add_right K r) (formBGP_smul_right K r)

/-- The upper bound on the quadratic form also bounds the mixed pairing. -/
lemma abs_formBGP_le (K r : ℝ) (u v : Hd P) :
    |formBGP K r u v| ≤ (2 * (Zvm (2 * K * r) * exp |2 * K * r|)) * ‖u‖ * ‖v‖ := by
  let C := 2 * (Zvm (2 * K * r) * exp |2 * K * r|)
  have hC : 0 ≤ C := by dsimp [C]; positivity [Zvm_pos (2 * K * r)]
  change |formBGP K r u v| ≤ C * ‖u‖ * ‖v‖
  apply abs_le_of_sq_le_sq _ (by positivity)
  have hcs := (formBGPBilin (P := P) K r).apply_sq_le_of_symm
    (formBGP_nonneg K r) ⟨fun x y => by exact formBGP_comm K r x y⟩ u v
  calc
    formBGP K r u v ^ 2 ≤ formBGP K r u u * formBGP K r v v := hcs
    _ ≤ (C * ‖u‖ ^ 2) * (C * ‖v‖ ^ 2) :=
      mul_le_mul (formBGP_equiv K r u).2 (formBGP_equiv K r v).2
        (formBGP_nonneg K r v) (by positivity)
    _ = _ := by ring

/-- The BGP pairing, bundled for differentiation and density arguments. -/
def formBGPCLM (K r : ℝ) : Hd P →L[ℝ] Hd P →L[ℝ] ℝ :=
  (formBGPBilin K r).mkContinuous₂ _ (abs_formBGP_le K r)

@[simp] lemma formBGPCLM_apply (K r : ℝ) (u v : Hd P) :
    formBGPCLM K r u v = formBGP K r u v := rfl

/-- The Dirichlet form on level-one data. The first argument of the pairing is
included into level minus one, where the image of the generator lives. -/
def Dh (P : Params) (r : ℝ) (v : Hd P) : ℝ :=
  -(2 * π) * formBGP P.K r (inclH P 1 (-1) (by norm_num) v)
    ((T1.Prof.ofSmooth (smoothPer_qvec (P := P) 0 (2 * P.K * r))).Lop_H 0 1 v)

lemma continuous_Dh (P : Params) (r : ℝ) : Continuous (Dh P r) := by
  unfold Dh
  change Continuous (fun v : Hd P => -(2 * π) * formBGPCLM P.K r
    (inclH P 1 (-1) (by norm_num) v)
    ((T1.Prof.ofSmooth (smoothPer_qvec (P := P) 0 (2 * P.K * r))).Lop_H 0 1 v))
  fun_prop

lemma Dh_funH {r : ℝ} (hr : momC P (qv0 P r) = r)
    {u : Idx P.d → ℝ → ℝ} (hu : SmoothPer P u)
    (hmean : ∀ k, ∫ θ in (0 : ℝ)..(2 * π), u k θ = 0) :
    Dh P r (funH P 1 u hu) = Dfun P r u := by
  rw [Dh, funH_incl, formBGP_Lop_H hr hu hmean]
  field_simp

end Kuramoto.SpecEnergy
