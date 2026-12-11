module

public import KuramotoLean.T1.SemigroupHd

/-!
# The semigroups `T`, `Tadj` of `LinearInputs` (T1-3): group (a)

`Tq δ r ψ s = e^{t L_ψ}` and `Taq δ r ψ s = e^{t L*_ψ}` on level `s`, constructed as Dyson-Duhamel
series around the heat semigroup with the first-order parts `Bop`, `Badj` of the rotated profile
`profRot δ r ψ`.
-/

@[expose] public section

noncomputable section

namespace Kuramoto
namespace T1

open Real Set Filter Topology

variable {P : Params}

/-- `T s ψ`: the semigroup `e^{tL_ψ}` on level `s`. -/
def Tq (δ r ψ s : ℝ) : ℝ → Hd P →L[ℝ] Hd P :=
  (semi P ((profRot (P := P) δ r ψ).Bop δ s)).Tmap

/-- `Tadj s ψ`: the semigroup `e^{tL*_ψ}` on level `s`. -/
def Taq (δ r ψ s : ℝ) : ℝ → Hd P →L[ℝ] Hd P :=
  (semi P ((profRot (P := P) δ r ψ).Badj δ s)).Tmap

theorem Tq_zero (δ r ψ s : ℝ) : Tq (P := P) δ r ψ s 0 = ContinuousLinearMap.id ℝ (Hd P) :=
  Volt.Data.Tmap_zero _

theorem Taq_zero (δ r ψ s : ℝ) : Taq (P := P) δ r ψ s 0 = ContinuousLinearMap.id ℝ (Hd P) :=
  Volt.Data.Tmap_zero _

theorem Tq_add (δ r ψ s t t' : ℝ) (ht : 0 ≤ t) (ht' : 0 ≤ t') :
    Tq (P := P) δ r ψ s (t + t') = (Tq δ r ψ s t).comp (Tq δ r ψ s t') :=
  Volt.Data.Tmap_add _ ht ht'

theorem Taq_add (δ r ψ s t t' : ℝ) (ht : 0 ≤ t) (ht' : 0 ≤ t') :
    Taq (P := P) δ r ψ s (t + t') = (Taq δ r ψ s t).comp (Taq δ r ψ s t') :=
  Volt.Data.Tmap_add _ ht ht'

theorem Tq_cont (δ r ψ s : ℝ) (u : Hd P) : ContinuousOn (fun τ => Tq δ r ψ s τ u) (Ici 0) :=
  Volt.Data.Tmap_cont _ u

theorem Taq_cont (δ r ψ s : ℝ) (u : Hd P) : ContinuousOn (fun τ => Taq δ r ψ s τ u) (Ici 0) :=
  Volt.Data.Tmap_cont _ u

/-- Bound `‖T(t)‖ ≤ 2 e^{ωt}`. -/
theorem Tq_norm (δ r ψ s : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ‖Tq (P := P) δ r ψ s t‖ ≤ 2 * Real.exp ((semi P ((profRot (P := P) δ r ψ).Bop δ s)).lam * t) :=
  Volt.Data.Tmap_norm _ ht

theorem Taq_norm (δ r ψ s : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ‖Taq (P := P) δ r ψ s t‖ ≤ 2 * Real.exp ((semi P ((profRot (P := P) δ r ψ).Badj δ s)).lam * t) :=
  Volt.Data.Tmap_norm _ ht

lemma Tmap_of_nonpos (D : Volt.Data (Hd P)) {τ : ℝ} (hτ : τ ≤ 0) : D.Tmap τ = D.Tmap 0 := by
  ext x : 1
  simp [Volt.Data.Tmap, Volt.Data.Tl, max_eq_right hτ]

/-- `T_incl`: the semigroups at different levels agree on common data. -/
theorem Tq_incl (δ r ψ : ℝ) {s t : ℝ} (h : t ≤ s) (τ : ℝ) :
    ((inclH P s t h).restrictScalars ℝ).comp (Tq δ r ψ s τ) =
      (Tq δ r ψ t τ).comp ((inclH P s t h).restrictScalars ℝ) := by
  ext x : 1
  rcases le_or_gt 0 τ with hτ | hτ
  · exact semi_intertwine _ _ ((inclH P s t h).restrictScalars ℝ) _
      (fun u k n => inclH_apply h u k n)
      (by ext u : 1; exact (Prof.Bop_incl _ δ h u).symm) hτ x
  · have e1 : Tq (P := P) δ r ψ s τ = Tq δ r ψ s 0 := Tmap_of_nonpos _ hτ.le
    have e2 : Tq (P := P) δ r ψ t τ = Tq δ r ψ t 0 := Tmap_of_nonpos _ hτ.le
    simp [e1, e2, Tq_zero]

theorem Taq_incl (δ r ψ : ℝ) {s t : ℝ} (h : t ≤ s) (τ : ℝ) :
    ((inclH P s t h).restrictScalars ℝ).comp (Taq δ r ψ s τ) =
      (Taq δ r ψ t τ).comp ((inclH P s t h).restrictScalars ℝ) := by
  ext x : 1
  rcases le_or_gt 0 τ with hτ | hτ
  · exact semi_intertwine _ _ ((inclH P s t h).restrictScalars ℝ) _
      (fun u k n => inclH_apply h u k n)
      (by ext u : 1; exact (Prof.Badj_incl _ δ h u).symm) hτ x
  · have e1 : Taq (P := P) δ r ψ s τ = Taq δ r ψ s 0 := Tmap_of_nonpos _ hτ.le
    have e2 : Taq (P := P) δ r ψ t τ = Taq δ r ψ t 0 := Tmap_of_nonpos _ hτ.le
    simp [e1, e2, Taq_zero]

end T1
end Kuramoto
