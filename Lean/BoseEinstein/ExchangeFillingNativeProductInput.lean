import BoseEinstein.ExchangeFillingNativeInputSobolev
import BoseEinstein.ExchangeFillingGibbsProductCore

/-! A physical and auxiliary product wave in its ordered native species branch. -/

namespace BoseEinstein

open Filter Set MeasureTheory
open scoped BigOperators
noncomputable section

local notation "smoothOrder" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable (b c : Box)

local notation "Labels" => Fin b.particles ⊕ Fin c.particles
local notation "Point" => Torus b.side ⊕ Torus c.side

/-- The native branch with the physical labels on the left and all
auxiliary labels on the right. -/
def exchangeFillingOrderedInputBranch : Set (Labels → Point) :=
  {x | (∀ i : Fin b.particles, exchangeFillingInputPhysicalTag (x (.inl i)) = false) ∧
    ∀ j : Fin c.particles, exchangeFillingInputPhysicalTag (x (.inr j)) = true}

private def exchangeFillingPhysicalConfiguration (x : Labels → Point) : Configuration b :=
  fun i ↦ Sum.elim id (fun _ ↦ 0) (x (.inl i))

private def exchangeFillingAuxiliaryConfiguration (x : Labels → Point) : Configuration c :=
  fun j ↦ Sum.elim (fun _ ↦ 0) id (x (.inr j))

/-- A tensor-product input wave supported on the ordered branch. -/
def exchangeFillingNativeProductValue (f : Configuration b → ℂ) (g : Configuration c → ℂ)
    (x : Labels → Point) : ℂ := by
  classical
  exact if x ∈ exchangeFillingOrderedInputBranch b c then
    f (exchangeFillingPhysicalConfiguration b c x) * g (exchangeFillingAuxiliaryConfiguration b c x) else 0

@[simp] private theorem exchangeFillingInputPhysicalTag_project (o : Torus b.side) (p : Torus c.side)
    (s : Bool) (z : Fin 3 → ℝ) :
    exchangeFillingInputPhysicalTag (exchangeFillingInputProject o p s z) = s := by
  cases s <;> rfl

/-- The ordered branch product has the fixed physical input count. -/
theorem exchangeFillingNativeProductValue_fixedPhysicalNumber
    (f : Configuration b → ℂ) (g : Configuration c → ℂ) (x : Labels → Point)
    (hx : localExchangePhysicalCount (exchangeFillingInputPhysicalTag ∘ x) ≠ b.particles) :
    exchangeFillingNativeProductValue b c f g x = 0 := by
  have hBad : x ∉ exchangeFillingOrderedInputBranch b c := by
    rintro ⟨h₁, h₂⟩
    apply hx
    unfold localExchangePhysicalCount
    rw [Fintype.sum_sum_type]
    simp only [Function.comp_apply, h₁, h₂, Bool.false_eq_true, ite_false, ite_true,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one, mul_zero, add_zero]
  simp [exchangeFillingNativeProductValue, hBad]

private theorem exchangeFillingProduct_projectConfiguration_eq (B : Box) (a : Torus B.side)
    (X : LiftedConfiguration B) :
    (fun i ↦ localExchangeProject B.side a (X i)) =
      projectConfiguration B (fun i ↦ X i + localExchangeLift B.side 0 a) := by
  funext i
  change localExchangeProject B.side a (X i) = localTorusPositionProject B.side
    (X i + localExchangeLift B.side 0 a)
  unfold localExchangeProject
  rw [localTorusPositionProject_add]
  have h := localExchangeProject_lift B.side 0 a
  simpa only [localExchangeProject, add_zero] using congrArg (localTorusPositionProject B.side (X i) + ·) h.symm

/-- A product of actual form-core waves is smooth on the native
periodic branches. Branches with a different species assignment vanish. -/
theorem exchangeFillingNativeProductValue_smooth
    (o : Torus b.side) (p : Torus c.side)
    {v w : Interaction} (f : SmoothTest b v) (g : SmoothTest c w) :
    ExchangeFillingInputSmooth o p (exchangeFillingNativeProductValue b c f.toFun g.toFun) := by
  intro s
  let x (Z : Labels → Fin 3 → ℝ) (i : Labels) := exchangeFillingInputProject o p (s i) (Z i)
  have hGuard (Z : Labels → Fin 3 → ℝ) : x Z ∈ exchangeFillingOrderedInputBranch b c ↔
      (∀ i : Fin b.particles, s (.inl i) = false) ∧ ∀ j : Fin c.particles, s (.inr j) = true := by
    simp only [exchangeFillingOrderedInputBranch, mem_ofPred_eq, x, exchangeFillingInputPhysicalTag_project]
  by_cases hs : (∀ i : Fin b.particles, s (.inl i) = false) ∧ ∀ j : Fin c.particles, s (.inr j) = true
  · have hX (Z : Labels → Fin 3 → ℝ) : exchangeFillingPhysicalConfiguration b c (x Z) =
        projectConfiguration b (fun i ↦ Z (.inl i) + localExchangeLift b.side 0 o) := by
      rw [← exchangeFillingProduct_projectConfiguration_eq]
      funext i
      simp only [exchangeFillingPhysicalConfiguration, x, hs.1 i, exchangeFillingInputProject,
        Sum.elim_inl, id_eq]
    have hY (Z : Labels → Fin 3 → ℝ) : exchangeFillingAuxiliaryConfiguration b c (x Z) =
        projectConfiguration c (fun i ↦ Z (.inr i) + localExchangeLift c.side 0 p) := by
      rw [← exchangeFillingProduct_projectConfiguration_eq]
      funext i
      simp only [exchangeFillingAuxiliaryConfiguration, x, hs.2 i, exchangeFillingInputProject,
        Sum.elim_inr, id_eq]
    have hFun (Z : Labels → Fin 3 → ℝ) : exchangeFillingNativeProductValue b c f.toFun g.toFun (x Z) =
        f.toFun (projectConfiguration b (fun i ↦ Z (.inl i) + localExchangeLift b.side 0 o)) *
          g.toFun (projectConfiguration c (fun i ↦ Z (.inr i) + localExchangeLift c.side 0 p)) := by
      simp only [exchangeFillingNativeProductValue, ite_eq_left ((hGuard Z).2 hs), hX, hY]
    change ContDiff ℝ smoothOrder (fun Z ↦ exchangeFillingNativeProductValue b c f.toFun g.toFun (x Z))
    simp_rw [hFun]
    apply ContDiff.mul
    · exact f.smooth.comp (contDiff_pi.2 fun i ↦
        (contDiff_apply ℝ (Fin 3 → ℝ) (Sum.inl i : Labels)).add contDiff_const)
    · exact g.smooth.comp (contDiff_pi.2 fun j ↦
        (contDiff_apply ℝ (Fin 3 → ℝ) (Sum.inr j : Labels)).add contDiff_const)
  · have hFun : (fun Z ↦ exchangeFillingNativeProductValue b c f.toFun g.toFun (x Z)) =
        fun _ ↦ 0 := by
      funext Z
      exact ite_eq_right (fun h ↦ hs ((hGuard Z).1 h))
    change ContDiff ℝ smoothOrder (fun Z ↦ exchangeFillingNativeProductValue b c f.toFun g.toFun (x Z))
    rw [hFun]
    exact contDiff_const

end
end BoseEinstein
