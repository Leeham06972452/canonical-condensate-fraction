import Mathlib

/-!
# Uniform route coordinate draws

A finite family of nonempty coordinate types carries independent uniform draws.
Projecting to any three distinct coordinates gives the uniform law on their
product. This is the marginal used for the two incident portals and waypoint.
-/

namespace BoseEinstein.GoodSiteRouting

open scoped BigOperators

variable {D : Type*} [Fintype D] {β : D → Type*} [∀ i, Fintype (β i)]

/-- The mass of one sample of independent uniform coordinate draws. -/
noncomputable def routeDrawMass (_ω : (i : D) → β i) : ℝ :=
  ∏ i, (Fintype.card (β i) : ℝ)⁻¹

theorem routeDrawMass_nonneg (ω : (i : D) → β i) : 0 ≤ routeDrawMass ω := by
  exact Finset.prod_nonneg fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _)

variable [DecidableEq D]

theorem routeDrawMass_eq (ω : (i : D) → β i) :
    routeDrawMass ω = (Fintype.card ((i : D) → β i) : ℝ)⁻¹ := by
  classical
  rw [routeDrawMass, Fintype.card_pi, Nat.cast_prod, Finset.prod_inv_distrib]

theorem sum_routeDrawMass [∀ i, Nonempty (β i)] :
    ∑ ω : (i : D) → β i, routeDrawMass ω = 1 := by
  classical
  have h : (Fintype.card ((i : D) → β i) : ℝ) ≠ 0 := by positivity
  simp only [routeDrawMass_eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ h]

private noncomputable def tripleRestrict {a c d : D} (hac : a ≠ c) (had : a ≠ d) (hcd : c ≠ d) :
    ((i : {i : D // i = a ∨ i = c ∨ i = d}) → β i) ≃ β a × (β c × β d) := by
  classical
  refine Equiv.ofBijective (fun ω ↦ (ω ⟨a, Or.inl rfl⟩, ω ⟨c, Or.inr (Or.inl rfl)⟩,
    ω ⟨d, Or.inr (Or.inr rfl)⟩)) ⟨?_, ?_⟩
  · intro x y h
    funext ⟨i, hi⟩
    rcases hi with rfl | rfl | rfl
    · exact congrArg Prod.fst h
    · exact congrArg (fun t ↦ t.2.1) h
    · exact congrArg (fun t ↦ t.2.2) h
  · intro t
    let f (i : {i : D // i = a ∨ i = c ∨ i = d}) : β i :=
      if h : a = i.val then h ▸ t.1 else
        if h' : c = i.val then h' ▸ t.2.1 else
          (i.property.resolve_left (Ne.symm h) |>.resolve_left (Ne.symm h')).symm ▸ t.2.2
    use f
    simp [f, hac, had, hcd]

/-- The marginal of three distinct coordinates is uniform on their product. -/
theorem routeDrawMass_triple [∀ i, Nonempty (β i)] {a c d : D}
    (hac : a ≠ c) (had : a ≠ d) (hcd : c ≠ d) (f : β a × (β c × β d) → ℝ) :
    ∑ ω : (i : D) → β i, routeDrawMass ω * f (ω a, ω c, ω d) =
      ∑ t : β a × (β c × β d), (Fintype.card (β a × (β c × β d)) : ℝ)⁻¹ * f t := by
  classical
  let p : D → Prop := fun i ↦ i = a ∨ i = c ∨ i = d
  let T := β a × (β c × β d)
  let U := (i : {i : D // ¬p i}) → β i
  let e : ((i : D) → β i) ≃ T × U :=
    (Equiv.piEquivPiSubtypeProd p β).trans ((tripleRestrict hac had hcd).prodCongr (Equiv.refl U))
  have hproj (ω : (i : D) → β i) : (e ω).1 = (ω a, ω c, ω d) := rfl
  have hcard : Fintype.card ((i : D) → β i) = Fintype.card T * Fintype.card U := by
    rw [← Fintype.card_prod]
    exact Fintype.card_congr e
  have hU : (Fintype.card U : ℝ) ≠ 0 := by positivity
  simp_rw [routeDrawMass_eq, hcard, Nat.cast_mul, ← hproj]
  rw [e.sum_comp (fun x : T × U ↦ ((Fintype.card T : ℝ) * Fintype.card U)⁻¹ * f x.1),
    Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro t _
  change (∑ _ : U, ((Fintype.card T : ℝ) * Fintype.card U)⁻¹ * f t) =
    (Fintype.card T : ℝ)⁻¹ * f t
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  have hT : (Fintype.card T : ℝ) ≠ 0 := by positivity
  field_simp

/-- Transport the three-coordinate marginal to an equivalent sample type. -/
theorem routeDrawMass_triple_equiv [∀ i, Nonempty (β i)] {a c d : D}
    (hac : a ≠ c) (had : a ≠ d) (hcd : c ≠ d) {T : Type*} [Fintype T]
    (e : β a × (β c × β d) ≃ T) (f : T → ℝ) :
    ∑ ω : (i : D) → β i, routeDrawMass ω * f (e (ω a, ω c, ω d)) =
      ∑ t : T, (Fintype.card T : ℝ)⁻¹ * f t := by
  classical
  rw [routeDrawMass_triple hac had hcd (fun t ↦ f (e t)), Fintype.card_congr e]
  exact e.sum_comp (fun t : T ↦ (Fintype.card T : ℝ)⁻¹ * f t)

end BoseEinstein.GoodSiteRouting
