import BoseEinstein.ExchangeFillingManyChartSymmetricInputGridCount
import BoseEinstein.ExchangeFillingManyChartJointSpectrum

/-! The genuine independent input preserves orthogonality within and across species numbers. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open Filter MeasureTheory Set
open scoped BigOperators ENNReal InnerProductSpace
noncomputable section

open private measurePreserving_inputLabelReindex from BoseEinstein.ExchangeFillingNativeManyChartGibbsCore

variable {C : Type*} [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C]
variable (L M : SideLength) (k : Option C → ℕ) {N : ℕ}

local notation "Labels[" k "]" => Σ s, Fin (k s)
local notation "InPoint" => ExchangeFillingManyChartInputPoint C L M
local notation "ν" => Measure.pi (fun _ : Fin N ↦ inputVolume C L M)

omit [Fintype C] [MeasurableSpace C] [MeasurableSingletonClass C] in
/-- The ordered input assignment has exactly the prescribed population of every species. -/
theorem exchangeSpeciesCount_orderedInputAssignment (E : Labels[k] ≃ Fin N) (s : Option C) :
    exchangeSpeciesCount (orderedInputAssignment k E) s = k s := by
  let e : {a : Fin N // orderedInputAssignment k E a = s} ≃ {a : Labels[k] // a.1 = s} :=
    E.symm.subtypeEquiv (by intro a; rfl)
  let f : {a : Labels[k] // a.1 = s} ≃ Fin (k s) := {
    toFun := fun a ↦ Fin.cast (congrArg k a.property) a.val.2
    invFun := fun j ↦ ⟨⟨s, j⟩, rfl⟩
    left_inv := by
      rintro ⟨⟨t, a⟩, ht⟩
      change t = s at ht
      subst t
      rfl
    right_inv := fun _ ↦ rfl }
  exact (Fintype.card_congr (e.trans f)).trans (Fintype.card_fin _)

set_option maxHeartbeats 1000000 in
omit [MeasurableSpace C] [MeasurableSingletonClass C] in
/-- The actual independent product representative is supported in its
complete input species-number block after symmetrization. -/
theorem symmetricProductInputRepresentative_eq_zero_of_speciesCount_ne (E : Labels[k] ≃ Fin N)
    (u : ∀ s, Jet (inputSpeciesBox L M k s)) (x : Fin N → InPoint)
    (h : (fun s ↦ exchangeSpeciesCount (inputTag L M ∘ x) s) ≠ k) :
    symmetricProductInputRepresentative L M k E u x = 0 := by
  unfold symmetricProductInputRepresentative symmetrizeInputValue
  rw [Finset.sum_eq_zero, mul_zero]
  intro p _
  unfold orderedProductInputRep extendInputSpecies
  apply indicator_of_notMem
  intro hp
  have hTag : (inputTag L M ∘ x) ∘ p = orderedInputAssignment k E :=
    (comp_mem_inputSpeciesBranch_iff L M k E (x ∘ p)).1 hp
  apply h
  funext s
  rw [← congrFun (exchangeSpeciesCount_comp_perm (inputTag L M ∘ x) p) s, hTag]
  exact exchangeSpeciesCount_orderedInputAssignment k E s

private theorem inner_eq_zero_of_disjoint_representatives {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}
    (u w : Lp ℂ 2 μ) (U W : Z → ℂ) (hU : u =ᵐ[μ] U) (hW : w =ᵐ[μ] W)
    (hDisj : ∀ x, U x = 0 ∨ W x = 0) : ⟪u, w⟫_ℂ = 0 := by
  rw [L2.inner_def, ← integral_zero Z ℂ]
  apply integral_congr_ae
  filter_upwards [hU, hW] with x hx hy
  rw [RCLike.inner_apply, hx, hy]
  rcases hDisj x with h | h
  · rw [h, map_zero, mul_zero]
  · rw [h, zero_mul]

omit [MeasurableSpace C] [MeasurableSingletonClass C] in
private theorem symmetricProductInputRepresentative_disjoint {q : Option C → ℕ} (h : k ≠ q)
    (E : Labels[k] ≃ Fin N) (D : Labels[q] ≃ Fin N)
    (u : ∀ s, Jet (inputSpeciesBox L M k s)) (w : ∀ s, Jet (inputSpeciesBox L M q s)) : ∀ x,
    symmetricProductInputRepresentative L M k E u x = 0 ∨ symmetricProductInputRepresentative L M q D w x = 0 := by
  intro x
  by_cases hk : (fun s ↦ exchangeSpeciesCount (inputTag L M ∘ x) s) = k
  · exact Or.inr (symmetricProductInputRepresentative_eq_zero_of_speciesCount_ne L M q D w x
      (fun h' ↦ h (hk.symm.trans h')))
  · exact Or.inl (symmetricProductInputRepresentative_eq_zero_of_speciesCount_ne L M k E u x hk)

omit [MeasurableSingletonClass C] in
/-- Distinct input species occupations are orthogonal at the same total number. -/
theorem inner_symmetricProductJetAt_eq_zero_of_speciesCount_ne {q : Option C → ℕ} (h : k ≠ q)
    (E : Labels[k] ≃ Fin N) (D : Labels[q] ≃ Fin N)
    (u : ∀ s, Jet (inputSpeciesBox L M k s)) (w : ∀ s, Jet (inputSpeciesBox L M q s))
    (U W : Lp ℂ 2 ν) (hU : U =ᵐ[ν] symmetricProductInputRepresentative L M k E u)
    (hW : W =ᵐ[ν] symmetricProductInputRepresentative L M q D w) : ⟪U, W⟫_ℂ = 0 :=
  inner_eq_zero_of_disjoint_representatives U W _ _ hU hW
    (symmetricProductInputRepresentative_disjoint L M k h E D u w)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 220000 in
/-- Within a fixed tuple of occupations, the native bosonic input inner
product is exactly the product of its original sector inner products. -/
theorem inner_symmetricProductJetAt_same_speciesCount (E : Labels[k] ≃ Fin N)
    (u w : ∀ s, Jet (inputSpeciesBox L M k s)) (hw : ∀ s, IsBosonic _ (w s).1) :
    ⟪(symmetricProductJetAt L M k E u).1, (symmetricProductJetAt L M k E w).1⟫_ℂ =
      ∏ s, ⟪(u s).1, (w s).1⟫_ℂ := by
  let η (s : Option C) := (volume : Measure (Configuration (inputSpeciesBox L M k s)))
  calc
    _ = ⟪(orderedProductJetAt L M k E u).1, (orderedProductJetAt L M k E w).1⟫_ℂ :=
      inner_symmetrizeInput_eq (orderedInputAssignment k E) (orderedProductJetAt_supported L M k E u)
        (orderedProductJetAt_supported L M k E w) (waveRelabel_orderedProductJetAt_stabilizer L M k E w hw)
    _ = _ := by
      let g := Lp.compMeasurePreservingₗᵢ ℂ (E := ℂ) (p := 2) _ (measurePreserving_inputLabelReindex L M k E)
      change ⟪g (inputSpeciesExtension L M k (exchangeFillingFiniteTensor η (fun s ↦ (u s).1))),
        g (inputSpeciesExtension L M k (exchangeFillingFiniteTensor η (fun s ↦ (w s).1)))⟫_ℂ = _
      rw [g.inner_map_map, (inputSpeciesExtension L M k).inner_map_map, inner_exchangeFillingFiniteTensor]

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
