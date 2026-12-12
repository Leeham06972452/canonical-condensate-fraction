import BoseEinstein.ExchangeFillingManyChartSymmetricInputGridCount
import BoseEinstein.LocalPhysicalPairComparison

/-! The actual many-chart Gibbs product retains the strict Dirichlet support of the physical input. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open Filter MeasureTheory Set
open scoped Classical ENNReal BigOperators

open private measurePreserving_inputLabelReindex mem_range_insertSpecies_iff
  from BoseEinstein.ExchangeFillingNativeManyChartGibbsCore
open private notMem_hardSphereDomain_of_torusDistance_le from BoseEinstein.LocalPhysicalPairComparison

noncomputable section

variable {C : Type*} [Fintype C] [MeasurableSpace C] [MeasurableSingletonClass C]
variable (L M : SideLength) (k : Option C → ℕ) {N : ℕ}

local notation "X" => ExchangeFillingManyChartInputPoint C L M
local notation "Labels" => Σ s, Fin (k s)
local notation "Config" => InputSpeciesConfigurations L M k
local notation "B" => inputSpeciesBox L M k
local notation "μ" => Measure.pi (fun _ : Fin N ↦ inputVolume C L M)
local notation "η" => Measure.pi (fun _ : Labels ↦ inputVolume C L M)

set_option maxHeartbeats 1800000 in
private theorem orderedProductInputRep_ae_strictPhysicalHardCore (E : Labels ≃ Fin N) (u : ∀ s, Jet (B s))
    (a : SideLength) (hu : u none ∈ formDomain (B none) (.hardSphere a)) :
    ∀ᵐ z ∂μ, orderedProductInputRep L M k E u z = 0 ∨ ∀ i j : Fin N, i ≠ j →
      ∀ x y : Torus L, z i = .inl x → z j = .inl y → a.val < torusDistance L x y := by
  obtain ⟨ψ, hψ⟩ := formDomain_supported_hardSphere (B none) a (u none) hu
  have hψZero := (mem_hardSphereSubmodule (B none) a.val ψ.val).1 ψ.property
  have hp := (Measure.quasiMeasurePreserving_eval
    (fun s : Option C ↦ (volume : Measure (Configuration (B s)))) none).ae hψZero
  have h := (measurePreserving_projectInputSpecies L M k).quasiMeasurePreserving.ae hp
  have h' := (ae_restrict_iff' (measurableSet_inputSpeciesBranch L M k)).mp h
  have hLift := (measurePreserving_inputLabelReindex L M k E).quasiMeasurePreserving.ae h'
  filter_upwards [hLift] with z hz
  by_cases hB : z ∘ E ∈ inputSpeciesBranch L M k
  · let x := projectInputSpecies L M k (z ∘ E)
    by_cases hCore : x none ∈ hardSphereDomain (B none) a.val
    · right
      intro i j hij y w hi hj
      have hi0 : (E.symm i).1 = none := by
        have hCore := (mem_range_insertSpecies_iff L M (E.symm i).1 _).mp (hB (E.symm i) (mem_univ _))
        simpa only [Function.comp_apply, E.apply_symm_apply, hi, inputTag] using hCore.symm
      have hj0 : (E.symm j).1 = none := by
        have hCore := (mem_range_insertSpecies_iff L M (E.symm j).1 _).mp (hB (E.symm j) (mem_univ _))
        simpa only [Function.comp_apply, E.apply_symm_apply, hj, inputTag] using hCore.symm
      let i' : Fin (k none) := Fin.cast (congrArg k hi0) (E.symm i).2
      let j' : Fin (k none) := Fin.cast (congrArg k hj0) (E.symm j).2
      have hCast (t : Labels) (ht : t.1 = none) : (⟨none, Fin.cast (congrArg k ht) t.2⟩ : Labels) = t := by
        rcases t with ⟨s, l⟩
        change s = none at ht
        subst s
        rfl
      have hEi : E ⟨none, i'⟩ = i := by
        exact E.eq_symm_apply.mp (hCast (E.symm i) hi0)
      have hEj : E ⟨none, j'⟩ = j := by
        exact E.eq_symm_apply.mp (hCast (E.symm j) hj0)
      have hij' : i' ≠ j' := fun hEq ↦ hij (hEi.symm.trans ((congrArg (fun l ↦ E ⟨none, l⟩) hEq).trans hEj))
      have hy : x none i' = y := by simp only [x, projectInputSpecies, Function.comp_apply, hEi, hi, readSpecies]; rfl
      have hw : x none j' = w := by simp only [x, projectInputSpecies, Function.comp_apply, hEj, hj, readSpecies]; rfl
      by_contra! hClose
      apply notMem_hardSphereDomain_of_torusDistance_le (B none) hij' _ hCore
      rw [hy, hw]
      exact hClose
    · left
      have hZ := hz hB hCore
      rw [orderedProductInputRep, extendInputSpecies, indicator_of_mem hB]
      change (∏ s, (u s).1 (x s)) = 0
      exact Finset.prod_eq_zero (Finset.mem_univ none) (by rw [← hψ]; exact hZ)
  · exact Or.inl (indicator_of_notMem hB _)

/-- The physical hard-core constraint of the original sector is preserved by
the true independent product and the normalized bosonic many-chart input. -/
theorem symmetricProductInputRepresentative_ae_strictPhysicalHardCore
    (E : Labels ≃ Fin N) (u : ∀ s, Jet (B s)) (a : SideLength)
    (hu : u none ∈ formDomain (B none) (.hardSphere a)) :
    ∀ᵐ z ∂μ, symmetricProductInputRepresentative L M k E u z = 0 ∨ ∀ i j : Fin N, i ≠ j →
      ∀ x y : Torus L, z i = .inl x → z j = .inl y → a.val < torusDistance L x y := by
  have h := orderedProductInputRep_ae_strictPhysicalHardCore L M k E u a hu
  have hAll (σ : Equiv.Perm (Fin N)) : ∀ᵐ z ∂μ,
      orderedProductInputRep L M k E u (z ∘ σ) = 0 ∨ ∀ i j : Fin N, i ≠ j →
      ∀ x y : Torus L, (z ∘ σ) i = .inl x → (z ∘ σ) j = .inl y → a.val < torusDistance L x y :=
    ((measurePreserving_piCongrLeft (fun _ : Fin N ↦ inputVolume C L M) σ).symm _).quasiMeasurePreserving.ae h
  filter_upwards [ae_all_iff.mpr hAll] with z hz
  by_cases hCore : ∀ i j : Fin N, i ≠ j → ∀ x y : Torus L, z i = .inl x → z j = .inl y → a.val < torusDistance L x y
  · exact Or.inr hCore
  · left
    unfold symmetricProductInputRepresentative symmetrizeInputValue
    rw [Finset.sum_eq_zero (fun σ _ ↦ (hz σ).resolve_right (fun hσ ↦ hCore fun i j hij x y hi hj ↦
      hσ (σ.symm i) (σ.symm j) (σ.symm.injective.ne hij) x y (by simpa using hi) (by simpa using hj))), mul_zero]

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
