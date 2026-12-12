import BoseEinstein.ExchangeFillingManyChartOccupationKinetic
import BoseEinstein.ExchangeFillingNativeManyChartGibbsSmooth
import BoseEinstein.ExchangeFillingNativeManyChartCanonicalKinetic
import BoseEinstein.ExchangeFillingNativeManyChartLowerOccupations

/-! The actual canonical smooth product cores supply both outgoing kinetic graphs. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open Set MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

variable {C : Type} [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C]
variable {L M : SideLength} (F : ExchangeFillingNativeChartFamily C L M) {m : ℕ}
variable (k : Option C → ℕ)
local notation "I" => Fin (m + 1)
local notation "Labels" => Σ s, Fin (k s)
local notation "B" => inputSpeciesBox L M k
local notation "Point" => ExchangeFillingManyChartPoint C L M
local notation "InPoint" => ExchangeFillingManyChartInputPoint C L M
local notation "ν" => Measure.pi (fun _ : I ↦ inputVolume C L M)
local notation "μ" => Measure.pi (fun _ : I ↦ pointVolume C L M)

omit [MeasurableSpace C] [MeasurableSingletonClass C] in
/-- Each actual upper exchange of a normalized smooth product lies in the
branchwise smooth, permutation-invariant core. -/
theorem upperJointValue_mem_manyChartSmoothBosonicCore
    (E : Labels ≃ I) {K r : ℝ} (hK : 0 < K) (hF : F.IsCanonicalUpper K)
    (hr : 0 < r) (hrL : 6 * r < L.val) (hrM : 6 * r < M.val)
    {v : Option C → Interaction} (f : ∀ s, SmoothTest (B s) (v s)) :
    F.jointValue (F.upperScreenAngle K r) (symmetricProductValueAt L M k E f) ∈ manyChartSmoothBosonicCore :=
  ⟨F.outputBranchSmooth_jointValue _ (F.inputBranchSmooth_upperScreenAngle hK hF hr hrL hrM) _
      (inputBranchSmooth_symmetricProductValueAt k E f),
    F.jointValue_relabel _ (F.upperScreenAngle_relabel K r) _
      (symmetricProductValueAt_symmetric L M k E f)⟩

omit [MeasurableSpace C] [MeasurableSingletonClass C] in
/-- The actual lower exchange satisfies the same smooth symmetric core condition. -/
theorem lowerJointValue_mem_manyChartSmoothBosonicCore
    (E : Labels ≃ I) {H K r : ℝ} (hK : 0 < K) (hF : F.IsCanonicalLower H K)
    (hr : 0 < r) (hrL : 6 * r < L.val)
    {v : Option C → Interaction} (f : ∀ s, SmoothTest (B s) (v s)) :
    F.jointValue (F.lowerScreenAngle H K r) (symmetricProductValueAt L M k E f) ∈ manyChartSmoothBosonicCore :=
  ⟨F.outputBranchSmooth_jointValue _ (F.inputBranchSmooth_lowerScreenAngle hK hF hr hrL) _
      (inputBranchSmooth_symmetricProductValueAt k E f),
    F.jointValue_relabel _ (F.lowerScreenAngle_relabel H K r) _
      (symmetricProductValueAt_symmetric L M k E f)⟩

/-- The positive-particle upper output of the actual product form state has a
native derivative graph with exactly the original kinetic and screening cost. -/
theorem exists_upperSymmetricProduct_smoothCore_kinetic
    (E : Labels ≃ I) {K r : ℝ} (hK : 0 < K) (hF : F.IsCanonicalUpper K)
    (hr : 0 < r) (hrL : 6 * r < L.val) (hrM : 6 * r < M.val)
    {v : Option C → Interaction} (u : ∀ s, Jet (B s)) (hu : ∀ s, u s ∈ formDomain (B s) (v s))
    (hNorm : ∀ s, ‖(u s).1‖ = 1) :
    let θ := F.upperScreenAngle K r (ι := I)
    ∃ e : I × Fin 3 → Lp ℂ 2 μ,
      (F.jointIsometry θ (F.measurable_upperScreenAngle K r) (F.upperScreenAngle_physical_zero K r)
        (symmetricProductJetAt L M k E u).1, e) ∈ closure (outputDirectionalJets manyChartSmoothBosonicCore) ∧
      (∑ q, ‖e q‖ ^ 2) = (∑ s, ∑ q : Direction (B s), ‖(u s).2 q‖ ^ 2) +
        ∑ q, ∫ x, (F.kineticWeight θ q x).toReal * ‖(symmetricProductJetAt L M k E u).1 x‖ ^ 2 ∂ν :=
  F.exists_upperSymmetricProduct_totalOutputKinetic k E hK hF hr hrL hrM u hu hNorm _
    (F.upperJointValue_mem_manyChartSmoothBosonicCore k E hK hF hr hrL hrM)

/-- The lower output lies in the same graph, now with its actual lower screening and angle cost. -/
theorem exists_lowerSymmetricProduct_smoothCore_kinetic
    (E : Labels ≃ I) {H K r : ℝ} (hK : 0 < K) (hF : F.IsCanonicalLower H K)
    (hr : 0 < r) (hrL : 6 * r < L.val)
    {v : Option C → Interaction} (u : ∀ s, Jet (B s)) (hu : ∀ s, u s ∈ formDomain (B s) (v s))
    (hNorm : ∀ s, ‖(u s).1‖ = 1) :
    let θ := F.lowerScreenAngle H K r (ι := I)
    ∃ e : I × Fin 3 → Lp ℂ 2 μ,
      (F.jointIsometry θ (F.measurable_lowerScreenAngle H K r) (F.lowerScreenAngle_physical_zero H K r)
        (symmetricProductJetAt L M k E u).1, e) ∈ closure (outputDirectionalJets manyChartSmoothBosonicCore) ∧
      (∑ q, ‖e q‖ ^ 2) = (∑ s, ∑ q : Direction (B s), ‖(u s).2 q‖ ^ 2) +
        ∑ q, ∫ x, (F.kineticWeight θ q x).toReal * ‖(symmetricProductJetAt L M k E u).1 x‖ ^ 2 ∂ν :=
  F.exists_lowerSymmetricProduct_totalOutputKinetic k E hK hF hr hrL u hu hNorm _
    (F.lowerJointValue_mem_manyChartSmoothBosonicCore k E hK hF hr hrL)

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
