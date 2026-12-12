import BoseEinstein.ExchangeFillingManyChartCanonicalSmoothCore
import BoseEinstein.ExchangeFillingManyChartHardSphereInputMargin
import BoseEinstein.ExchangeFillingManyChartSmoothSupport
import BoseEinstein.ExchangeFillingManyChartMixedArmKinetic
import BoseEinstein.ExchangeFillingNativeManyChartUpperPhysicalCore

/-! The actual canonical upper exchange preserves the physical hard-sphere smooth core. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open Filter Set MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

variable {C : Type} [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C]
variable {L M : SideLength} (F : ExchangeFillingNativeChartFamily C L M) {m : ℕ}
variable (k : Option C → ℕ)
local notation "I" => Fin (m + 1)
local notation "Labels" => Σ s, Fin (k s)
local notation "B" => inputSpeciesBox L M k
local notation "ν" => Measure.pi (fun _ : I ↦ inputVolume C L M)
local notation "μ" => Measure.pi (fun _ : I ↦ pointVolume C L M)
local notation "V[" a "," v "]" => (Option.elim' (Interaction.hardSphere a) v)

set_option maxHeartbeats 1250000 in
/-- Each actual smooth upper exchange of a hard-sphere input test belongs to
the original hard-sphere outgoing core, with all other arms periodic. -/
theorem upperJointValue_mem_manyChartHardSphereBosonicCore
    (E : Labels ≃ I) {K r : ℝ} (hK : 0 < K) (hF : F.IsCanonicalUpper K)
    (hr : 0 < r) (hrL : 6 * r < L.val) (hrM : 6 * r < M.val) (hRange : 3 * r ≤ K / 4)
    {a : SideLength} (ha : a.val < 2 * r) {v : C → Interaction}
    (f : ∀ s, SmoothTest (B s) (V[a,v] s)) :
    F.jointValue (F.upperScreenAngle K r) (symmetricProductValueAt L M k E f) ∈ manyChartHardSphereBosonicCore a := by
  let U := symmetricProductValueAt L M k E f
  have h := F.upperJointValue_mem_manyChartSmoothBosonicCore k E hK hF hr hrL hrM f
  obtain ⟨d, hda, hrd, hMargin⟩ := (f none).exists_hardSphere_support_margin ha
  have hOutput := F.ae_upperJoint_physicalStrictCore hK hr hF hRange hrd U
    (measurable_symmetricProductValueAt L M k E f)
    (Eventually.of_forall (symmetricProductValueAt_strictPhysicalClearance k E f hMargin))
  exact ⟨h, fun t y ↦ tsupport_physicalGroupedArmValue_hardSphere t h.1 hda hOutput y⟩

/-- The real hard-sphere canonical simultaneous output has a single true
mixed form graph controlling its Dirichlet and all periodic arm energies. -/
theorem exists_upperSymmetricProduct_hardSphereCore_kinetic
    (E : Labels ≃ I) {K r : ℝ} (hK : 0 < K) (hF : F.IsCanonicalUpper K)
    (hr : 0 < r) (hrL : 6 * r < L.val) (hrM : 6 * r < M.val) (hRange : 3 * r ≤ K / 4)
    {a : SideLength} (ha : a.val < 2 * r) {v : C → Interaction}
    (u : ∀ s, Jet (B s)) (hu : ∀ s, u s ∈ formDomain (B s) (V[a,v] s))
    (hNorm : ∀ s, ‖(u s).1‖ = 1) :
    let θ := F.upperScreenAngle K r (ι := I)
    ∃ e : I × Fin 3 → Lp ℂ 2 μ,
      (F.jointIsometry θ (F.measurable_upperScreenAngle K r) (F.upperScreenAngle_physical_zero K r)
        (symmetricProductJetAt L M k E u).1, e) ∈ closure (outputDirectionalJets (manyChartHardSphereBosonicCore a)) ∧
      (∑ q, ‖e q‖ ^ 2) = (∑ s, ∑ q : Direction (B s), ‖(u s).2 q‖ ^ 2) +
        ∑ q, ∫ x, (F.kineticWeight θ q x).toReal * ‖(symmetricProductJetAt L M k E u).1 x‖ ^ 2 ∂ν :=
  F.exists_upperSymmetricProduct_totalOutputKinetic k E hK hF hr hrL hrM u hu hNorm _
    (F.upperJointValue_mem_manyChartHardSphereBosonicCore k E hK hF hr hrL hrM hRange ha)

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
