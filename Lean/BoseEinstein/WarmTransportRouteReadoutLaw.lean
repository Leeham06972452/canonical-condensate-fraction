import BoseEinstein.WarmTransportPhysicalAtomSupport
import BoseEinstein.DeletionTransportSupportedRouteMixture

/-! A warm path and its realized label assignment determine which fine readout is used. -/

namespace BoseEinstein.GoodSiteRouting

open MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal

noncomputable section

set_option quotPrecheck false

variable {base depth n : ℕ} {x y : ℕ → Child base}
  {E Y : Type*} [MeasurableSpace E] [MeasurableSpace Y]

local notation "Site" => Child (base ^ depth)
local notation "Path" => (periodicGrid (base ^ depth)).Path (ancestor x depth) (ancestor y depth)
local notation "Draw" => WarmRouteOutput base depth x y × (Site → Fin (n + 1))
local notation "valid" => fun (p : Path) (i : Site → Fin (n + 1)) ↦
  Function.Injective (fun j : Fin (p.val.length + 1) ↦ i (p.val.getVert j))

/-- A proposed route can drive the named readout precisely when its ordered
assignment uses distinct retained labels. -/
def warmRouteDrawHasOrderedLabels : Draw → Prop
  | (.rejected, _) => False
  | (.route p, i) => valid p i

/-- If the excluded atoms have zero mass, the accepted draw almost surely
has an ordered assignment that can be sent to the physical fine coordinates. -/
theorem warmRouteDrawHasOrderedLabels_ae
    (μ : Measure E) [SFinite μ] (R : Kernel E Draw) [IsSFiniteKernel R]
    {A : Set (E × Draw)} (hA : MeasurableSet A)
    (hZero : ∀ d, ¬ warmRouteDrawHasOrderedLabels d →
      μ.withDensity (deletionAcceptedRouteAtom R A d) = 0) :
    ∀ᵐ z ∂((μ ⊗ₘ R).restrict A), warmRouteDrawHasOrderedLabels z.2 := by
  rw [restrict_compProd_eq_sum_routeAtoms μ R hA, ae_finsetSum_measure_iff]
  intro d _
  by_cases h : warmRouteDrawHasOrderedLabels d
  · apply (measurableEmbedding_prod_mk_right d).ae_map_iff.mpr
    exact Filter.Eventually.of_forall fun _ ↦ h
  · simp [hZero d h]

/-- Choose the fine readout indexed by the actual discrete draw. -/
def warmRouteDrawReadoutOn (K : ∀ (p : Path) (i : Site → Fin (n + 1)), valid p i → Kernel E Y) :
    ∀ d : Draw, warmRouteDrawHasOrderedLabels d → Kernel E Y
  | (.rejected, _), h => False.elim h
  | (.route p, i), h => K p i h

instance isMarkovKernel_warmRouteDrawReadoutOn
    (K : ∀ (p : Path) (i : Site → Fin (n + 1)), valid p i → Kernel E Y)
    [hK : ∀ p i h, IsMarkovKernel (K p i h)] (d : Draw) (h : warmRouteDrawHasOrderedLabels d) :
    IsMarkovKernel (warmRouteDrawReadoutOn K d h) := by
  obtain ⟨r | p, i⟩ := d
  · exact False.elim h
  · exact hK p i h

def warmRouteDrawReadout (K : ∀ (p : Path) (i : Site → Fin (n + 1)), valid p i → Kernel E Y)
    (fallback : Kernel E Y) : Kernel (E × Draw) Y :=
  deletionRouteKernel (deletionSupportedRouteReadout warmRouteDrawHasOrderedLabels (warmRouteDrawReadoutOn K) fallback)

instance isMarkovKernel_warmRouteDrawReadout
    (K : ∀ (p : Path) (i : Site → Fin (n + 1)), valid p i → Kernel E Y)
    [∀ p i h, IsMarkovKernel (K p i h)] (fallback : Kernel E Y) [IsMarkovKernel fallback] :
    IsMarkovKernel (warmRouteDrawReadout K fallback) := by
  unfold warmRouteDrawReadout
  infer_instance

/-- Compare the path-dependent readouts under the accepted joint draw.
Each assumption concerns one original path and its ordered label assignment. -/
theorem warmRouteDrawReadout_totalVariation_le
    (μ : Measure E) [IsFiniteMeasure μ] (R : Kernel E Draw) [IsMarkovKernel R]
    {A : Set (E × Draw)} (hA : MeasurableSet A)
    (K L : ∀ (p : Path) (i : Site → Fin (n + 1)), valid p i → Kernel E Y)
    [∀ p i h, IsMarkovKernel (K p i h)] [∀ p i h, IsMarkovKernel (L p i h)]
    (fallback : Kernel E Y) [IsMarkovKernel fallback] (ε : ℝ≥0∞)
    (hε : ∀ (p : Path) (i : Site → Fin (n + 1)) (h : valid p i),
      let ξ := μ.withDensity (deletionAcceptedRouteAtom R A (WarmRouteOutput.route p, i))
      ((K p i h ∘ₘ ξ).toSignedMeasure - (L p i h ∘ₘ ξ).toSignedMeasure).totalVariation univ ≤ ε * ξ univ) :
    let P := (μ ⊗ₘ R).restrict A
    ((warmRouteDrawReadout K fallback ∘ₘ P).toSignedMeasure -
      (warmRouteDrawReadout L fallback ∘ₘ P).toSignedMeasure).totalVariation univ ≤ ε * P univ := by
  intro P
  exact deletionSupportedRouteReadout_totalVariation_le μ R hA warmRouteDrawHasOrderedLabels
    (warmRouteDrawReadoutOn K) (warmRouteDrawReadoutOn L) fallback ε (by
      rintro ⟨_ | p, i⟩ h
      · exact False.elim h
      · exact hε p i h)

end
end BoseEinstein.GoodSiteRouting
