import BoseEinstein.ExchangeCoarseTranslatedMultiple
import BoseEinstein.SparseFieldBoundedQuarterAuxiliaryCaps
import BoseEinstein.SparseFieldHardSphereQuarterCoarseMass

/-! Standard-grid native comparison witnesses in the microscopic-count interface. -/
namespace BoseEinstein

open MeasureTheory Set GoodSiteRouting
open scoped Classical

noncomputable section

private theorem exchangeCoarseTranslatedRegion_zero (L : SideLength) (Q : Set (Torus L)) :
    exchangeCoarseTranslatedRegion L 0 Q = Q := by
  ext x
  simp only [exchangeCoarseTranslatedRegion, mem_preimage, sub_zero]

/-- The native hard-sphere plateau and energy budget at the prescribed
microscopic width is the standard-grid translated-family input. -/
theorem HardSphereCoarseComparisonAuxiliary.at_standardGrid
    {b : Box} {a : SideLength} {U : SectorSpectralTrial b (.hardSphere a)}
    {H : SideLength} {β K nominal D E u : ℝ} {m : ℕ} {hu : 0 < u}
    (h : HardSphereCoarseComparisonAuxiliary U H β K nominal D E m hu)
    (hn : 0 < exchangeCoarseMeshSubdivision b.side m nominal) (s : Finset (Child m)) (hs : s.Nonempty) :
    ExchangeCoarseTranslatedAuxiliary b.side H U.exchangePositionMeasure (.bounded (hardSphereAuxiliaryComparison hu))
      K E β u nominal D 0 s hn := by
  simpa only [ExchangeCoarseTranslatedAuxiliary, exchangeCoarseTranslatedRegion_zero] using h hn s hs

/-- The same standard-grid adapter for the bounded native comparison. -/
theorem BoundedQuarterCoarseAuxiliary.at_standardGrid
    {b : Box} {a : BoundedRepulsion} {U : SectorSpectralTrial b (.bounded a)}
    {H : SideLength} {β K nominal D E u : ℝ} {m : ℕ}
    (h : BoundedQuarterCoarseAuxiliary U H β K nominal D E m u)
    (hn : 0 < exchangeCoarseMeshSubdivision b.side m nominal) (s : Finset (Child m)) (hs : s.Nonempty) :
    ExchangeCoarseTranslatedAuxiliary b.side H U.exchangePositionMeasure (.bounded a)
      K E β u nominal D 0 s hn := by
  simpa only [ExchangeCoarseTranslatedAuxiliary, exchangeCoarseTranslatedRegion_zero] using h hn s hs

end
end BoseEinstein
