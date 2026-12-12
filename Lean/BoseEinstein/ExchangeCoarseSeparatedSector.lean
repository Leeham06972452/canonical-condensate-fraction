import BoseEinstein.ExchangeCoarseColoredAuxiliary
import BoseEinstein.ExchangeNativeCoarseFields

/-! # Sector auxiliary budgets from separated physical exchange charts -/

namespace BoseEinstein

open MeasureTheory Set GoodSiteRouting OAI.HardSphere
open scoped Classical

noncomputable section

variable {b : Box} {v w : Interaction} (U : SectorSpectralTrial b v)
  (H : SideLength) (β K l₀ D E : ℝ) (m : ℕ) (u : ℝ)

local notation "d" => torusMeshWidth b.side m
local notation "n" => exchangeCoarseMeshSubdivision b.side m l₀
local notation "l" => torusMeshWidth b.side (m * n)
local notation "corner" => fun _ : Fin 3 ↦ (H.val - d) / 2
local notation "count" => fun V : FockSpectralTrial H w ↦
  FockSpectralTrial.localGridMultipleCountMean V corner l (localSubdivisionFinset n)
local notation "expense" => fun V : FockSpectralTrial H w ↦
  FockSpectralTrial.localGridPairEnergyMean V corner l (localSubdivisionFinset n) +
    FockSpectralTrial.massiveReferenceDefect V β u
local notation "positions" => U.exchangePositionMeasure

/-- The exact sector test on one separated family, with its physical
plateau count and summed comparison energies. -/
def SectorSpectralTrial.separatedCoarseAuxiliaryBudget : Prop :=
  ∀ (hn : 0 < n) (cells : Finset (Child m)), cells.Nonempty →
    (∀ i ∈ cells, ∀ j ∈ cells, i ≠ j →
      Disjoint (exchangeCoarseAuxiliaryBox b.side i K) (exchangeCoarseAuxiliaryBox b.side j K)) →
    ∃ aux : Child m → FockSpectralTrial H w,
      (∀ i ∈ cells, Summable (aux i).weightedSectorEnergy) ∧
      (∑ i ∈ exchangeCoarseMeshRefinement hn cells,
        ∫ X, (localMultipleCount (torusMeshCell b.side i) X : ℝ) ∂positions) =
        ∑ i ∈ cells, count (aux i) ∧
      (∑ i ∈ cells, expense (aux i)) ≤
        D * (E + (cells.card : ℝ) * K + u * ∫ X,
          (localNumber (exchangeCoarseMeshEnlarged b.side cells K) X : ℝ) ∂positions)

local notation "colorBound" => ((27 ^ 3 * (27 ^ 3 - 1) + 1 : ℕ) : ℝ)

/-- The auxiliary trials extend to arbitrary cell families with the
fixed periodic coloring factor. -/
theorem SectorSpectralTrial.coarseAuxiliaryBudget_of_separated
    [NeZero m] (hu : 0 ≤ u) (hK : 0 ≤ K) (hWidth : K ≤ d)
    (hE : 0 ≤ E) (hD : 0 ≤ D) (h : U.separatedCoarseAuxiliaryBudget (w := w) H β K l₀ D E m u)
    (hn : 0 < n) (cells : Finset (Child m)) (hCells : cells.Nonempty) :
    ∃ aux : Child m → FockSpectralTrial H w,
      (∀ i ∈ cells, Summable (aux i).weightedSectorEnergy) ∧
      (∑ i ∈ exchangeCoarseMeshRefinement hn cells,
        ∫ X, (localMultipleCount (torusMeshCell b.side i) X : ℝ) ∂positions) =
        ∑ i ∈ cells, count (aux i) ∧
      (∑ i ∈ cells, expense (aux i)) ≤
        (colorBound * D) * (E + (cells.card : ℝ) * K + u * ∫ X,
          (localNumber (exchangeCoarseMeshEnlarged b.side cells K) X : ℝ) ∂positions) := by
  exact exists_exchangeCoarseMesh_auxiliary_of_separated positions hn
    (fun _ ↦ count) (fun _ ↦ expense) hu hK hWidth hE hD cells hCells
    (fun group _ ↦ h hn group)

theorem HardSphereCoarseComparisonAuxiliary.of_separated
    {a : SideLength} (s : SectorSpectralTrial b (.hardSphere a)) [NeZero m] (hu : 0 < u)
    (hK : 0 ≤ K) (hWidth : K ≤ d) (hE : 0 ≤ E) (hD : 0 ≤ D)
    (h : s.separatedCoarseAuxiliaryBudget (w := .bounded (hardSphereAuxiliaryComparison hu)) H β K l₀ D E m u) :
    HardSphereCoarseComparisonAuxiliary s H β K l₀ (colorBound * D) E m hu :=
  s.coarseAuxiliaryBudget_of_separated H β K l₀ D E m u hu.le hK hWidth hE hD h

theorem BoundedQuarterCoarseAuxiliary.of_separated
    {a : BoundedRepulsion} (s : SectorSpectralTrial b (.bounded a)) [NeZero m] (hu : 0 ≤ u)
    (hK : 0 ≤ K) (hWidth : K ≤ d) (hE : 0 ≤ E) (hD : 0 ≤ D)
    (h : s.separatedCoarseAuxiliaryBudget (w := .bounded a) H β K l₀ D E m u) :
    BoundedQuarterCoarseAuxiliary s H β K l₀ (colorBound * D) E m u :=
  s.coarseAuxiliaryBudget_of_separated H β K l₀ D E m u hu hK hWidth hE hD h

/-- The occupied canonical sectors admit the exact exchange witnesses
on each separated family of a physical healing mesh. -/
def CanonicalSeparatedCoarseExchangeAuxiliary (D l₀ : ℝ) (b : Box) (v : Interaction)
    (T : Temperature) (K μ : ℝ) (hK : 1 ≤ K) : Prop :=
  let H := coldExchangeAuxiliarySide K (zero_lt_one.trans_le hK)
  let β := T.val⁻¹ / rescaledKineticCoefficient
  ∀ m : ℕ, 0 < m → K ≤ torusMeshWidth b.side m → torusMeshWidth b.side m ≤ 2 * K →
    match v with
    | .hardSphere a =>
      ∀ (j : Fin (b.particles + 1)), 0 < j.val →
        ∀ (s : SectorSpectralTrial (b.withParticles j) (.hardSphere a)),
          s.separatedCoarseAuxiliaryBudget (w := .bounded (hardSphereAuxiliaryComparison a.property))
            H β K l₀ D (s.canonicalExchangeExcess T μ) m a.val
    | .bounded a =>
      ∀ (j : Fin (b.particles + 1)), 0 < j.val →
        ∀ (s : SectorSpectralTrial (b.withParticles j) (.bounded a)),
          s.separatedCoarseAuxiliaryBudget (w := .bounded a)
            H β K l₀ D (s.canonicalExchangeExcess T μ) m (Interaction.bounded a).scatteringLength

/-- A box with the physical supporting line needs the exchange
estimate only on separated charts in occupied canonical sectors. -/
theorem canonicalCoarseExchangeAuxiliary_of_separated {T : Temperature} {K μ D l₀ : ℝ}
    (hK : 1 ≤ K) (hSide : 2 * K ≤ b.side.val) (hD : 0 ≤ D)
    (hSupport : ∀ j : Fin (b.particles + 1),
      0 < interactionPartitionFunction (b.withParticles j) v T →
      canonicalFreeEnergy b v T - μ * ((b.particles : ℝ) - j.val) ≤
        canonicalFreeEnergy (b.withParticles j) v T)
    (hSeparated : CanonicalSeparatedCoarseExchangeAuxiliary D l₀ b v T K μ hK) :
    CanonicalCoarseExchangeAuxiliary (colorBound * D) l₀ b v T K μ := by
  have hK₀ := zero_lt_one.trans_le hK
  obtain ⟨grid, hGrid, hLo, hHi⟩ := exists_torusMeshWidth_between b.side (a := 8 * K)
    (by positivity) (by linarith only [hSide])
  have hLo' : K ≤ torusMeshWidth b.side grid := by linarith only [hLo]
  have hHi' : torusMeshWidth b.side grid ≤ 2 * K := by linarith only [hHi]
  have hSep := hSeparated grid hGrid hLo' hHi'
  let _ : NeZero grid := ⟨hGrid.ne'⟩
  unfold CanonicalCoarseExchangeAuxiliary
  simp only [max_eq_right hK]
  refine ⟨grid, hGrid, hLo', hHi', ?_⟩
  cases v with
  | hardSphere a =>
    intro j hj s
    have hE := s.canonicalExchangeExcess_nonneg T (hSupport j (s.canonicalFreeEnergy_le T).1)
    exact HardSphereCoarseComparisonAuxiliary.of_separated _ _ K l₀ D _ grid a.val s a.property
      hK₀.le hLo' hE hD (hSep j hj s)
  | bounded a =>
    intro j hj s
    have hE := s.canonicalExchangeExcess_nonneg T (hSupport j (s.canonicalFreeEnergy_le T).1)
    exact BoundedQuarterCoarseAuxiliary.of_separated _ _ K l₀ D _ grid (Interaction.bounded a).scatteringLength s
      (Interaction.bounded a).scatteringLength_pos.le hK₀.le hLo' hE hD (hSep j hj s)

end
end BoseEinstein
