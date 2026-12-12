import BoseEinstein.WarmTransportPhysicalUnaryLower

/-! Local frozen volume for the measured common warm edge target. -/
namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory Set OpenArmFreezeContext OAI.HardSphere GoodSiteRouting
open scoped Classical ENNReal

noncomputable section
set_option quotPrecheck false

variable {b : Box} {k n N : ℕ} (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)
  (all : Fin (n + 1) ↪ s.Active) (hAll : t.root ∉ deletionOrderedRouteSupport all)
  (hFrozen : Disjoint (deletionOrderedRouteSupport all) t.frozen)
  [Fintype s.Exterior] (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm)
  (site : Child N) (i : Fin 2 → Fin (n + 1)) (low : ℝ)

local notation "X" => Torus b.side
local notation "Held" => s.WarmTransportOrderedHeld t all hAll
local notation "f" => s.warmTransportOrderedNormalizedUnary t v r reg clearance cap visitors fill all hAll hFrozen
local notation "allowed" =>
  s.warmTransportCommonEdgeAllowed t all hAll hFrozen v r reg clearance cap visitors fill site (i 0) (i 1) low

/-- The two physical exclusion catalogues each remove only their local
ball budget from the source cell. The remaining intersection witnesses
the volume of the common measured target. -/
theorem warmTransportCommonEdgeAllowed_volume_ge_of_localCaps {J : Type*}
    (a : Held) (hN : 0 < N) (hClear : 0 ≤ clearance) (hClearR : clearance ≤ torusMeshWidth b.side N)
    (centers : Fin 2 → J → X) (fixed : Fin 2 → Finset J) (anchors : Fin 2 → X)
    (d : Fin 2 → ℕ)
    (hNear : ∀ l x, x ∈ torusMeshCell b.side site →
      torusDistance b.side (anchors l) x ≤ 6 * torusMeshWidth b.side N)
    (hCount : ∀ l, ((fixed l).filter fun j ↦
      torusDistance b.side (anchors l) (centers l j) ≤ 7 * torusMeshWidth b.side N).card ≤ d l)
    (hLow : ∀ l x, x ∈ torusMeshCell b.side site →
      x ∈ deletionRetainedFixedAllowed b.side (fixed l) (centers l) clearance → low ≤ f (i l) (a, x))
    (hSmall : ((d 0 + d 1 : ℕ) : ℝ) * (4 * Real.pi * clearance ^ 3) ≤ torusMeshWidth b.side N ^ 3 / 2) :
    torusMeshWidth b.side N ^ 3 / 2 ≤ (volume : Measure X).real (allowed a) := by
  let B (l : Fin 2) := deletionRetainedFixedAllowed b.side (fixed l) (centers l) clearance
  let U := torusMeshCell b.side site
  let A := U ∩ (B 0 ∩ B 1)
  let D := U \ (B 0 ∩ B 1)
  have hr : 0 < torusMeshWidth b.side N := div_pos b.side.property (Nat.cast_pos.mpr hN)
  have hD : (volume : Measure X).real D ≤ torusMeshWidth b.side N ^ 3 / 2 :=
    (volume_deletionEdgeTargetExcluded_le_of_local_caps b.side site anchors fixed centers
      hClear hClearR hNear hCount).trans hSmall
  have hU : (volume : Measure X).real U = torusMeshWidth b.side N ^ 3 := by
    rw [measureReal_def, volume_torusMeshCell b.side hN, ENNReal.toReal_ofReal (by positivity)]
  have hCover : U ⊆ A ∪ D := by
    intro x hx
    by_cases h : x ∈ B 0 ∩ B 1
    · exact Or.inl ⟨hx, h⟩
    · exact Or.inr ⟨hx, h⟩
  have hSum := (measureReal_mono (μ := (volume : Measure X)) hCover).trans (measureReal_union_le A D)
  have hSub : A ⊆ allowed a := fun x hx ↦ ⟨⟨hx.1, hLow 0 x hx.1 hx.2.1⟩, hLow 1 x hx.1 hx.2.2⟩
  exact (by linarith only [hU, hSum, hD] : torusMeshWidth b.side N ^ 3 / 2 ≤ (volume : Measure X).real A).trans
    (measureReal_mono hSub)

end
end BoseEinstein.OpenArmWholePeriodStitch
