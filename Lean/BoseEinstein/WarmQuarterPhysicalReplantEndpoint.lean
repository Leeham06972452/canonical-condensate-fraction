import BoseEinstein.WarmHardSpherePhysicalPressureAndTail
import BoseEinstein.WarmBoundedPhysicalPressureAndTail

/-! A common warm physical pressure and occupation endpoint for both interactions. -/
namespace BoseEinstein

open Filter Set GoodSiteRouting
open scoped Topology

noncomputable section

/-- Coarse filling and the relative and fine occupancy tests in the actual
maximizing sector of the repulsive quarter field. -/
def WarmRoundedQuarterCoarseFillAndOccupancy (W gain δ thermal clearance : ℝ) (M : ℕ)
    (b : Box) (v : Interaction) (T : Temperature) (K μ : ℝ) {m : ℕ} (S : Finset (Child m)) : Prop :=
  match v with
  | .hardSphere a => WarmRoundedHardSphereCoarseFillAndOccupancy W gain δ thermal clearance M b (.hardSphere a) T K μ S
  | .bounded a => WarmRoundedBoundedCoarseFillAndOccupancy W gain δ thermal clearance M b (.bounded a) T K μ S

/-- Native repulsive exchange and the physical coarse filling and occupancy
estimates give the actual warm negative pressure and long-occupation tail.
The auxiliary scale, gain and arm are selected before their witness inputs. -/
theorem exists_eventually_warmQuarterPressureAndTail_of_nativeAuxiliaryAndCoarse
    (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hWarm : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ))
    {base : ℕ} (hBase : 0 < base) {ζ Daux δ clearance : ℝ}
    (hζ : ζ < 1) (hDaux : 0 ≤ Daux) (hδ : 0 < δ) (hClearance : 0 < clearance) (M : ℕ) :
    ∃ l₀ gain arm quota : ℝ, 0 < l₀ ∧ l₀ < 1 ∧ 0 < gain ∧ gain ≤ 1 ∧
      0 < arm ∧ arm ≤ 2 ∧ 0 < quota ∧
      (EventuallyColdRoundedWitnesses v ρ T hρ base ζ
        (WarmRoundedQuarterNativeAuxiliary Daux l₀ gain) →
      EventuallyColdRoundedWitnesses v ρ T hρ base ζ
        (WarmRoundedQuarterCoarseFillAndOccupancy (4 * (base : ℝ)) gain δ (θ ^ (3 / 2 : ℝ)) clearance M) →
      ∃ rate > 0, EventuallyColdRoundedWitnesses v ρ T hρ base ζ
        (fun b w τ _ _ _ S ↦
          WarmRoundedQuarterNegativePressure gain (θ ^ (3 / 2 : ℝ)) (quota / 2) b w τ S ∧
          WarmRoundedQuarterLongOccupationTail arm (quota / 2) rate b w τ S)) := by
  cases v with
  | hardSphere a =>
    exact exists_eventually_warmHardSphereQuarterPressureAndTail_of_nativeAuxiliaryAndLower
      a ρ T hρ hρ₀ hθ hθ₁ hWarm hBase hζ hDaux hδ hClearance M
  | bounded a =>
    exact exists_eventually_warmBoundedQuarterPressureAndTail_of_nativeAuxiliaryAndCoarse
      a ρ T hρ hρ₀ hθ hθ₁ hWarm hBase hζ hDaux hδ hClearance M

end
end BoseEinstein

