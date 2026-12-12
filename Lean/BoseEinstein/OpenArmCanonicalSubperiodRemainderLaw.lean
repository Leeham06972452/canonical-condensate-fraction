import BoseEinstein.OpenArmCanonicalSubperiodAffinity
import BoseEinstein.OpenArmSplitSubperiodFrozenPrior

/-! # Physical coordinates of the common subperiod remainder law -/

namespace BoseEinstein

open MeasureTheory OpenArmFreezeContext
open scoped ENNReal

noncomputable section

variable (b : Box) (root : Fin b.particles) (v : Interaction) (l : ℝ) {r : ℝ} (hr : 0 < r)
variable (τ σ : Equiv.Perm (Fin b.particles))
variable (F : Finset (Fin b.particles)) (hRoot : root ∉ F)
variable (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
variable (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
variable (fill : SubperiodSplitArm b)

local notation "X" => Torus b.side
local notation "V" => RemainingArm F
local notation "Z" => SubperiodSplitFrozenArray b root F
local notation "Ω" => SubperiodFrozenMarkExterior b F × UnfrozenBathPositions b root F
local notation "ν" => subperiodSplitFrozenReference b root l hr τ σ F 0 0
local notation "κ" => Measure.prod (canonicalSubperiodFrozenMarkPrior b l hr τ σ F)
  (volume : Measure (UnfrozenBathPositions b root F))
local notation "e" => splitSubperiodSplitFrozenMarks b root F hRoot
local notation "fibre" => subperiodSplitPositiveFibreWeight b root v l hr τ σ F hRoot radius regularity
  clearance anchorCap visitorCap baseline fill

/-- The positive fibre density in the canonical closed record coordinates
with the distinguished position removed. -/
def canonicalSubperiodRemainderDensity (D : Finset (Fin b.particles)) (q : ℝ) (s : V → Bool)
    (x y : X) (p : Ω) : ℝ≥0∞ :=
  fibre D q s x y ((e).symm p)

local notation "g" => canonicalSubperiodRemainderDensity b root v l hr τ σ F hRoot
  radius regularity clearance anchorCap visitorCap baseline fill

theorem measurable_canonicalSubperiodRemainderDensity (D : Finset (Fin b.particles)) (q : ℝ) (s : V → Bool)
    (x y : X) : Measurable (g D q s x y) :=
  (measurable_subperiodSplitPositiveFibreWeight b root v l hr τ σ F hRoot radius regularity clearance
    anchorCap visitorCap baseline fill D q s x y).comp (e).symm.measurable

/-- The fibre law is transported onto the exact canonical frozen record
prior times bath volume by a measurable equivalence. -/
theorem map_subperiodSplitPositiveFibreWeight_eq_remainder
    (hl : 0 < l) (D : Finset (Fin b.particles)) (q : ℝ) (s : V → Bool) (x y : X) :
    ((ν).withDensity (fibre D q s x y)).map e = (κ).withDensity (g D q s x y) := by
  have hE : MeasurePreserving e ν κ :=
    measurePreserving_splitSubperiodSplitFrozenMarks b root F hRoot τ σ 0 0 hl hr
  have hg := measurable_canonicalSubperiodRemainderDensity b root v l hr τ σ F hRoot
    radius regularity clearance anchorCap visitorCap baseline fill D q s x y
  have hPull : fibre D q s x y = g D q s x y ∘ e := by
    funext z
    change fibre D q s x y z = fibre D q s x y ((e).symm (e z))
    rw [MeasurableEquiv.symm_apply_apply]
  rw [hPull]
  exact map_withDensity_comp_of_preserving hE hg

/-- The geometric mean of the two diagonal laws has the same integral
in the common canonical frozen record coordinates. -/
theorem lintegral_subperiodSplitPositiveFibreWeight_affinity_remainder
    (hl : 0 < l) (D : Finset (Fin b.particles)) (q : ℝ) (s : V → Bool) (x y : X) :
    (∫⁻ z, (fibre D q s x x z * fibre D q s y y z) ^ (1 / 2 : ℝ) ∂ν) =
      ∫⁻ p, (g D q s x x p * g D q s y y p) ^ (1 / 2 : ℝ) ∂κ := by
  let f (z : Z) := (fibre D q s x x z * fibre D q s y y z) ^ (1 / 2 : ℝ)
  have hE : MeasurePreserving e ν κ :=
    measurePreserving_splitSubperiodSplitFrozenMarks b root F hRoot τ σ 0 0 hl hr
  exact MeasurePreserving.lintegral_map_equiv f (e).symm (hE.symm e)

omit τ σ in
/-- The actual sum of affinities for the specified selection has the
closed frozen reference on every recorded anchor fibre. -/
theorem subperiodSplitRecordedAffinity_eq_remainder (hl : 0 < l) (q : ℝ) (s : V → Bool) (x y : X) :
    let D := subperiodSplitRecordedMarkSet b F s
    subperiodSplitRecordedAffinity b root v l hr F hRoot radius regularity clearance
        anchorCap visitorCap baseline fill q s x y =
      ∑ k : CanonicalRecordedAnchors D, ∑ m : CanonicalRecordedAnchors D,
        let a := canonicalRecordedAnchorRepresentative D k
        let c := canonicalRecordedAnchorRepresentative D m
        let w := canonicalSubperiodRemainderDensity b root v l hr a c F hRoot radius regularity
          clearance anchorCap visitorCap baseline fill D q s
        ∫⁻ p, (w x x p * w y y p) ^ (1 / 2 : ℝ)
          ∂(canonicalSubperiodFrozenMarkPrior b l hr a c F).prod
            (volume : Measure (UnfrozenBathPositions b root F)) := by
  intro D
  unfold subperiodSplitRecordedAffinity
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro m _
  exact lintegral_subperiodSplitPositiveFibreWeight_affinity_remainder b root v l hr
    (canonicalRecordedAnchorRepresentative D k) (canonicalRecordedAnchorRepresentative D m) F hRoot
    radius regularity clearance anchorCap visitorCap baseline fill hl D q s x y

end
end BoseEinstein
