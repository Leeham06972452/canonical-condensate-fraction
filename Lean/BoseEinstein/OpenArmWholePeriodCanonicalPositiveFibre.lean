import BoseEinstein.OpenArmWholePeriodOpenSideWeights

/-! Positive branch densities on the common whole-period assignment fibre. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory OAI.HardSphere OpenArmFreezeContext
open scoped Classical ENNReal BigOperators

open private rpow_half_mul_le_arithmeticMean from BoseEinstein.OpenArmSplitSubperiodAssignmentMass

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k) (D : Finset (Fin b.particles)) (t : s.FreeRootTag)
variable (hFree : ∀ j ∉ D, s.first.symm j ∈ s.active)
variable (hFrozen : ∀ i ∈ t.frozen, s.first i.val ∈ D)
variable (hSelected : ∀ j : RemainingArm t.frozen, t.selection j = true → s.first j.val.1.val ∈ D)
variable (a : CanonicalAssignmentFibre D s.first) (c : CanonicalAssignmentFibre D s.second)

local notation "s'" => fun a c ↦ s.canonicalFibreStitch D a c hFree
local notation "eI" => fun a c ↦ s.canonicalFibreMarkEquiv D a c hFree
local notation "Z" => s.OpenRootFreezeRecord t.root t.frozen
local notation "ν" => s.rootRemovedFreezeRecordMeasure t.frozen t.root
local notation "R" => RemainingArm t.frozen

private theorem canonicalFibreMarkEquiv_eq_of_recorded (i : s.Active) (hi : s.first i.val ∈ D) :
    eI a c i = i := Subtype.ext (s.fibreOutgoingLegPerm_eq_of_recorded D a i.val hi)

/-- The positive recorded selection carries the same frozen and selected
labels, and carries the root to its new label in the leg coordinates. -/
def canonicalFibreFreeRootTag : (s' a c).FreeRootTag where
  frozen := t.frozen
  selection := t.selection
  root := eI a c t.root
  root_unfrozen := by
    intro hi
    have hOld := s.canonicalFibreMarkEquiv_eq_of_recorded D hFree a c _ (hFrozen _ hi)
    have hEq : t.root = eI a c t.root := (eI a c).injective hOld.symm
    exact t.root_unfrozen (hEq.symm ▸ hi)
  root_unselected := by
    intro side
    let j : R := ⟨(eI a c t.root, side), by
      intro hi
      have hOld := s.canonicalFibreMarkEquiv_eq_of_recorded D hFree a c _ (hFrozen _ hi)
      have hEq : t.root = eI a c t.root := (eI a c).injective hOld.symm
      exact t.root_unfrozen (hEq.symm ▸ hi)⟩
    change t.selection j = false
    cases h : t.selection j
    · rfl
    · have hOld := s.canonicalFibreMarkEquiv_eq_of_recorded D hFree a c _ (hSelected j h)
      have hEq : t.root = eI a c t.root := (eI a c).injective hOld.symm
      have hj : j = ⟨(t.root, side), t.root_unfrozen⟩ := Subtype.ext (Prod.ext hEq.symm rfl)
      rw [hj, t.root_unselected] at h
      exact h.symm

local notation "t'" => fun a c ↦ s.canonicalFibreFreeRootTag D t (hFree := hFree) (hFrozen := hFrozen) (hSelected := hSelected) a c
local notation "B" => fun a c ↦ s.canonicalFibreRootRemovedFreezeRecordEquiv D a c hFree t.root t.frozen

variable (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm)

/-- The actual positive open density of a crossed assignment, evaluated
on the shared frozen prior with the canonical root removed. -/
def canonicalFibreOpenPositiveWeight (q : ℝ) (x y : Torus b.side) (z : Z) : ℝ≥0∞ :=
  (s' a c).openRootPositiveBranchWeight (t' a c) v x y r reg clearance cap visitors fill q (t' a c).selection (B a c z)

/-- The physical coefficient on the transported observed record. -/
def canonicalFibreRecordedPositiveCoefficient (q : ℝ) (z : Z) : ℝ≥0∞ :=
  (s' a c).openRootRecordedPositiveCoefficient (t' a c) v r reg clearance cap visitors fill q (B a c z)

/-- The full product of the actual tested kernels on one transported side. -/
def canonicalFibreSurvivingSideWeight (z : Z) (d : Fin 2) (x : Torus b.side) : ℝ≥0∞ :=
  (s' a c).openRootSurvivingSideWeight (t' a c) v r reg clearance cap visitors fill (B a c z) d x

local notation "weight" => fun a c ↦ s.canonicalFibreOpenPositiveWeight D t (hFree := hFree) (hFrozen := hFrozen) (hSelected := hSelected) a c v r reg clearance cap visitors fill
local notation "coeff" => fun a c ↦ s.canonicalFibreRecordedPositiveCoefficient D t (hFree := hFree) (hFrozen := hFrozen) (hSelected := hSelected) a c v r reg clearance cap visitors fill
local notation "side" => fun a c ↦ s.canonicalFibreSurvivingSideWeight D t (hFree := hFree) (hFrozen := hFrozen) (hSelected := hSelected) a c v r reg clearance cap visitors fill

theorem canonicalFibreOpenPositiveWeight_eq_coeff_mul_sides (q : ℝ) (x y : Torus b.side) (z : Z) :
    weight a c q x y z = coeff a c q z * (side a c z 0 y * side a c z 1 x) :=
  (s' a c).openRootPositiveBranchWeight_eq_recorded_mul_sideWeights (t' a c) v r reg clearance cap visitors fill x y q (B a c z)

variable [Fintype s.Exposed] [Fintype s.Exterior]

theorem lintegral_canonicalFibreOpenPositiveWeight_eq_actual (q : ℝ) (x y : Torus b.side) :
    (∫⁻ z, weight a c q x y z ∂ν) =
      ∫⁻ z, (s' a c).openRootPositiveBranchWeight (t' a c) v x y r reg clearance cap visitors fill q (t' a c).selection z
        ∂(s' a c).rootRemovedFreezeRecordMeasure (t' a c).frozen (t' a c).root := by
  have h := s.measurePreserving_canonicalFibreRootRemovedFreezeRecordEquiv D a c hFree t.root t.frozen hFrozen
  exact h.lintegral_comp ((s' a c).measurable_openRootPositiveBranchWeight (t' a c) v x y r reg clearance cap visitors fill q (t' a c).selection)

omit [Fintype s.Exposed] [Fintype s.Exterior] in
/-- Once the observed coefficient and each surviving side are invariant
under the irrelevant relinking, the actual canonical permutation fibre
sums as a product of the two independent physical side sums. -/
theorem sum_canonicalFibreOpenPositiveWeight_eq_mul_of_transport (q : ℝ) (x y : Torus b.side) (z : Z)
    (C : ℝ≥0∞) (incoming : CanonicalAssignmentFibre D s.second → Torus b.side → ℝ≥0∞)
    (outgoing : CanonicalAssignmentFibre D s.first → Torus b.side → ℝ≥0∞)
    (hC : ∀ a c, coeff a c q z = C)
    (hI : ∀ a c, side a c z 0 y = incoming c y)
    (hO : ∀ a c, side a c z 1 x = outgoing a x) :
    (∑ a, ∑ c, weight a c q x y z) = C * ((∑ c, incoming c y) * ∑ a, outgoing a x) := by
  calc
    _ = ∑ a, ∑ c, C * (incoming c y * outgoing a x) := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro c _
      rw [s.canonicalFibreOpenPositiveWeight_eq_coeff_mul_sides D t hFree hFrozen hSelected a c v r reg clearance cap visitors fill,
        hC a c, hI a c, hO a c]
    _ = ∑ a, (outgoing a x * C) * ∑ c, incoming c y := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun c _ ↦ by ac_rfl)
    _ = _ := by
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      ac_rfl

end
end BoseEinstein.OpenArmWholePeriodStitch
