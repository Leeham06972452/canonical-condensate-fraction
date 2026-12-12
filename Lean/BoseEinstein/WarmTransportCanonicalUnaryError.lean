import BoseEinstein.WarmTransportCanonicalUnaryEnvelope

/-! Exact warm one-site error on the measured canonical crossed remainder. -/

namespace BoseEinstein

open Filter MeasureTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal

open private crossedRootAnchor from BoseEinstein.OpenArmWholePeriodCanonicalTerminalProfile

noncomputable section

namespace OpenArmWholePeriodStitch

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)
variable [Fintype s.Exterior]
variable (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm)

local notation "Z" => s.OpenRootFreezeRecord t.root t.frozen
local notation "X" => Torus b.side
local notation "W" => fun q z x ↦ ENNReal.toReal
  (s.openRootPositiveBranchWeight t v x x r reg clearance cap visitors fill q t.selection z)
local notation "F" => s.warmRootFixedUnaryWeight t v r reg clearance cap visitors fill

set_option maxHeartbeats 1200000 in
/-- Positivity of the observed native branch settles the bath coefficient.
The exact full-clearance unary can then certify a positive section mass. -/
theorem openRootPositiveBranchIntegral_pos_of_fullUnary (q : ℝ) (z : Z) (ξ : X)
    (hPos : W q z ξ ≠ 0) (hFull : 0 < ∫ x, F (Finset.univ.erase t.root) z x) :
    0 < ∫ x, W q z x := by
  let C := (s.openRootCommonPositiveWeight t v r reg clearance cap visitors fill q z).toReal
  let A := deletionRetainedFixedAllowed b.side (Finset.univ.erase t.root) (s.openRootDeletionCenter t z) clearance
  have hFactor (x : X) : W q z x = C * F (Finset.univ.erase t.root) z x := by
    rw [s.openRootPositiveBranchWeight_toReal_eq_clearance_mul_unary t v r reg clearance cap visitors fill
      (Finset.univ.erase t.root) (Finset.Subset.rfl) q z x, s.openRootEndpointClearance_eq_fixedAllowed t clearance z]
    change C * A.indicator (F (Finset.univ.erase t.root) z) x = _
    congr 1
    by_cases hx : x ∈ A
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx]
      change 0 = A.indicator _ x
      rw [indicator_of_notMem hx]
  have hC : C ≠ 0 := by
    intro h
    exact hPos (by rw [hFactor, h, zero_mul])
  simp_rw [hFactor]
  rw [integral_const_mul]
  exact mul_pos (lt_of_le_of_ne ENNReal.toReal_nonneg hC.symm) hFull

/-- The same measured local endpoint cap controls the additional unfixed
centers used by the exact one-site clearance estimate. -/
theorem card_warmTransportUnfixedCenters_le_endpointExclusions
    (z : Z) (fixed : Finset s.Active) (a : X) (R : ℝ) :
    (((Finset.univ.erase t.root) \ fixed).filter
      (fun i ↦ torusDistance b.side a (s.openRootDeletionCenter t z i) ≤ 7 * R)).card ≤
      ((s.warmTerminalEndpointExclusionIds t r reg clearance cap visitors fill z).filter
        (fun j ↦ torusDistance b.side a (s.warmTerminalEndpointExclusionCenter t r reg clearance cap visitors fill z j) ≤ 7 * R)).card := by
  apply Finset.card_le_card_of_injOn Sum.inr _ Sum.inr_injective.injOn
  intro i hi
  obtain ⟨hi, hDist⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨Finset.inr_mem_disjSum.mpr (Finset.mem_sdiff.mp hi).1, hDist⟩

end OpenArmWholePeriodStitch

variable (b : Box) (T : Temperature) (k : ℕ) (v : Interaction)
variable (r reg clearance : ℝ) (cap visitors : ℕ)

local notation "X" => Torus b.side
local notation "Rem" => WholePeriodCanonicalRemainder b T k
local notation "κ" => wholePeriodCanonicalRemainderReference b T k v
local notation "rep" => wholePeriodCanonicalRecordRepresentative b T k

/-- The normalized fixed-unary expectation on the actual selected terminal
assignments, with a bound that is uniform over the fixed-label restriction. -/
def WarmCanonicalUnaryEnvelopeAt (M α q : ℝ) (home : Set X) : Prop :=
  ∀ᵐ z : Rem ∂κ α,
    let p := rep z.1
    ∀ (a : p.Left) (c : p.Right) (ξ : X),
      let s := p.crossedStitch a c
      let t := p.crossedTag a c
      let f := p.stitch.canonicalFreezeFill p.tag.root
      let w := warmTerminalCrossedRecord p a c z.2
      z.2 ∈ wholePeriodCanonicalRetainedRootSet b T k r p a c home →
      (s.openRootPositiveBranchWeight t v ξ ξ r reg clearance cap visitors f q t.selection w).toReal ≠ 0 →
      ∀ fixed : Finset s.Active, fixed ⊆ Finset.univ.erase t.root →
        let F := s.warmRootFixedUnaryWeight t v r reg clearance cap visitors f fixed w
        Integrable F volume ∧ 0 < ∫ x, F x ∧ ∀ x, deletionNormalizedDensity volume F x ≤ M / r ^ 3

set_option maxHeartbeats 1900000 in
/-- In each retained terminal assignment, the physical full-clearance
one-site law and the fixed unary differ by at most the actual local cap
times the volume of an exclusion ball and the normalized unary envelope. -/
theorem ae_warmCanonicalUnaryCellProbability_error_of_envelope
    (M α q : ℝ) (home : Set X) (hr : 0 < r) (hClear : 0 ≤ clearance) (hClearR : clearance ≤ r) :
    let ε := (M / r ^ 3) * (((4 * visitors + cap : ℕ) : ℝ) * (4 * Real.pi * clearance ^ 3))
    ε < 1 → WarmCanonicalUnaryEnvelopeAt b T k v r reg clearance cap visitors M α q home →
      ∀ᵐ z : Rem ∂κ α,
        let p := rep z.1
        ∀ (a : p.Left) (c : p.Right) (ξ : X),
          let s := p.crossedStitch a c
          let t := p.crossedTag a c
          let f := p.stitch.canonicalFreezeFill p.tag.root
          let w := warmTerminalCrossedRecord p a c z.2
          let W (x : X) := (s.openRootPositiveBranchWeight t v x x r reg clearance cap visitors f q t.selection w).toReal
          z.2 ∈ wholePeriodCanonicalRetainedRootSet b T k r p a c home → W ξ ≠ 0 →
          ∀ (fixed : Finset s.Active) (Q : Set X), fixed ⊆ Finset.univ.erase t.root →
            let F := s.warmRootFixedUnaryWeight t v r reg clearance cap visitors f fixed w
            |(∫ x in Q, deletionNormalizedDensity volume W x) -
              ∫ x in Q, deletionNormalizedDensity volume F x| ≤ ε := by
  intro ε hSmall hEnv
  have hCounts := ae_card_warmTerminalNearbyEndpointExclusions_le_of_priors b T k v r reg clearance cap visitors α q hr
    (le_refl r) (fun p a c ↦ warmTerminalCrossedPrior_piecePins_fit_ae p a c r reg clearance cap visitors)
  filter_upwards [hEnv, hCounts] with z hBound hCount
  intro p a c ξ s t f w W hRet hPos fixed Q hFixed F
  obtain ⟨hInt, hPositive, hUpper⟩ := hBound a c ξ hRet hPos fixed hFixed
  have hFull := (hBound a c ξ hRet hPos (Finset.univ.erase t.root) Finset.Subset.rfl).2.1
  have hMass : 0 < ∫ x, W x := s.openRootPositiveBranchIntegral_pos_of_fullUnary t v r reg clearance cap visitors f q w ξ hPos hFull
  have hN := (s.card_warmTransportUnfixedCenters_le_endpointExclusions t r reg clearance cap visitors f w fixed
    (s.rootRecordAnchor t 0 w) r).trans (hCount a c 0 ξ hPos)
  exact s.openRootPositiveBranchCellProbability_sub_le t v r reg clearance cap visitors f fixed hFixed q w Q
    hClear hClearR hInt hPositive hMass hN hSmall hUpper
    (s.torusDistance_le_of_warmRootFixedUnaryDensity_ne_zero t v r reg clearance cap visitors f w fixed 0)

end
end BoseEinstein
