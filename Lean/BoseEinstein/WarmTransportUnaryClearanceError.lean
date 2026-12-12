import BoseEinstein.WarmTransportUnaryEnvelope

/-! The actual normalized one-site warm hit differs from its fixed unary only by local clearance. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)
variable [Fintype s.Exterior]
variable (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm)

local notation "Z" => s.OpenRootFreezeRecord t.root t.frozen
local notation "X" => Torus b.side
local notation "τ" => s.armDuration.val
local notation "anchor" => s.rootRecordAnchor t
local notation "K" => s.warmTransportRootArmKernel t v r reg clearance cap visitors fill
local notation "F" => s.warmRootFixedUnaryWeight t v r reg clearance cap visitors fill

set_option maxHeartbeats 1200000 in
/-- The tested root kernel vanishes beyond the exact six-width chord rule. -/
theorem torusDistance_le_of_warmTransportRootArmKernel_ne_zero (z : Z) (d : Fin 2) (x : X)
    (hPos : K z d x ≠ 0) : torusDistance b.side (anchor d z) x ≤ 6 * r := by
  obtain ⟨a, hAllowed, _, hAnchor⟩ := s.exists_warmTerminalAllowed_fitted t r reg clearance cap visitors fill v z d x hPos
  have hPassed := (s.mem_openRootAllowedArms_diagonal_iff_warmTerminalArmPass t r reg clearance cap visitors fill z d x a).mp hAllowed
  apply le_of_not_gt
  intro hFar
  apply hPassed.1
  right
  right
  left
  change 6 * r < torusDistance b.side (openArmPhysicalAnchor b.side a) x
  rwa [hAnchor]

/-- The physical fixed unary and its normalized version both retain the
finite chord support of the two native tested arms. -/
theorem torusDistance_le_of_warmRootFixedUnaryDensity_ne_zero (z : Z) (fixed : Finset s.Active) (d : Fin 2) (x : X)
    (hPos : deletionNormalizedDensity volume (F fixed z) x ≠ 0) :
    torusDistance b.side (anchor d z) x ≤ 6 * r := by
  apply s.torusDistance_le_of_warmTransportRootArmKernel_ne_zero t v r reg clearance cap visitors fill z d x
  intro h0
  apply hPos
  have hProd : K z 0 x * K z 1 x = 0 := by
    fin_cases d
    · change K z 0 x = 0 at h0
      rw [h0, zero_mul]
    · change K z 1 x = 0 at h0
      rw [h0, mul_zero]
  by_cases hx : x ∈ deletionRetainedFixedAllowed b.side fixed (s.openRootDeletionCenter t z) clearance
  · simp only [deletionNormalizedDensity, warmRootFixedUnaryWeight, indicator_of_mem hx, hProd, ENNReal.toReal_zero, zero_div]
  · simp only [deletionNormalizedDensity, warmRootFixedUnaryWeight, indicator_of_notMem hx, zero_div]

variable [DiscreteMeasurableSpace s.Arm]

set_option maxHeartbeats 1700000 in
/-- For a physical retained endpoint the exact conditional hit probability
has only the local excluded-ball error relative to its warm normalized unary.
The constant is uniform in the box, physical branch, and frozen record. -/
theorem exists_warmRootFixedUnaryCellProbability_error {a b₀ η v₀ : ℝ}
    (ha : 0 < a) (hb₀ : 0 < b₀) (hη : 0 < η) (hv₀ : 0 < v₀) :
    ∃ M > 0, 0 < r → a * r ^ 2 ≤ τ → τ ≤ b₀ * r ^ 2 → τ ≤ b.side.val ^ 2 →
      0 ≤ clearance → clearance ≤ r →
      ∀ (z : Z) (fixed : Finset s.Active) (q : ℝ) (Q G : Set X), fixed ⊆ Finset.univ.erase t.root →
        MeasurableSet G → G ⊆ deletionRetainedFixedAllowed b.side fixed (s.openRootDeletionCenter t z) clearance →
        v₀ * r ^ 3 ≤ (volume : Measure X).real G →
        (∀ d x, x ∈ G → torusDistance b.side (anchor d z) x ≤ 4 * r ∧
          ENNReal.ofReal η * deletionArmDirectGaussian τ (torusLocalPosition b.side (anchor d z) x) ≤ K z d x) →
        ∀ {d : ℕ}, (((Finset.univ.erase t.root) \ fixed).filter
          (fun i ↦ torusDistance b.side (anchor 0 z) (s.openRootDeletionCenter t z i) ≤ 7 * r)).card ≤ d →
        let ε := (M / r ^ 3) * ((d : ℝ) * (4 * Real.pi * clearance ^ 3))
        let weight (x : X) := (s.openRootPositiveBranchWeight t v x x r reg clearance cap visitors fill q t.selection z).toReal
        ε < 1 → 0 < ∫ x, weight x →
        |(∫ x in Q, deletionNormalizedDensity volume weight x) -
          ∫ x in Q, deletionNormalizedDensity volume (F fixed z) x| ≤ ε := by
  obtain ⟨M,hM,hEnv⟩ := s.exists_warmRootFixedUnaryEnvelope t v r reg clearance cap visitors fill ha hb₀ hη hv₀
  refine ⟨M,hM,?_⟩
  intro hr hTime hTime' hSide hClear hClearR z fixed q Q G hFixed hG hA hV hLow d hCount ε weight hSmall hMass
  obtain ⟨hInt, hPositive, hUpper⟩ := hEnv hr hTime hTime' hSide z fixed G hG hA hV hLow
  exact s.openRootPositiveBranchCellProbability_sub_le t v r reg clearance cap visitors fill fixed hFixed q z Q
    hClear hClearR hInt hPositive hMass hCount hSmall hUpper
    (s.torusDistance_le_of_warmRootFixedUnaryDensity_ne_zero t v r reg clearance cap visitors fill z fixed 0)

end
end BoseEinstein.OpenArmWholePeriodStitch
