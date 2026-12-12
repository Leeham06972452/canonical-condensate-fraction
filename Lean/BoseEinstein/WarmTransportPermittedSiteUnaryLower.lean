import BoseEinstein.WarmTransportUniformPhysicalUnaryLower
import BoseEinstein.WarmTransportCommonEdgeFittedVolume

/-! A fitted warm root has the uniform physical unary lower on its home
or a neighboring source cell after the recorded endpoint exclusions. -/
namespace BoseEinstein

open MeasureTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1700000

theorem exists_uniform_warmTransportPermittedSiteUnaryLower {a b₀ η : ℝ}
    (ha : 0 < a) (hb₀ : 0 < b₀) (hη : 0 < η) :
    ∃ c > 0, ∀ (b : Box) (k : ℕ) (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)
      [Fintype s.Exterior] [DiscreteMeasurableSpace s.Arm]
      (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm),
      let τ := s.armDuration.val
      let H := s.halfTime.val
      a * r ^ 2 ≤ τ → τ ≤ b₀ * r ^ 2 → τ ≤ b.side.val ^ 2 → 22 * r ≤ b.side.val / 2 →
      0 < reg → reg ≤ 1 → reg ^ (1 / 4 : ℝ) < H → reg ^ (1 / 4 : ℝ) ≤ τ / 4 →
      reg ^ (7 / 4 : ℝ) ≤ reg ^ (1 / 4 : ℝ) / 4 →
      6 * r * reg ^ (1 / 4 : ℝ) ≤ τ * (reg ^ (1 / 16 : ℝ) / 20) →
      6 * r * reg ^ (7 / 4 : ℝ) ≤ τ * (reg ^ (4 / 5 : ℝ) / 2) →
      confinementRange v ≤ reg ^ (4 / 5 : ℝ) → confinementRange v ≤ r →
      confinementRange v + 2 * reg ^ (4 / 5 : ℝ) ≤ 2 * r →
      confinementRange v + 2 * (reg ^ (1 / 16 : ℝ) / 10) < clearance →
      ∀ (quality : ℝ≥0∞),
        (∀ z z' : OAI.HardSphere.GaussianPacking.Point, openArmLiftedNorm (z' - z) ≤ 6 * r →
          OAI.HardSphere.Bridge.law (deletionArmGood τ (2 * H) z z' r reg (confinementRange v))ᶜ ≤ quality) →
        ENNReal.ofReal η ≤ 1 - (quality + s.openRootUnaryBathLoss reg visitors) →
      ∀ {N : ℕ}, 0 < N → r = torusMeshWidth b.side N →
      ∀ (home source : GoodSiteRouting.Child N),
      home = source ∨ (GoodSiteRouting.periodicGrid N).Adj home source →
      ∀ (z : s.OpenRootFreezeRecord t.root t.frozen) (ξ : Torus b.side) (q : ℝ),
      s.rootRecordAnchor t 0 z ∈ torusMeshCell b.side home →
      torusDistance b.side (s.rootRecordAnchor t 0 z) (s.rootRecordAnchor t 1 z) ≤ r →
      s.OpenRootFrozenPiecePinsFit t 0 0 r reg clearance cap visitors fill z →
      (s.openRootPositiveBranchWeight t v ξ ξ r reg clearance cap visitors fill q t.selection z).toReal ≠ 0 →
      ∀ (fixed : Finset s.Active), fixed ⊆ Finset.univ.erase t.root →
      let F := s.warmRootFixedUnaryWeight t v r reg clearance cap visitors fill fixed z
      0 < ∫ y, F y →
      ∀ x ∈ torusMeshCell b.side source,
      x ∈ deletionRetainedFixedAllowed b.side
          (s.warmTerminalEndpointExclusionIds t r reg clearance cap visitors fill z)
          (s.warmTerminalEndpointExclusionCenter t r reg clearance cap visitors fill z) clearance →
      c / r ^ 3 ≤ deletionNormalizedDensity volume F x := by
  obtain ⟨c, hc, hLower⟩ := exists_uniform_warmRootFixedUnaryLower ha hb₀ hη
  refine ⟨c, hc, ?_⟩
  intro b k s t hExt hArm v r reg clearance cap visitors fill τ H hTime hTime' hSize hSide
    hu hu₁ hBuffer hCap hFine hCoarseDrift hFineDrift hRange hRangeRoom hRoom hGap
    quality hQuality hBudget N hN hWidth home source hAdjacent z ξ q hHome hRetained hFit hPos fixed hFixed
    F hMass x hx hAllowed
  have hr : 0 < r := hWidth.symm ▸ div_pos b.side.property (Nat.cast_pos.mpr hN)
  have hDist := retainedAnchors_distance_le_of_mem_home_or_face b.side hN hHome hx hAdjacent
    (hRetained.trans hWidth.le)
  have hNear (d : Fin 2) : torusDistance b.side (s.rootRecordAnchor t d z) x ≤ 4 * r := by
    fin_cases d
    · change torusDistance b.side (s.rootRecordAnchor t 0 z) x ≤ 4 * r
      rw [hWidth]
      exact hDist.1
    · change torusDistance b.side (s.rootRecordAnchor t 1 z) x ≤ 4 * r
      rw [hWidth]
      exact hDist.2
  have h := (s.mem_warmTerminalEndpointAllowed_iff t r reg clearance cap visitors fill z x).mp hAllowed
  have hFixedAllowed : x ∈ deletionRetainedFixedAllowed b.side fixed (s.openRootDeletionCenter t z) clearance := by
    simp only [deletionRetainedFixedAllowed, mem_compl_iff, mem_iUnion, not_exists] at h ⊢
    exact fun i hi ↦ h.1 i (hFixed hi)
  have hClear (d : Fin 2) : x ∈ s.warmTerminalFrozenEndpointAllowed t r reg clearance cap visitors fill z d := by
    fin_cases d
    · exact h.2.1
    · exact h.2.2
  refine hLower b k s t v r reg clearance cap visitors fill hr hTime hTime' hSize z fixed x hMass hFixedAllowed ?_
  intro d
  have hNear₆ := (hNear d).trans (by linarith only [hr] : 4 * r ≤ 6 * r)
  have hArmPos := s.warmTransportRootArmKernel_ne_zero_of_branch t v r reg clearance cap visitors fill q z ξ hPos d
  refine ⟨hNear d, s.warmTransportRootArmKernel_directLower_of_permitted t v r reg clearance cap visitors fill z d
    ξ x hArmPos hFit hNear₆ (hClear d) hu hu₁ hr hSide hBuffer hCap hFine hCoarseDrift hFineDrift
    hRange hRangeRoom hRoom hGap quality (ENNReal.ofReal η) (ENNReal.ofReal_pos.mpr hη) ?_ hBudget⟩
  apply hQuality
  rw [openArmLiftedNorm_terminalChart_sub, localTorusPositionProject_lift]
  exact hNear₆

end
end BoseEinstein
