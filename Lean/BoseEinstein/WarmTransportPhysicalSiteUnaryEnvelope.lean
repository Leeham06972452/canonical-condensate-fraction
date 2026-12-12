import BoseEinstein.WarmTransportCanonicalUnaryEnvelope

/-! A uniform unary envelope for any positive physical whole-period root at its mesh site. -/

namespace BoseEinstein

open MeasureTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal

noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 2600000

/-- The physical tested-arm envelope depends only on the time band,
Gaussian survival fraction and permitted cube-volume scale. The fitted
record supplies the local physical exclusion count. -/
theorem exists_uniform_warmTransportPhysicalSiteUnaryEnvelope {a b₀ η d₀ : ℝ}
    (ha : 0 < a) (hb₀ : 0 < b₀) (hη : 0 < η) (hd₀ : 0 < d₀) :
    ∃ M > 0, ∀ (b : Box) (k : ℕ) (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)
      [Fintype s.Exterior] [DiscreteMeasurableSpace s.Arm]
      (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm)
      {m n : ℕ}, 0 < m → 0 < n → ∀ (site : Fin 3 → Fin m) {w : ℝ},
      0 ≤ w → w < 1 / 2 → 0 ≤ clearance → clearance ≤ r → r = torusMeshWidth b.side m →
      let τ := s.armDuration.val
      let H := s.halfTime.val
      let width := torusTerminalCubeWidth b.side m n w
      let δ := ((4 * visitors + cap : ℕ) : ℝ) * (4 * Real.pi * clearance ^ 3) / width ^ 3
      a * r ^ 2 ≤ τ → τ ≤ b₀ * r ^ 2 → τ ≤ b.side.val ^ 2 →
      d₀ * r ^ 3 ≤ width ^ 3 → δ ≤ 1 / 2 → 22 * r ≤ b.side.val / 2 →
      0 < reg → reg ≤ 1 → reg ^ (1 / 4 : ℝ) < H → reg ^ (1 / 4 : ℝ) ≤ τ / 4 →
      reg ^ (7 / 4 : ℝ) ≤ reg ^ (1 / 4 : ℝ) / 4 →
      6 * r * reg ^ (1 / 4 : ℝ) ≤ τ * (reg ^ (1 / 16 : ℝ) / 20) →
      6 * r * reg ^ (7 / 4 : ℝ) ≤ τ * (reg ^ (4 / 5 : ℝ) / 2) →
      confinementRange v ≤ reg ^ (4 / 5 : ℝ) → confinementRange v ≤ r →
      confinementRange v + 2 * reg ^ (4 / 5 : ℝ) ≤ 2 * r →
      confinementRange v + 2 * (reg ^ (1 / 16 : ℝ) / 10) < clearance →
      ∀ (quality : ℝ≥0∞),
      (∀ A A' : OAI.HardSphere.GaussianPacking.Point, openArmLiftedNorm (A' - A) ≤ 6 * r →
        OAI.HardSphere.Bridge.law (deletionArmGood τ (2 * H) A A' r reg (confinementRange v))ᶜ ≤ quality) →
      ENNReal.ofReal η ≤ 1 - (quality + s.openRootUnaryBathLoss reg visitors) →
      ∀ (q : ℝ) (z : s.OpenRootFreezeRecord t.root t.frozen) (ξ : Torus b.side),
      s.rootRecordAnchor t 0 z ∈ torusMeshCell b.side site →
      torusDistance b.side (s.rootRecordAnchor t 0 z) (s.rootRecordAnchor t 1 z) ≤ r →
      s.OpenRootFrozenPiecePinsFit t 0 0 r reg clearance cap visitors fill z →
      (s.openRootPositiveBranchWeight t v ξ ξ r reg clearance cap visitors fill q t.selection z).toReal ≠ 0 →
      ∀ fixed : Finset s.Active, fixed ⊆ Finset.univ.erase t.root →
        let f := s.warmRootFixedUnaryWeight t v r reg clearance cap visitors fill fixed z
        Integrable f volume ∧ 0 < ∫ x, f x ∧ ∀ x, deletionNormalizedDensity volume f x ≤ M / r ^ 3 := by
  obtain ⟨M, hM, hEnv⟩ := exists_uniform_warmRootFixedUnaryEnvelope ha hb₀ hη (half_pos hd₀)
  refine ⟨M, hM, ?_⟩
  intro b k s t hExt hArm v r reg clearance cap visitors fill m n hm hn site w hw₀ hw hs hsr hWidth
    τ H width δ hTime hTime' hSize hVolume hδ hSide hu hu₁ hBuffer hCap hFine hCoarseDrift hFineDrift
    hRange hRoom hδRoom hGap quality hQuality hBudget q z ξ hHome hClose hFit hPos fixed hFixed f
  let U := torusTerminalCube b.side site w (fun _ ↦ ⟨0, hn⟩)
  let cell : Fin 3 → Fin n := fun _ ↦ ⟨0, hn⟩
  let anchor := fun d ↦ s.rootRecordAnchor t d z
  let ids := s.warmTerminalEndpointExclusionIds t r reg clearance cap visitors fill z
  let center := s.warmTerminalEndpointExclusionCenter t r reg clearance cap visitors fill z
  have hr : 0 < r := hWidth.symm ▸ div_pos b.side.property (Nat.cast_pos.mpr hm)
  have hU : MeasurableSet U := measurableSet_torusTerminalCube b.side site w cell
  have hW : (volume : Measure (Torus b.side)).real U = width ^ 3 :=
    volumeReal_torusTerminalCube b.side hm hn site cell hw₀ hw
  have hV : d₀ * r ^ 3 ≤ (volume : Measure (Torus b.side)).real U := hW.symm ▸ hVolume
  have hU₀ : (volume : Measure (Torus b.side)) U ≠ 0 := by
    intro hZero
    have hPositive : 0 < (volume : Measure (Torus b.side)).real U := (by positivity : 0 < d₀ * r ^ 3).trans_le hV
    simp only [measureReal_def, hZero, ENNReal.toReal_zero, lt_self_iff_false] at hPositive
  have hNear (i : Fin 2) (x : Torus b.side) (hx : x ∈ U) : torusDistance b.side (anchor i) x ≤ 4 * r := by
    rw [hWidth]
    exact terminalCube_retainedAnchors_distance_le b.side hm hn site cell hw₀ hw.le anchor hHome
      (hClose.trans hWidth.le) i x hx
  have hCount := s.card_warmTerminalNearbyEndpointExclusions_le t r reg clearance cap visitors fill v z ξ 0 q
    hPos hFit hr (le_refl r)
  have hPermitted := s.warmTerminalEndpointPermitted_of_local_count t r reg clearance cap visitors fill z hU hU₀
    (anchor 0) hs hsr (fun x hx ↦ (hNear 0 x hx).trans (by linarith only [hr])) hCount
  let G := deletionRetainedFixedAllowed b.side ids center clearance ∩ U
  obtain ⟨hG, hGA, hClear, hGV⟩ := hPermitted
  have hVol : d₀ / 2 * r ^ 3 ≤ (volume : Measure (Torus b.side)).real G := by
    rw [show d₀ / 2 = (1 / 2 : ℝ) * d₀ by ring]
    have hHalf : 1 / 2 ≤ (terminalEndpointMeasure volume U G).toReal := by
      have hδ' : 1 / 2 ≤ 1 - δ := by linarith only [hδ]
      refine hδ'.trans ?_
      rw [hW] at hGV
      exact hGV
    exact volumeReal_ge_of_terminalEndpointMeasure b.side hG (fun _ h ↦ (hGA h).2) hr hd₀ (by norm_num) hV hHalf
  have hAllowed : G ⊆ deletionRetainedFixedAllowed b.side fixed (s.openRootDeletionCenter t z) clearance := by
    intro x hx
    have h := (hGA hx).1
    simp only [deletionRetainedFixedAllowed, Set.mem_compl_iff, Set.mem_iUnion, not_exists] at h ⊢
    exact fun i hi ↦ h i (hFixed hi)
  refine hEnv b k s t v r reg clearance cap visitors fill hr hTime hTime' hSize z fixed G hG hAllowed hVol ?_
  intro d x hx
  have hNear' := hNear d x (hGA hx).2
  have hNear₆ := hNear'.trans (by linarith only [hr] : 4 * r ≤ 6 * r)
  have hPos' := s.warmTransportRootArmKernel_ne_zero_of_branch t v r reg clearance cap visitors fill q z ξ hPos d
  refine ⟨hNear', s.warmTransportRootArmKernel_directLower_of_permitted t v r reg clearance cap visitors fill z d
    ξ x hPos' hFit hNear₆ (hClear x hx d) hu hu₁ hr hSide hBuffer hCap hFine hCoarseDrift hFineDrift
      hRange hRoom hδRoom hGap quality (ENNReal.ofReal η) (ENNReal.ofReal_pos.mpr hη) ?_ hBudget⟩
  apply hQuality
  rw [openArmLiftedNorm_terminalChart_sub, localTorusPositionProject_lift]
  exact hNear₆

end
end BoseEinstein
