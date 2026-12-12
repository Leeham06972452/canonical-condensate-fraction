import BoseEinstein.WarmTransportUniformUnaryEnvelope

/-! The side-uniform unary envelope on the actual canonical crossed remainder law. -/

namespace BoseEinstein

open Filter MeasureTheory Set MarkedSegment OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal

open private crossedRootAnchor from BoseEinstein.OpenArmWholePeriodCanonicalTerminalProfile

noncomputable section

set_option maxHeartbeats 2700000 in
/-- A positive warm terminal assignment on the actual remainder has a
uniform normalized unary envelope. Width and quality are checked on the
same physical cube and the constant is chosen before all branch data. -/
theorem exists_uniform_ae_warmCanonicalUnaryEnvelope {a b₀ η d₀ : ℝ}
    (ha : 0 < a) (hb₀ : 0 < b₀) (hη : 0 < η) (hd₀ : 0 < d₀) :
    ∃ M > 0, ∀ (b : Box) (T : Temperature) (k : ℕ) (v : Interaction)
      (r reg clearance : ℝ) (cap visitors : ℕ) (α q : ℝ)
      {m n : ℕ}, 0 < m → 0 < n → ∀ (site : Fin 3 → Fin m) {w : ℝ},
      0 ≤ w → w < 1 / 2 → 0 ≤ clearance → clearance ≤ r → r = torusMeshWidth b.side m →
      let τ := wholePeriodSegmentDuration T k / 2
      let H := (wholePeriodCanonicalHalfTime T).val
      let home := torusMeshCell b.side site
      let δ := ((4 * visitors + cap : ℕ) : ℝ) * (4 * Real.pi * clearance ^ 3) /
        torusTerminalCubeWidth b.side m n w ^ 3
      a * r ^ 2 ≤ τ → τ ≤ b₀ * r ^ 2 → τ ≤ b.side.val ^ 2 →
      d₀ * r ^ 3 ≤ torusTerminalCubeWidth b.side m n w ^ 3 → δ ≤ 1 / 2 → 22 * r ≤ b.side.val / 2 →
      0 < reg → reg ≤ 1 → reg ^ (1 / 4 : ℝ) < H → reg ^ (1 / 4 : ℝ) ≤ τ / 4 →
      reg ^ (7 / 4 : ℝ) ≤ reg ^ (1 / 4 : ℝ) / 4 →
      6 * r * reg ^ (1 / 4 : ℝ) ≤ τ * (reg ^ (1 / 16 : ℝ) / 20) →
      6 * r * reg ^ (7 / 4 : ℝ) ≤ τ * (reg ^ (4 / 5 : ℝ) / 2) →
      confinementRange v ≤ reg ^ (4 / 5 : ℝ) → confinementRange v ≤ r →
      confinementRange v + 2 * reg ^ (4 / 5 : ℝ) ≤ 2 * r →
      confinementRange v + 2 * (reg ^ (1 / 16 : ℝ) / 10) < clearance →
      ∀ (quality : ℝ≥0∞),
      (∀ a a' : OAI.HardSphere.GaussianPacking.Point, openArmLiftedNorm (a' - a) ≤ 6 * r →
        OAI.HardSphere.Bridge.law (deletionArmGood τ (2 * H) a a' r reg (confinementRange v))ᶜ ≤ quality) →
      ENNReal.ofReal η ≤ 1 - (quality +
        DeletionArmBathGeometry.bathLoss H ((visitors : ℝ) * ((2 * halfPieces k : ℕ) : ℝ)) reg) →
      ∀ᵐ z ∂wholePeriodCanonicalRemainderReference b T k v α,
        let p := wholePeriodCanonicalRecordRepresentative b T k z.1
        ∀ (l : p.Left) (c : p.Right) (ξ : Torus b.side),
          let s := p.crossedStitch l c
          let t := p.crossedTag l c
          let f := p.stitch.canonicalFreezeFill p.tag.root
          let w := warmTerminalCrossedRecord p l c z.2
          z.2 ∈ wholePeriodCanonicalRetainedRootSet b T k r p l c home →
          (s.openRootPositiveBranchWeight t v ξ ξ r reg clearance cap visitors f q t.selection w).toReal ≠ 0 →
          ∀ fixed : Finset s.Active, fixed ⊆ Finset.univ.erase t.root →
            let W := s.warmRootFixedUnaryWeight t v r reg clearance cap visitors f fixed w
            Integrable W volume ∧ 0 < ∫ x, W x ∧
              ∀ x, deletionNormalizedDensity volume W x ≤ M / r ^ 3 := by
  obtain ⟨M, hM, hEnv⟩ := exists_uniform_warmRootFixedUnaryEnvelope ha hb₀ hη (half_pos hd₀)
  refine ⟨M, hM, ?_⟩
  intro b T k v r reg clearance cap visitors α q m n hm hn site w hw₀ hw hs hsr hWidth τ H home δ
    hTime hTime' hSize hVolume hδ hSide hu hu₁ hBuffer hCap hFine hCoarseDrift hFineDrift hRange hRoom hδRoom hGap
    quality hQuality hBudget
  have hr : 0 < r := hWidth.symm ▸ div_pos b.side.property (Nat.cast_pos.mpr hm)
  let cell : Fin 3 → Fin n := fun _ ↦ ⟨0, hn⟩
  let U := torusTerminalCube b.side site w cell
  have hV : d₀ * r ^ 3 ≤ (volume : Measure (Torus b.side)).real U := by
    rw [volumeReal_torusTerminalCube b.side hm hn site cell hw₀ hw]
    exact hVolume
  have hPrior := ae_warmTerminalCrossedPiecePinsFit_of_priors b T k v r reg clearance cap visitors α
    (fun p l c ↦ warmTerminalCrossedPrior_piecePins_fit_ae p l c r reg clearance cap visitors)
  have hPermitted := ae_warmTerminalPermittedCube_of_priors b T k v r reg clearance cap visitors
    α q hm hn site cell hw₀ hw hs hWidth (hsr.trans hWidth.le)
    (fun p l c ↦ warmTerminalCrossedPrior_piecePins_fit_ae p l c r reg clearance cap visitors)
  filter_upwards [hPrior, hPermitted] with z hFit hPerm
  intro p l c ξ s t f w hRet hPos fixed hFixed W
  obtain ⟨hG,hGA,hClear,hGV⟩ := hPerm l c ξ hRet hPos
  let G := deletionRetainedFixedAllowed b.side
    (s.warmTerminalEndpointExclusionIds t r reg clearance cap visitors f w)
    (s.warmTerminalEndpointExclusionCenter t r reg clearance cap visitors f w) clearance ∩ U
  have hVol : d₀ / 2 * r ^ 3 ≤ (volume : Measure (Torus b.side)).real G := by
    rw [show d₀ / 2 = (1 / 2 : ℝ) * d₀ by ring]
    exact volumeReal_ge_of_terminalEndpointMeasure b.side hG (fun _ h ↦ (hGA h).2) hr hd₀ (by norm_num)
      hV ((by linarith only [hδ] : (1 / 2 : ℝ) ≤ 1 - δ).trans hGV)
  have hAllowed : G ⊆ deletionRetainedFixedAllowed b.side fixed (s.openRootDeletionCenter t w) clearance := by
    intro x hx
    have h := (hGA hx).1
    simp only [deletionRetainedFixedAllowed, Set.mem_compl_iff, Set.mem_iUnion, not_exists] at h ⊢
    exact fun i hi ↦ h i (hFixed hi)
  have hKeep : crossedRootAnchor b T k p l c 0 z.2 ∈ home ∧
      torusDistance b.side (crossedRootAnchor b T k p l c 0 z.2) (crossedRootAnchor b T k p l c 1 z.2) ≤ r := hRet
  have hNear := terminalCube_retainedAnchors_distance_le b.side hm hn site cell hw₀ hw.le
    (fun i ↦ crossedRootAnchor b T k p l c i z.2) hKeep.1 (hKeep.2.trans hWidth.le)
  have hDuration : s.armDuration.val = τ := p.armDuration_eq_halfSegment
  have hHalf : s.halfTime.val = H := rfl
  refine hEnv b k s t v r reg clearance cap visitors f hr (hDuration.symm ▸ hTime)
    (hDuration.symm ▸ hTime') (hDuration.symm ▸ hSize) w fixed G hG hAllowed hVol ?_
  intro i x hx
  have hNear' : torusDistance b.side (s.rootRecordAnchor t i w) x ≤ 4 * r := by
    rw [hWidth]
    exact hNear i x (hGA hx).2
  refine ⟨hNear', ?_⟩
  have hNear₆ := hNear'.trans (by linarith only [hr] : 4 * r ≤ 6 * r)
  have hPos' := s.warmTransportRootArmKernel_ne_zero_of_branch t v r reg clearance cap visitors f q w ξ hPos i
  apply s.warmTransportRootArmKernel_directLower_of_permitted t v r reg clearance cap visitors f w i ξ x hPos'
    (hFit l c) hNear₆ (hClear x hx i) hu hu₁ hr hSide
    (by rw [hHalf]; exact hBuffer) (by rw [hDuration]; exact hCap) hFine
    (by rw [hDuration]; exact hCoarseDrift) (by rw [hDuration]; exact hFineDrift) hRange hRoom hδRoom hGap
    quality (ENNReal.ofReal η) (ENNReal.ofReal_pos.mpr hη)
  · rw [hHalf, hDuration]
    apply hQuality
    rw [openArmLiftedNorm_terminalChart_sub, localTorusPositionProject_lift]
    exact hNear₆
  · unfold OpenArmWholePeriodStitch.openRootUnaryBathLoss
    rw [hHalf]
    exact hBudget

end
end BoseEinstein
