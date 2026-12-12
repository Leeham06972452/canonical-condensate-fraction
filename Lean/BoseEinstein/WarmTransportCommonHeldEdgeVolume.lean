import BoseEinstein.WarmTransportCommonAcceptedSecondMoment
import BoseEinstein.WarmTransportPermittedSiteUnaryLower
import BoseEinstein.WarmTransportHeldSiteEnvelopeScales

/-! The fitted held representatives supply every adjacent common edge at once. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open Filter GoodSiteRouting MeasureTheory ProbabilityTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal

open private warmTransportReroot_anchor_eq from BoseEinstein.WarmTransportHeldUnaryFittedReroot
open private warmTransportHeldUnary_integral_pos from BoseEinstein.WarmTransportHeldUnaryMarginal

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1400000
attribute [local irreducible] torusDistance warmTransportOrderedNormalizedUnary

variable {b : Box} {k n N : ℕ} (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)
  (all : Fin (n + 1) ↪ s.Active) (hAll : t.root ∉ deletionOrderedRouteSupport all)
  (hFrozen : Disjoint (deletionOrderedRouteSupport all) t.frozen)
  [Fintype s.Exposed] [Fintype s.Exterior] [DiscreteMeasurableSpace s.Arm]
  (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm)

local notation "X" => Torus b.side
local notation "I" => Fin (n + 1)
local notation "Held" => s.WarmTransportOrderedHeld t all hAll
local notation "F" => t.frozen
local notation "G" => deletionOrderedRouteSupport all
local notation "EA" => s.warmTransportOrderedClosedRoute t all hAll
local notation "anchor" => s.warmTransportOrderedIncomingAnchor t all hAll hFrozen
local notation "raw" => s.warmTransportOrderedClosedRouteUnary t all hAll v r reg clearance cap visitors fill hFrozen
local notation "norm" => s.warmTransportOrderedNormalizedUnary t v r reg clearance cap visitors fill all hAll hFrozen
local notation "ρ" => Measure.pi (fun _ : I ↦ (volume : Measure X))
local notation "ν" => s.warmTransportOrderedHeldMeasure t all hAll
local notation "w" => s.warmTransportOrderedClosedRouteWeight t all hAll v r reg clearance cap visitors fill
local notation "bad" => fun x y ↦ torusDistance b.side x y ≤ clearance

/-- Fitted local lower bound as used by the held route construction. -/
def WarmTransportPermittedRouteLower (N : ℕ) (low : ℝ) : Prop :=
  ∀ (t' : s.FreeRootTag) (_hMoving : t'.root ∈ G) (home source : Child N),
    home = source ∨ (periodicGrid N).Adj home source →
    ∀ (z : s.OpenRootFreezeRecord t'.root t'.frozen) (ξ : X) (q : ℝ),
    s.rootRecordAnchor t' 0 z ∈ torusMeshCell b.side home →
    torusDistance b.side (s.rootRecordAnchor t' 0 z) (s.rootRecordAnchor t' 1 z) ≤ r →
    s.OpenRootFrozenPiecePinsFit t' 0 0 r reg clearance cap visitors fill z →
    (s.openRootPositiveBranchWeight t' v ξ ξ r reg clearance cap visitors fill q t'.selection z).toReal ≠ 0 →
    (0 < ∫ y, s.warmRootFixedUnaryWeight t' v r reg clearance cap visitors fill (Finset.univ \ G) z y) →
    ∀ x ∈ torusMeshCell b.side source,
    x ∈ deletionRetainedFixedAllowed b.side
      (s.warmTerminalEndpointExclusionIds t' r reg clearance cap visitors fill z)
      (s.warmTerminalEndpointExclusionCenter t' r reg clearance cap visitors fill z) clearance →
    low ≤ deletionNormalizedDensity volume
      (s.warmRootFixedUnaryWeight t' v r reg clearance cap visitors fill (Finset.univ \ G) z) x

/-- With one fitted retained representative, every neighboring pair of
physical labels has a common target of at least half a cell. The estimate
is simultaneous and does not pay anything proportional to route length. -/
theorem ae_warmTransportCommonEdgeAllowed_volume_ge
    (hSelected : ∀ j : RemainingArm F, t.selection j = true → j.val.1 ∉ G)
    (q : ℝ) {sites : Set X} (hSites : MeasurableSet sites)
    (hN : 0 < N) (hWidth : r = torusMeshWidth b.side N) (hs : 0 ≤ clearance) (hsr : clearance ≤ r)
    {low : ℝ} (hLow : s.WarmTransportPermittedRouteLower all v r reg clearance cap visitors fill N low)
    (hSmall : ((2 * (4 * visitors + cap) : ℕ) : ℝ) * (4 * Real.pi * clearance ^ 3) ≤ r ^ 3 / 2) :
    let μ := (deletionExteriorMeasure ν ρ (w q)).restrict (s.warmTransportClosedRetainedHeldEvent t all hAll r sites)
    ∀ᵐ a ∂μ, ∀ i j : I,
      let home i := torusRouteHome b.side hN (anchor a i)
      (periodicGrid N).Adj (home i) (home j) →
      r ^ 3 / 2 ≤ (volume : Measure X).real (s.warmTransportCommonEdgeAllowed t all hAll hFrozen
        v r reg clearance cap visitors fill (home i) i j low a) := by
  intro μ
  have hr : 0 < r := hWidth.symm ▸ div_pos b.side.property (Nat.cast_pos.mpr hN)
  have hFit := s.ae_warmTransportHeld_exists_fitted_home_reroots t all hAll hFrozen v r reg clearance cap visitors fill
    hSelected q univ sites hSites
  have hPart := s.ae_warmTransportHeldGibbs_partition_pos t all hAll hFrozen v r reg clearance cap visitors fill hSelected q
  filter_upwards [hFit, ae_restrict_of_ae hPart] with a ha hPos
  obtain ⟨u, hu⟩ := ha
  intro i j home hAdj
  let p := (EA).symm (a, u)
  let label (d : Fin 2) := if d = 0 then i else j
  let tag (d : Fin 2) := s.warmTransportHeldFreeRoot t all hFrozen hSelected (label d)
  let obs (d : Fin 2) := s.splitRootFreezeRecord F (all (label d)) p
  let ids d := s.warmTerminalEndpointExclusionIds (tag d) r reg clearance cap visitors fill (obs d).1
  let cen d := s.warmTerminalEndpointExclusionCenter (tag d) r reg clearance cap visitors fill (obs d).1
  let A d := s.rootRecordAnchor (tag d) 0 (obs d).1
  have hTag (d : Fin 2) :
      torusDistance b.side (A d) (s.rootRecordAnchor (tag d) 1 (obs d).1) ≤ r ∧
      s.OpenRootFrozenPiecePinsFit (tag d) 0 0 r reg clearance cap visitors fill (obs d).1 ∧
      (s.openRootPositiveBranchWeight (tag d) v (obs d).2 (obs d).2 r reg clearance cap visitors fill q
        (tag d).selection (obs d).1).toReal ≠ 0 :=
    (hu (label d) (by simp [warmTransportOrderedHomeLabels])).2
  have hAnchor (d : Fin 2) : A d = anchor a (label d) :=
    (warmTransportReroot_anchor_eq s t all hFrozen hSelected p (label d) 0).trans
      (s.warmTransportOrderedIncomingAnchor_eq_physical t all hAll hFrozen a u (label d)).symm
  have hCell (d : Fin 2) : A d ∈ torusMeshCell b.side (home (label d)) := by
    rw [hAnchor d]
    exact mem_torusRouteHome _ hN _
  have hAdj' (d : Fin 2) : home (label d) = home i ∨ (periodicGrid N).Adj (home (label d)) (home i) := by
    fin_cases d
    · exact Or.inl rfl
    · exact Or.inr hAdj.symm
  have hNear (d : Fin 2) (x : X) (hx : x ∈ torusMeshCell b.side (home i)) :
      torusDistance b.side (A d) x ≤ 6 * torusMeshWidth b.side N := by
    have h := (retainedAnchors_distance_le_of_mem_home_or_face b.side hN (hCell d) hx (hAdj' d)
      (hWidth ▸ (hTag d).1)).1
    linarith only [hr, hWidth, h]
  have hCap (d : Fin 2) : ((ids d).filter fun l ↦
      torusDistance b.side (A d) (cen d l) ≤ 7 * torusMeshWidth b.side N).card ≤ 4 * visitors + cap := by
    rw [← hWidth]
    exact s.card_warmTerminalNearbyEndpointExclusions_le (tag d) r reg clearance cap visitors fill v
      (obs d).1 (obs d).2 0 q (hTag d).2.2 (hTag d).2.1 hr (le_refl r)
  have hLow' (d : Fin 2) (x : X) (hx : x ∈ torusMeshCell b.side (home i))
      (hx' : x ∈ deletionRetainedFixedAllowed b.side (ids d) (cen d) clearance) : low ≤ norm (label d) (a, x) := by
    have hRaw := s.warmTransportOrderedUnary_eq_rerooted_fixed t all hAll hFrozen v r reg clearance cap visitors fill
      hSelected a u (label d)
    have hIntegral := warmTransportHeldUnary_integral_pos s t all hAll hFrozen v r reg clearance cap visitors fill a
      (label d) hPos
    have hInt : 0 < ∫ y, s.warmRootFixedUnaryWeight (tag d) v r reg clearance cap visitors fill (Finset.univ \ G) (obs d).1 y := by
      rw [← hRaw]
      exact hIntegral
    have h := hLow (tag d) (deletionOrderedRouteLabels all (label d)).property (home (label d)) (home i)
      (hAdj' d) (obs d).1 (obs d).2 q (hCell d) (hTag d).1 (hTag d).2.1 (hTag d).2.2 hInt x hx hx'
    unfold warmTransportOrderedNormalizedUnary
    rwa [← hRaw] at h
  have hVolume := s.warmTransportCommonEdgeAllowed_volume_ge_of_localCaps t all hAll hFrozen v r reg clearance
    cap visitors fill (home i) label low a hN hs (hWidth ▸ hsr) cen ids A (fun _ ↦ 4 * visitors + cap)
    hNear hCap hLow' (by rw [← hWidth]; simpa only [two_mul] using hSmall)
  exact hWidth.symm ▸ hVolume

/-- The measured retained stratum simultaneously supplies the actual
Gibbs reference, the global unary envelope, and all common-edge volumes.
The lower envelope can be chosen before dilution from the physical clock
and regularity estimates. -/
theorem ae_warmTransportCommonHeldOverlapInputs
    (hSelected : ∀ j : RemainingArm F, t.selection j = true → j.val.1 ∉ G)
    (q : ℝ) {sites : Set X} (hSites : MeasurableSet sites)
    (hN : 0 < N) (hWidth : r = torusMeshWidth b.side N) (hs : 0 ≤ clearance) (hsr : clearance ≤ r)
    {low upper : ℝ} (hLow : s.WarmTransportPermittedRouteLower all v r reg clearance cap visitors fill N low)
    (hSmall : ((2 * (4 * visitors + cap) : ℕ) : ℝ) * (4 * Real.pi * clearance ^ 3) ≤ r ^ 3 / 2)
    (κ : Kernel Held (I → X)) :
    let μ := (deletionExteriorMeasure ν ρ (w q)).restrict (s.warmTransportClosedRetainedHeldEvent t all hAll r sites)
    κ =ᵐ[μ] deletionExteriorConditional ρ (w q) →
    (∀ j : Child N, ∀ᵐ a ∂μ, ∀ i ∈ s.warmTransportOrderedHomeLabels t all hAll hFrozen
      (torusMeshCell b.side j) a, ∀ z, norm i (a, z) ≤ upper / r ^ 3) →
    ∀ᵐ a ∂μ,
      κ a = (ρ).withDensity (fun u ↦ ENNReal.ofReal (deletionNormalizedDensity ρ
        (deletionCompleteGibbsWeight bad (raw a)) u)) ∧
      (0 < ∫ u, deletionCompleteGibbsWeight bad (raw a) u ∂ρ) ∧
      (∀ i z, norm i (a, z) ≤ upper / r ^ 3) ∧
      ∀ i j : I, let home i := torusRouteHome b.side hN (anchor a i)
        (periodicGrid N).Adj (home i) (home j) →
        r ^ 3 / 2 ≤ (volume : Measure X).real (s.warmTransportCommonEdgeAllowed t all hAll hFrozen
          v r reg clearance cap visitors fill (home i) i j low a) := by
  intro μ hκ hUpper
  have hAllUpper := ae_all_iff.mpr hUpper
  have hPart := s.ae_warmTransportHeldGibbs_partition_pos t all hAll hFrozen v r reg clearance cap visitors fill hSelected q
  have hExact := s.warmTransportOrderedClosedRouteConditional_ae_eq_gibbs t all hAll v r reg clearance cap visitors fill
    hFrozen hSelected q
  have hVolume := s.ae_warmTransportCommonEdgeAllowed_volume_ge t all hAll hFrozen v r reg clearance cap visitors fill
    hSelected q hSites hN hWidth hs hsr hLow hSmall
  filter_upwards [hκ, ae_restrict_of_ae hPart, ae_restrict_of_ae hExact, hAllUpper, hVolume]
    with a hVer ha hLaw hUpperA hVol
  refine ⟨hVer.trans hLaw, ha, fun i z ↦ ?_, hVol⟩
  let j := torusRouteHome b.side hN (anchor a i)
  exact hUpperA j i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, mem_torusRouteHome b.side hN (anchor a i)⟩) z

/-- The uniform direct Gaussian lower for physical fitted reroots gives the
local premise of the common-edge construction on every admissible mesh. -/
theorem exists_uniform_warmTransportPermittedRouteLower {a b₀ η : ℝ}
    (ha : 0 < a) (hb₀ : 0 < b₀) (hη : 0 < η) :
    ∃ c > 0, ∀ (b : Box) (k : ℕ) (s : OpenArmWholePeriodStitch b k)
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
        ∀ {n : ℕ} (all : Fin (n + 1) ↪ s.Active),
          s.WarmTransportPermittedRouteLower all v r reg clearance cap visitors fill N (c / r ^ 3) := by
  obtain ⟨c, hc, hLower⟩ := exists_uniform_warmTransportPermittedSiteUnaryLower ha hb₀ hη
  refine ⟨c, hc, ?_⟩
  intro b k s iExt iArm v r reg clearance cap visitors fill τ H hTime hTime' hSize hSide hu hu₁ hBuffer hCap hFine
    hCoarseDrift hFineDrift hRange hRangeRoom hRoom hGap quality hQuality hBudget N hN hWidth n all
    t hMoving home source hAdj z ξ q hHome hRet hFit hPos hMass x hx hx'
  have hSubset : Finset.univ \ deletionOrderedRouteSupport all ⊆ Finset.univ.erase t.root := by
    intro i hi
    exact Finset.mem_erase.mpr ⟨fun he ↦ (Finset.mem_sdiff.mp hi).2 (he.symm ▸ hMoving),Finset.mem_univ _⟩
  exact hLower b k s t v r reg clearance cap visitors fill hTime hTime' hSize hSide hu hu₁ hBuffer hCap hFine
    hCoarseDrift hFineDrift hRange hRangeRoom hRoom hGap quality hQuality hBudget hN hWidth home source hAdj
    z ξ q hHome hRet hFit hPos _ hSubset hMass x hx hx'

end
end BoseEinstein.OpenArmWholePeriodStitch
