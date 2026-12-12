import BoseEinstein.CanonicalSubperiodTerminalNativeAcceptedRectangle

/-! # Physical arm estimates on the actual measured terminal cells -/
namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set GoodSiteRouting OpenArmFreezeContext
open scoped Classical ENNReal

noncomputable section

variable (b : Box) (j : CanonicalSubperiodPairStratum b)
  (v : Interaction) (l : ℝ) {r : ℝ} (hr : 0 < r)
  (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
  (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
  (fill : SubperiodSplitArm b)

local notation "F" => Subtype.val (Sigma.fst (Sigma.fst j))
local notation "s" => Sigma.snd (Sigma.fst j)
local notation "D" => subperiodSplitRecordedMarkSet b F s
local notation "τ" => canonicalRecordedAnchorRepresentative D (Sigma.fst (Sigma.snd j))
local notation "σ" => canonicalRecordedAnchorRepresentative D (Sigma.fst (Sigma.snd (Sigma.snd j)))
local notation "pairing" => Sigma.snd (Sigma.snd (Sigma.snd j))
local notation "initial" => canonicalRepresentativeFreeAnchors D τ
local notation "ac" => Equiv.symm (canonicalFreeAssignmentPairNames D τ σ) (pairing, initial)
local notation "Pos" => Torus b.side
local notation "Obs" => SubperiodFrozenMarkExterior b F
local notation "Live" => {i : Fin b.particles // i ∉ F}
local notation "R[" c "]" => canonicalSubperiodPairCellNamedRetained b j initial c
local notation "out[" c "]" => canonicalSubperiodPairCellExteriorEquiv b j initial c
local notation "record" => canonicalSubperiodArmRecord b F
local notation "freeze" => canonicalSubperiodFreezeData b r radius regularity clearance anchorCap visitorCap
local notation "density" => canonicalSubperiodRecordedArmDensity b v hr (Subtype.val (Prod.fst ac))
  (Subtype.val (Prod.snd ac)) Finset.univ F radius regularity clearance anchorCap visitorCap baseline fill
local notation "anchor" => canonicalSubperiodRouteArmAnchor b (Subtype.val (Prod.fst ac))
  (Subtype.val (Prod.snd ac)) F
local notation "marginal" => canonicalSubperiodTerminalCellMarginal v l hr radius regularity clearance
  anchorCap visitorCap baseline fill

set_option maxHeartbeats 1900000 in
/-- The actual measured native marginal retains the full observed
anchor, assignment and terminal mark pin identities. -/
theorem canonicalSubperiodTerminalCellMarginal_observedPins_ae
    (hl : 0 < l) (hSide : r ≤ b.side.val ^ 2) (cutoff : ℝ) {m : ℕ} (hm : 0 < m)
    (c : CanonicalSubperiodPairCellCode b j m) :
    ∀ᵐ p ∂marginal cutoff hm ⟨j, c⟩,
      SubperiodObservedFrozenPins freeze ac.1.val ac.2.val F (record ((out[c].symm p).1, 0)) := by
  let E := out[c]
  let cells := canonicalSubperiodPairCellNamedCells b j initial c
  let η := marginal cutoff hm ⟨j, c⟩
  let R := R[c]
  let M := canonicalSubperiodClosedSelectionSummand b v l hr ac.1.val ac.2.val F radius regularity clearance
    anchorCap visitorCap baseline fill cutoff s
  let P := canonicalSubperiodCommonCellLaw b v l hr ac.1.val ac.2.val F radius regularity clearance
    anchorCap visitorCap baseline fill cutoff s cells
  let T := splitOpenArmRecordedPositions (Z := Obs) (X := Pos) R
  let ξ := P.map (Prod.fst ∘ T)
  let B : Set (Obs × ({i : Live // i ∉ R} → Pos)) :=
    {e | canonicalSubperiodPhysicalCompactPairs b j (torusMeshWidth b.side m) e.1 = c.1}
  obtain ⟨_, _, _, hMap, _⟩ := canonicalSubperiodPairCellLaw_disintegrates b j v l hr radius regularity
    clearance anchorCap visitorCap baseline fill hl hSide cutoff hm c
  have hη : η = (ξ.restrict B).map E := hMap
  let g (p : Obs × (Live → Pos)) := ENNReal.ofReal ((canonicalSubperiodCutoffEndpointModel b v hr
    ac.1.val ac.2.val F radius regularity clearance anchorCap visitorCap baseline fill p.1).selectionWeight cutoff s p.2)
  have hg : Measurable g := (measurable_canonicalSubperiodCutoffSelectionWeight b v hr ac.1.val ac.2.val F
    radius regularity clearance anchorCap visitorCap baseline fill cutoff s).ennreal_ofReal
  have hLe : ξ.restrict B ≤ M.map (Prod.fst ∘ T) :=
    Measure.restrict_le_self.trans (Measure.map_mono (Measure.restrict_le_self (μ := M))
      (measurable_fst.comp T.measurable))
  have hSupp := canonicalSubperiodRouteEnvironment_completion_ae b v hr ac.1.val ac.2.val F radius regularity
    clearance anchorCap visitorCap baseline fill hl R g hg
  change ∀ᵐ p ∂η, SubperiodObservedFrozenPins freeze ac.1.val ac.2.val F (record ((E.symm p).1, 0))
  rw [hη, E.measurableEmbedding.ae_map_iff]
  filter_upwards [(ae_mono hLe) hSupp] with e he
  rw [E.symm_apply_apply]
  exact he.1


/-- The physical upper and local lower bounds on the actual native
conditional arm factors. -/
def CanonicalSubperiodTerminalNativeArmDensityBounds
    (cutoff lower upper : ℝ) {m : ℕ} (hm : 0 < m) (c : CanonicalSubperiodPairCellCode b j m) : Prop :=
  ∀ᵐ p ∂marginal cutoff hm ⟨j, c⟩,
    let e := (out[c]).symm p
    (∀ (i : R[c]) d z, density (canonicalSubperiodRouteArm b F i.val d) (e.1, z) ≤
      ENNReal.ofReal (upper / radius ^ 3)) ∧
    ∀ (i : R[c]) d z, z ∈ canonicalSubperiodFixedAllowed b F clearance e.1 →
      torusDistance b.side (anchor e.1 i.val d) z ≤ 4 * radius →
      ENNReal.ofReal (lower / radius ^ 3) ≤ density (canonicalSubperiodRouteArm b F i.val d) (e.1, z)

set_option maxHeartbeats 2200000 in
/-- The same physical arm bounds hold on every native cell and in every
box with the prescribed dimensionless heat-time interval. Their bath
constants are independent of the frozen record, the physical pairing,
and the choice of the dimensionless duration interval. -/
theorem exists_uniform_canonicalSubperiodTerminalNativeArmDensityBounds_fixedBath :
    ∃ (c₀ : ℝ) (M₀ : ℝ≥0∞), 0 < c₀ ∧ M₀ < ∞ ∧
      ∀ {a₀ b₀ : ℝ}, 0 < a₀ → 0 < b₀ → ∃ lower upper : ℝ, 0 < lower ∧ 0 < upper ∧
      ∀ (b : Box) (v : Interaction) (l : ℝ) {r : ℝ} (hr : 0 < r)
        (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
        (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
        (fill : SubperiodSplitArm b) {period timeScale},
        SubperiodRouteBathBounds b v r radius regularity clearance visitorCap period timeScale c₀ M₀ →
        a₀ * radius ^ 2 ≤ r → r ≤ b₀ * radius ^ 2 →
        ∀ (_hl : 0 < l) (_hSide : r ≤ b.side.val ^ 2) (cutoff : ℝ) {m : ℕ} (hm : 0 < m)
          (j : CanonicalSubperiodPairStratum b) (c : CanonicalSubperiodPairCellCode b j m),
          CanonicalSubperiodTerminalNativeArmDensityBounds b j v l hr radius regularity
            clearance anchorCap visitorCap baseline fill cutoff lower upper hm c := by
  obtain ⟨c₀, M₀, hc, hM, hArm⟩ := exists_uniform_canonicalSubperiodRouteArm_scaleBounds_fixedBath
  refine ⟨c₀, M₀, hc, hM, ?_⟩
  intro a₀ b₀ ha hb
  obtain ⟨lower, upper, hLower, hUpper, hScale⟩ := hArm ha hb
  refine ⟨lower, upper, hLower, hUpper, ?_⟩
  intro b v l r hr radius regularity clearance anchorCap visitorCap baseline fill period timeScale
    hBath hRLo hRHi hl hSide cutoff m hm j c
  let frozen := j.1.1.val
  let recorded := subperiodSplitRecordedMarkSet b frozen j.1.2
  let left := canonicalRecordedAnchorRepresentative recorded j.2.1
  let right := canonicalRecordedAnchorRepresentative recorded j.2.2.1
  let initialNames := canonicalRepresentativeFreeAnchors recorded left
  let assignment := (canonicalFreeAssignmentPairNames recorded left right).symm (j.2.2.2, initialNames)
  let R := canonicalSubperiodPairCellNamedRetained b j initialNames c
  let E := canonicalSubperiodPairCellExteriorEquiv b j initialNames c
  have hPins := canonicalSubperiodTerminalCellMarginal_observedPins_ae b j v l hr radius regularity clearance
    anchorCap visitorCap baseline fill hl hSide cutoff hm c
  have hPos := canonicalSubperiodTerminalCellMarginal_positiveCompletion_ae b j v l hr radius
    regularity clearance anchorCap visitorCap baseline fill hl hSide cutoff hm c
  unfold CanonicalSubperiodTerminalNativeArmDensityBounds
  filter_upwards [hPins, hPos] with p hFrozen hComp
  obtain ⟨_, _, u, _, hu⟩ := hComp
  have h (i : R) (d : Fin 2) :=
    hScale b v hr assignment.1.val assignment.2.val frozen radius regularity clearance anchorCap visitorCap
      baseline fill hBath hRLo hRHi hSide (E.symm p).1 hFrozen i.val d (u i.val) (hu i.val)
  exact ⟨fun i d ↦ (h i d).1, fun i d ↦ (h i d).2⟩

/-- The same physical arm bounds hold on every native cell and in every
box with the prescribed dimensionless heat-time interval. Their bath
constants are independent of the frozen record and the physical pairing. -/
theorem exists_uniform_canonicalSubperiodTerminalNativeArmDensityBounds {a₀ b₀ : ℝ}
    (ha : 0 < a₀) (hb : 0 < b₀) :
    ∃ (c₀ : ℝ) (M₀ : ℝ≥0∞) (lower upper : ℝ), 0 < c₀ ∧ M₀ < ∞ ∧ 0 < lower ∧ 0 < upper ∧
      ∀ (b : Box) (v : Interaction) (l : ℝ) {r : ℝ} (hr : 0 < r)
        (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
        (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
        (fill : SubperiodSplitArm b) {period timeScale},
        SubperiodRouteBathBounds b v r radius regularity clearance visitorCap period timeScale c₀ M₀ →
        a₀ * radius ^ 2 ≤ r → r ≤ b₀ * radius ^ 2 →
        ∀ (_hl : 0 < l) (_hSide : r ≤ b.side.val ^ 2) (cutoff : ℝ) {m : ℕ} (hm : 0 < m)
          (j : CanonicalSubperiodPairStratum b) (c : CanonicalSubperiodPairCellCode b j m),
          CanonicalSubperiodTerminalNativeArmDensityBounds b j v l hr radius regularity
            clearance anchorCap visitorCap baseline fill cutoff lower upper hm c := by
  obtain ⟨c₀, M₀, hc, hM, h⟩ := exists_uniform_canonicalSubperiodTerminalNativeArmDensityBounds_fixedBath
  obtain ⟨lower, upper, hLower, hUpper, hScale⟩ := h ha hb
  exact ⟨c₀, M₀, lower, upper, hc, hM, hLower, hUpper, hScale⟩

set_option maxHeartbeats 1500000 in
/-- The checked physical bath and Gaussian scale estimates give the
claimed arm upper and lower densities on almost every actual native
exterior, before restricting to route acceptance. -/
theorem exists_canonicalSubperiodTerminalNativeArmDensityBounds {a₀ b₀ : ℝ} (ha : 0 < a₀) (hb : 0 < b₀) :
    ∃ (c₀ : ℝ) (M₀ : ℝ≥0∞) (lower upper : ℝ), 0 < c₀ ∧ M₀ < ∞ ∧ 0 < lower ∧ 0 < upper ∧
      ∀ {period timeScale}, SubperiodRouteBathBounds b v r radius regularity clearance visitorCap
          period timeScale c₀ M₀ →
        a₀ * radius ^ 2 ≤ r → r ≤ b₀ * radius ^ 2 →
        ∀ (_hl : 0 < l) (_hSide : r ≤ b.side.val ^ 2) (cutoff : ℝ) {m : ℕ} (hm : 0 < m)
          (c : CanonicalSubperiodPairCellCode b j m),
        ∀ᵐ p ∂marginal cutoff hm ⟨j, c⟩,
          let e := (out[c]).symm p
          (∀ (i : R[c]) d z, density (canonicalSubperiodRouteArm b F i.val d) (e.1, z) ≤
            ENNReal.ofReal (upper / radius ^ 3)) ∧
          ∀ (i : R[c]) d z, z ∈ canonicalSubperiodFixedAllowed b F clearance e.1 →
            torusDistance b.side (anchor e.1 i.val d) z ≤ 4 * radius →
            ENNReal.ofReal (lower / radius ^ 3) ≤ density (canonicalSubperiodRouteArm b F i.val d) (e.1, z) := by
  obtain ⟨c₀, M₀, lower, upper, hc, hM, hLower, hUpper, h⟩ :=
    exists_uniform_canonicalSubperiodTerminalNativeArmDensityBounds ha hb
  refine ⟨c₀, M₀, lower, upper, hc, hM, hLower, hUpper, ?_⟩
  intro period timeScale hBath hRLo hRHi hl hSide cutoff m hm c
  exact h b v l hr radius regularity clearance anchorCap visitorCap baseline fill
    hBath hRLo hRHi hl hSide cutoff hm j c
end
end BoseEinstein

