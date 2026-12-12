import BoseEinstein.CanonicalSubperiodTerminalHomeCost
import BoseEinstein.CanonicalSubperiodTerminalProfileBath

/-! # Local certificates for the physical terminal endpoint bounds -/

namespace BoseEinstein

open MeasureTheory Set OpenArmFreezeContext
open scoped ENNReal Classical

noncomputable section

variable {b : Box} (v : Interaction) (l : ℝ) {r : ℝ} (hr : 0 < r)
  (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
  (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
  (fill : SubperiodSplitArm b)

local notation "X" => Torus b.side
local notation "Ω" => SubperiodRemainder b
local notation "keep" => subperiodTerminalSiteRetention
local notation "retained" => canonicalSubperiodTerminalRetainedDensity v l hr radius regularity clearance
  anchorCap visitorCap baseline fill
local notation "W" => subperiodTerminalAssignmentWeight v l hr radius regularity clearance
  anchorCap visitorCap baseline fill
local notation "K" => subperiodTerminalPairKernel v hr radius regularity clearance
  anchorCap visitorCap baseline fill
local notation "raw" => subperiodTerminalRetainedUnaryRaw v hr radius regularity clearance
  anchorCap visitorCap baseline fill
local notation "unary" => subperiodTerminalRetainedUnaryDensity v hr radius regularity clearance
  anchorCap visitorCap baseline fill

set_option maxHeartbeats 1200000 in
/-- Only assignments contributing inside the terminal cube need direct
lower bounds for the grouped profile. -/
theorem canonicalSubperiodTerminalSiteProfile_le_mean_of_activeDirectBounds
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (site : Fin 3 → Fin m) (sub : Fin 3 → Fin n)
    {w t₀ : ℝ} (hw₀ : 0 ≤ w) (hw : w < 1 / 2) (hs : 0 ≤ clearance) (ht₀ : 0 < t₀)
    {d : ℕ} (fraction : Fin 2 → ℝ) (hFraction : ∀ i, 0 < fraction i)
    (q : ℝ) (p : Ω) :
    let R := torusMeshWidth b.side m
    let U := torusTerminalCube b.side site w sub
    let δ := (d : ℝ) * (4 * Real.pi * clearance ^ 3) / (volume : Measure X).real U
    let D := deletionTerminalPairFactor t₀ (fun _ ↦ deletionTerminalWindingRemainder b.side r) fraction δ
    let allowed := deletionRetainedFixedAllowed b.side Finset.univ (subperiodTerminalBathCenter p.1 p.2) clearance
    let active (a : SubperiodTerminalAssignment p.1) := ∃ x ∈ U, (W p.1 p.2 a q x).toReal ≠ 0
    clearance ≤ R → t₀ * R ^ 2 ≤ r → 4 * R ≤ b.side.val / 4 →
    2 * torusTerminalCubeWidth b.side m n w ≤ t₀ ^ 2 * R → δ < 1 →
    (∀ a ∈ keep site p.1 p.2, active a → (Finset.univ.filter fun j ↦ torusDistance b.side
      (subperiodTerminalPairAnchor p.1 p.2 a 0) (subperiodTerminalBathCenter p.1 p.2 j) ≤ 7 * R).card ≤ d) →
    (∀ a ∈ keep site p.1 p.2, active a → ∀ i x, x ∈ U → x ∈ allowed →
      ENNReal.ofReal (fraction i) * deletionArmDirectGaussian r
        (torusLocalPosition b.side (subperiodTerminalPairAnchor p.1 p.2 a i) x) ≤ K p.1 p.2 a i x) →
    ∀ x ∈ U, retained (keep site) q p x ≤
      D * ∫ y, retained (keep site) q p y ∂terminalEndpointMeasure volume U := by
  intro R U δ D allowed active hsr hTime hRoom hWidth hδ hCount hLower
  let keepActive : SubperiodTerminalRetention b := fun t z ↦
    (keep site t z).filter fun a ↦ ∃ x ∈ U, (W t z a q x).toReal ≠ 0
  have hEq (x : X) (hx : x ∈ U) : retained keepActive q p x = retained (keep site) q p x := by
    unfold canonicalSubperiodTerminalRetainedDensity
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro a ha hExcluded
    by_contra hn
    exact hExcluded (Finset.mem_filter.mpr ⟨ha, x, hx, hn⟩)
  have hMeanEq : (∫ y, retained keepActive q p y ∂terminalEndpointMeasure volume U) =
      ∫ y, retained (keep site) q p y ∂terminalEndpointMeasure volume U := by
    have hU : MeasurableSet U := measurableSet_torusTerminalCube b.side site w sub
    unfold terminalEndpointMeasure
    rw [integral_smul_measure, integral_smul_measure]
    congr 1
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hU (μ := (volume : Measure X))] with x hx
    exact hEq x hx
  have hEstimate := canonicalSubperiodTerminalRetainedDensity_le_mean
    v l hr radius regularity clearance anchorCap visitorCap baseline fill keepActive q p hm hn site
    sub hw₀ hw hs ht₀ fraction hFraction hsr hTime hRoom hWidth hδ
    (fun a ha ↦ (mem_subperiodTerminalSiteRetention site p.1 p.2 a).mp (Finset.mem_filter.mp ha).1)
    (fun a ha ↦ hCount a (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2)
    (fun a ha ↦ hLower a (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2)
  intro x hx
  rw [← hEq x hx, ← hMeanEq]
  exact hEstimate.2.1 x hx

set_option maxHeartbeats 1200000 in
/-- Only assignments contributing inside the terminal cube need local arm
certificates for the grouped profile. -/
theorem canonicalSubperiodTerminalSiteProfile_le_mean_of_activeCertificates
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (site : Fin 3 → Fin m) (sub : Fin 3 → Fin n)
    {w t₀ : ℝ} (hw₀ : 0 ≤ w) (hw : w < 1 / 2) (hs : 0 ≤ clearance) (ht₀ : 0 < t₀)
    {d : ℕ} (fraction : Fin 2 → ℝ) (hFraction : ∀ i, 0 < fraction i)
    (J : Type*) [Fintype J] (hRange : confinementRange v ≤ radius) (q : ℝ) (p : Ω) :
    let R := torusMeshWidth b.side m
    let U := torusTerminalCube b.side site w sub
    let δ := (d : ℝ) * (4 * Real.pi * clearance ^ 3) / (volume : Measure X).real U
    let D := deletionTerminalPairFactor t₀ (fun _ ↦ deletionTerminalWindingRemainder b.side r) fraction δ
    let allowed := deletionRetainedFixedAllowed b.side Finset.univ (subperiodTerminalBathCenter p.1 p.2) clearance
    let active (a : SubperiodTerminalAssignment p.1) := ∃ x ∈ U, (W p.1 p.2 a q x).toReal ≠ 0
    clearance ≤ R → R ≤ radius → t₀ * R ^ 2 ≤ r → 4 * R ≤ b.side.val / 4 →
    2 * torusTerminalCubeWidth b.side m n w ≤ t₀ ^ 2 * R → δ < 1 →
    (∀ a ∈ keep site p.1 p.2, active a → (Finset.univ.filter fun j ↦ torusDistance b.side
      (subperiodTerminalPairAnchor p.1 p.2 a 0) (subperiodTerminalBathCenter p.1 p.2 j) ≤ 7 * R).card ≤ d) →
    (∀ a ∈ keep site p.1 p.2, active a → ∀ i x, x ∈ U → x ∈ allowed →
      SubperiodTerminalLocalCertificate v (r := r) radius regularity clearance anchorCap visitorCap baseline fill
        p.1 p.2 a J i x (U ∩ allowed) (fraction i)) →
    ∀ x ∈ U, retained (keep site) q p x ≤
      D * ∫ y, retained (keep site) q p y ∂terminalEndpointMeasure volume U := by
  intro R U δ D A active hsr hRadius hTime hRoom hWidth hδ hCount hCertificate
  apply canonicalSubperiodTerminalSiteProfile_le_mean_of_activeDirectBounds v l hr radius regularity clearance
    anchorCap visitorCap baseline fill hm hn site sub hw₀ hw hs ht₀ fraction hFraction q p
    hsr hTime hRoom hWidth hδ hCount
  intro a ha hActive i x hx hxA
  have hn := (mem_subperiodTerminalSiteRetention site p.1 p.2 a).mp ha
  have hNear := terminalCube_retainedAnchors_distance_le b.side hm ‹0 < n› site sub hw₀ hw.le
    (subperiodTerminalPairAnchor p.1 p.2 a) hn.1 hn.2 i x hx
  obtain ⟨T, period, C, gap, frozenBound, qualityLoss, G, hG, hBudget⟩ := hCertificate a ha hActive i x hx hxA
  exact subperiodTerminalPairKernel_directLower_of_localCertificate v hr radius regularity clearance anchorCap visitorCap
    baseline fill p.1 p.2 a i x G hG ⟨hx, hxA⟩ (hNear.trans (mul_le_mul_of_nonneg_left hRadius (by norm_num)))
    hRange hBudget

variable (t : SubperiodRemainderTag b) (p : SubperiodRemainderFibre b t)
  (a : SubperiodTerminalAssignment t)

local notation "center" => subperiodTerminalBathCenter t p
local notation "first" => subperiodTerminalPairAnchor t p a 0
local notation "fixed" => fun R ↦ Finset.univ \ subperiodTerminalOtherRetained t p a R
local notation "allowed" => fun R ↦ deletionRetainedFixedAllowed b.side (fixed R) center clearance

/-- The tagged physical unary retains the same six-radius support as its
tested incoming arm. -/
theorem subperiodTerminalRetainedUnaryRaw_reach_of_ne_zero (R : ℝ) (x : X)
    (hx : raw t p a R x ≠ 0) : torusDistance b.side first x ≤ 6 * radius := by
  apply subperiodTerminalPairKernel_reach_of_ne_zero v hr radius regularity clearance anchorCap visitorCap
    baseline fill t p a 0 x
  intro hK
  apply hx
  change (allowed R).indicator (fun z ↦ ∏ i : Fin 2, (K t p a i z).toReal) x = 0
  by_cases hxA : x ∈ allowed R <;> simp [hxA, Fin.prod_univ_two, hK]

set_option maxHeartbeats 1100000 in
/-- The home-cell lower bound gives the actual tagged unary a positive
normalizer and a uniform inverse-cubic height. The lower arm estimates
are needed only at permitted points of its own home cell. -/
theorem subperiodTerminalRetainedUnary_height_of_homeBounds
    {m : ℕ} (hm : 0 < m) (site : Fin 3 → Fin m)
    (hSite : subperiodTerminalAssignmentAtSite t site p a)
    (hs : 0 ≤ clearance) {c C : ℝ} (hc : 0 < c) (hC : 0 < C) {d : ℕ} :
    let R := torusMeshWidth b.side m
    clearance ≤ R →
    ((fixed R).filter fun j ↦ torusDistance b.side first (center j) ≤ 7 * R).card ≤ d →
    (d : ℝ) * (4 * Real.pi * clearance ^ 3) ≤ R ^ 3 / 2 →
    (∀ i x, K t p a i x ≤ ENNReal.ofReal (C / R ^ 3)) →
    (∀ i x, x ∈ torusMeshCell b.side site → x ∈ allowed R →
      ENNReal.ofReal (c / R ^ 3) ≤ K t p a i x) →
    (c ^ 2 / 2) / R ^ 3 ≤ (∫ x, raw t p a R x) ∧
    ∀ x, unary t p a R x ≤ (2 * C ^ 2 / c ^ 2) / R ^ 3 := by
  intro R hsr hCount hSmall hUpper hLower
  let μ : Measure X := volume
  let A := torusMeshCell b.side site ∩ allowed R
  let lo := (c / R ^ 3) ^ 2
  let hi := (C / R ^ 3) ^ 2
  let Z := ∫ x, raw t p a R x ∂μ
  have hR : 0 < R := div_pos b.side.property (Nat.cast_pos.mpr hm)
  have hR₃ : 0 < R ^ 3 := pow_pos hR 3
  have hA : MeasurableSet A := (measurableSet_torusMeshCell b.side site).inter
    (measurableSet_deletionRetainedFixedAllowed b.side (fixed R) center clearance)
  have hVol : R ^ 3 / 2 ≤ μ.real A := volume_torusMeshCell_inter_deletionRetainedFixedAllowed_ge
    b.side hm site hSite.1 (fixed R) center hs hsr hCount hSmall
  have h0 (x : X) : 0 ≤ raw t p a R x := by
    change 0 ≤ (allowed R).indicator (fun z ↦ ∏ i : Fin 2, (K t p a i z).toReal) x
    exact indicator_nonneg (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg) x
  have hRawU (x : X) : raw t p a R x ≤ hi := by
    change (allowed R).indicator (fun z ↦ ∏ i : Fin 2, (K t p a i z).toReal) x ≤ hi
    by_cases hx : x ∈ allowed R
    · rw [indicator_of_mem hx, Fin.prod_univ_two]
      change _ ≤ (C / R ^ 3) ^ 2
      rw [pow_two]
      have h (i : Fin 2) := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hUpper i x)
      simp only [ENNReal.toReal_ofReal (div_nonneg hC.le hR₃.le)] at h
      exact mul_le_mul (h 0) (h 1) ENNReal.toReal_nonneg (div_nonneg hC.le hR₃.le)
    · rw [indicator_of_notMem hx]
      exact sq_nonneg _
  have hRawL (x : X) (hx : x ∈ A) : lo ≤ raw t p a R x := by
    change lo ≤ (allowed R).indicator (fun z ↦ ∏ i : Fin 2, (K t p a i z).toReal) x
    rw [indicator_of_mem hx.2, Fin.prod_univ_two]
    change (c / R ^ 3) ^ 2 ≤ _
    rw [pow_two]
    have h (i : Fin 2) := ENNReal.toReal_mono ((hUpper i x).trans_lt ENNReal.ofReal_lt_top).ne
      (hLower i x hx.1 hx.2)
    simp only [ENNReal.toReal_ofReal (div_nonneg hc.le hR₃.le)] at h
    exact mul_le_mul (h 0) (h 1) (div_nonneg hc.le hR₃.le) ENNReal.toReal_nonneg
  have hZ : (c ^ 2 / 2) / R ^ 3 ≤ Z := by
    calc
      _ = lo * (R ^ 3 / 2) := by dsimp only [lo]; field_simp
      _ ≤ lo * μ.real A := mul_le_mul_of_nonneg_left hVol (sq_nonneg _)
      _ = ∫ x, A.indicator (fun _ ↦ lo) x ∂μ := by
        rw [integral_indicator_const _ hA, smul_eq_mul, mul_comm]
      _ ≤ Z := by
        apply integral_mono ((integrable_const lo).indicator hA)
          (integrable_subperiodTerminalRetainedUnaryRaw b v hr radius regularity clearance anchorCap visitorCap
            baseline fill t a p R)
        intro x
        by_cases hx : x ∈ A
        · rw [indicator_of_mem hx]
          exact hRawL x hx
        · rw [indicator_of_notMem hx]
          exact h0 x
  have hZ₀ : 0 < (c ^ 2 / 2) / R ^ 3 := by positivity
  refine ⟨hZ, fun x ↦ ?_⟩
  change raw t p a R x / Z ≤ _
  calc
    _ ≤ hi / Z := div_le_div_of_nonneg_right (hRawU x) (hZ₀.trans_le hZ).le
    _ ≤ hi / ((c ^ 2 / 2) / R ^ 3) := div_le_div_of_nonneg_left (sq_nonneg _) hZ₀ hZ
    _ = _ := by dsimp only [hi]; field_simp

set_option maxHeartbeats 1450000 in
/-- Positive tagged weight supplies the original incoming anchor count
for any collection of its nearby unfrozen bath marks. -/
theorem subperiodTerminalNearbyUnfrozen_card_le_of_weight_ne_zero
    (q : ℝ) {x : X} (hWeight : W t p a q x ≠ 0) (hRadius : 0 ≤ radius)
    (S : Finset {j : Fin b.particles // j ≠ t.1})
    (hS : ∀ j ∈ S, j.val ∉ t.frozen ∧ torusDistance b.side first (center j) ≤ 7 * radius) :
    S.card ≤ anchorCap := by
  let τ := a.1.val
  let σ := a.2.val
  let F := t.frozen
  let z := subperiodTerminalSplitRecord t p
  let D := subperiodSplitFreezeData b t.1 x x r radius regularity clearance anchorCap visitorCap
  let C := (D.dynamicGeometry baseline).recordedContext z.1 F (D.markPosition z.1) fill z.2
  let root := subperiodSplitRootArm t.root_not_mem_frozen 0
  let pin (j : RemainingArm F) := subperiodSplitArmPins b t.1 τ σ x x j.val z.1
  have hBase : subperiodSplitPositiveBranchBase b t.1 v l hr τ σ F radius regularity clearance anchorCap
      visitorCap baseline fill t.root_not_mem_frozen x x z ≠ 0 := by
    intro h
    apply hWeight
    unfold subperiodTerminalAssignmentWeight subperiodSplitPositiveBranchWeight
    rw [show subperiodSplitPositiveBranchBase b t.1 v l hr τ σ F radius regularity clearance anchorCap
      visitorCap baseline fill t.root_not_mem_frozen x x z = 0 from h, zero_mul]
  have hStatic (j : RemainingArm F) := subperiodSplitPositiveBranchBase_staticTests
    b t.1 v l hr τ σ F radius regularity clearance anchorCap visitorCap baseline fill
    t.root_not_mem_frozen x x z hBase j
  let arm : SubperiodSplitArm b := (subperiodCanonicalAnchorTag τ σ root.val,
    localTorusPositionLift b.side (pin root |>.1 0),
    deletionTerminalArmEnd b.side (localTorusPositionLift b.side (pin root |>.1 0)) (pin root |>.2 0), 0)
  let tag (j : {j : Fin b.particles // j ≠ t.1}) : OpenArmSubperiodVertex (Fin b.particles) (Fin b.particles) :=
    Sum.inl (subperiodCanonicalAnchorTag τ σ (j.val, 0))
  have hCap : (C.originalAnchors.filter (C.anchorNeighbor arm)).card ≤ anchorCap := (hStatic root).2.1
  refine (Finset.card_le_card_of_injOn tag (t := C.originalAnchors.filter (C.anchorNeighbor arm)) ?_ ?_).trans hCap
  · intro j hj
    obtain ⟨hjF, hNear⟩ := hS j hj
    let k : RemainingArm F := ⟨(j.val, 0), hjF⟩
    have hEnd : (pin k).2 0 = D.markPosition z.1 k.val.1 k.val.2 := by
      unfold pin
      rw [subperiodSplitArmPins_eq_observed]
      rfl
    have hEnd' : (pin k).2 0 = center j := hEnd.trans (subperiodSplitMarkPosition_bath b t.1 x x z.1 j 0)
    have hReach := subperiodRetainedStaticTests_reach D F baseline fill z k (pin k) hEnd (hStatic k)
    rw [hEnd'] at hReach
    have hStart : (pin root).1 0 = first := by
      unfold pin
      rw [subperiodSplitArmPins_eq_observed]
      rfl
    have hVertex : D.anchorPosition z.1 (subperiodCanonicalAnchorTag τ σ (j.val, 0)) = (pin k).1 0 := by
      unfold pin
      rw [subperiodSplitArmPins_eq_observed]
      rfl
    apply Finset.mem_filter.mpr
    constructor
    · change tag j ∈ (Finset.univ : Finset (Fin b.particles × Fin 2)).map Function.Embedding.inl
      exact Finset.mem_map.mpr ⟨_, Finset.mem_univ _, rfl⟩
    · change D.layout.vertexPhase (.inl arm.1) = D.layout.vertexPhase (tag j) ∧
        torusDistance b.side (openArmPhysicalAnchor b.side arm)
          (D.anchorPosition z.1 (subperiodCanonicalAnchorTag τ σ (j.val, 0))) ≤ 50 * radius
      refine ⟨rfl, ?_⟩
      change torusDistance b.side (localTorusPositionProject b.side (localTorusPositionLift b.side (pin root |>.1 0)))
        (D.anchorPosition z.1 (subperiodCanonicalAnchorTag τ σ (j.val, 0))) ≤ 50 * radius
      rw [localTorusPositionProject_lift, hStart, hVertex]
      have hTriangle := torusDistance_triangle b.side first (center j) ((pin k).1 0)
      rw [torusDistance_comm b.side (center j) ((pin k).1 0)] at hTriangle
      change torusDistance b.side ((pin k).1 0) (center j) ≤ 6 * radius at hReach
      linarith only [hTriangle, hReach, hNear, hRadius]
  · intro i _ j _ h
    have he := congrArg Prod.fst (Sum.inl.inj h)
    exact Subtype.ext ((subperiodCanonicalAssignment τ σ 0).symm.injective he)

/-- The nearby retained set consists entirely of the nearby live bath marks. -/
theorem subperiodTerminalNearbyRetained_card_le_of_weight_ne_zero
    (q R : ℝ) {x : X} (hWeight : W t p a q x ≠ 0) (hRadius : 0 ≤ radius) :
    (subperiodTerminalNearbyRetained radius t p a R).card ≤ anchorCap := by
  apply subperiodTerminalNearbyUnfrozen_card_le_of_weight_ne_zero v l hr radius regularity clearance
    anchorCap visitorCap baseline fill t p a q hWeight hRadius
  intro j hj
  obtain ⟨hRetained, hDist⟩ := Finset.mem_filter.mp hj
  have hFree := (Finset.mem_filter.mp hRetained).2.1
  exact ⟨fun h ↦ hFree (subset_subperiodSplitRecordedMarkSet b t.frozen t.selection h), hDist⟩

omit t p a in
/-- Terminal cubes can be chosen at the `t₀² R` scale with the factor of
two required by the diameter hypothesis in the profile estimate. -/
theorem exists_torusTerminalCube_endpointScale
    (L : SideLength) {m : ℕ} (hm : 0 < m) {w t₀ : ℝ}
    (hw₀ : 0 ≤ w) (hw : w ≤ 1 / 8) (ht₀ : 0 < t₀) (ht₁ : t₀ ≤ 1) :
    let R := torusMeshWidth L m
    ∃ n : ℕ, 0 < n ∧ 2 * torusTerminalCubeWidth L m n w ≤ t₀ ^ 2 * R ∧
      ∀ (site : Fin 3 → Fin m) (sub : Fin 3 → Fin n),
        (t₀ ^ 2 * R / 4) ^ 3 ≤ (volume : Measure (Torus L)).real (torusTerminalCube L site w sub) := by
  intro R
  have hR : 0 < R := div_pos L.property (Nat.cast_pos.mpr hm)
  let z := t₀ ^ 2 * R / 2
  have hz : 0 < z := by dsimp only [z]; positivity
  have hFits : z ≤ R * (1 - 2 * w) := by
    have hp : t₀ ^ 2 ≤ (1 : ℝ) := by simpa using pow_le_pow_left₀ ht₀.le ht₁ 2
    have hc : t₀ ^ 2 / 2 ≤ 1 - 2 * w := by linarith
    calc
      z = R * (t₀ ^ 2 / 2) := by dsimp only [z]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hc hR.le
  obtain ⟨n, hn, hlo, hhi⟩ := exists_torusTerminalCubeWidth_between L m hz hFits
  have hw' : w < 1 / 2 := by linarith
  have hWidth : 0 < torusTerminalCubeWidth L m n w := torusTerminalCubeWidth_pos L hm hn hw'
  refine ⟨n, hn, ?_, fun site sub ↦ ?_⟩
  · dsimp only [z] at hhi
    linarith
  · rw [measureReal_def, volume_torusTerminalCube L hm hn site sub hw₀ hw'.le,
      ENNReal.toReal_ofReal (pow_nonneg hWidth.le _)]
    apply pow_le_pow_left₀ (by positivity)
    dsimp only [z] at hlo
    linarith

omit t p a in
set_option maxHeartbeats 1800000 in
/-- Local profile certificates and home arm bounds supply the actual
tagged endpoint rectangle fields. The two volume budgets concern the
terminal cube and the masked home cell, respectively. The retained
mutual-exclusion count follows from positive section weight. -/
theorem canonicalSubperiodTerminalEndpointBounds_of_localCertificates
    (T : Temperature) (hl : 0 < l) (ht : l + r = T.val⁻¹ / 2)
    (hZ : 0 < interactionPartitionFunction b v T) (hRange : confinementRange v ≤ radius)
    {ε q : ℝ} (hε : 0 < ε) (hq : 0 < q) (hq₁ : q ≤ 1 / 2)
    (hScale : ε ≤ q ^ (4 * (anchorCap + 1))) (hqSmall : 2 * (2 : ℝ) ^ (2 * anchorCap) * q ≤ 1 / 3)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (site : Fin 3 → Fin m) (sub : Fin 3 → Fin n)
    {w t₀ α : ℝ} (hw₀ : 0 ≤ w) (hw : w < 1 / 2) (hs : 0 ≤ clearance) (ht₀ : 0 < t₀) (hα : 0 < α)
    {d : ℕ} {c C densityCap reachCap : ℝ} (hc : 0 < c) (hC : 0 < C)
    (fraction : Fin 2 → ℝ) (hFraction : ∀ i, 0 < fraction i) (J : Type*) [Fintype J]
    (hMean : ∀ (τ σ : Equiv.Perm (Fin b.particles)) (F : Finset (Fin b.particles))
      (i : Fin b.particles) (hF : i ∉ F) (x : X), SubperiodSplitDeficitBoundAE b i v l hr τ σ F hF radius
        regularity clearance anchorCap visitorCap baseline fill ε x x)
    (hDensity : (b.particles : ℝ) / b.side.val ^ 3 ≤ densityCap) :
    let R := torusMeshWidth b.side m
    let Q := torusTerminalCube b.side site w sub
    let δ := (d : ℝ) * (4 * Real.pi * clearance ^ 3) / (volume : Measure X).real Q
    let D := deletionTerminalPairFactor t₀ (fun _ ↦ deletionTerminalWindingRemainder b.side r) fraction δ
    let M := (2 * C ^ 2 / c ^ 2) / R ^ 3
    let error := M * ((anchorCap : ℝ) * (4 * Real.pi * clearance ^ 3))
    clearance ≤ R → R ≤ radius → t₀ * R ^ 2 ≤ r → 4 * R ≤ b.side.val / 4 →
    2 * torusTerminalCubeWidth b.side m n w ≤ t₀ ^ 2 * R → δ < 1 →
    (d : ℝ) * (4 * Real.pi * clearance ^ 3) ≤ R ^ 3 / 2 → error < 1 →
    6 * radius + R ≤ reachCap →
    (∀ᵐ z : Ω ∂canonicalSubperiodRemainderReference b l hr v T, ∀ a ∈ keep site z.1 z.2,
      (∃ x ∈ Q, (W z.1 z.2 a q x).toReal ≠ 0) →
      let A := deletionRetainedFixedAllowed b.side Finset.univ (subperiodTerminalBathCenter z.1 z.2) clearance
      ((Finset.univ.filter fun j ↦ torusDistance b.side (subperiodTerminalPairAnchor z.1 z.2 a 0)
        (subperiodTerminalBathCenter z.1 z.2 j) ≤ 7 * R).card ≤ d) ∧
      ∀ i x, x ∈ Q → x ∈ A → SubperiodTerminalLocalCertificate v (r := r) radius regularity clearance
        anchorCap visitorCap baseline fill z.1 z.2 a J i x (Q ∩ A) (fraction i)) →
    (∀ᵐ z : Ω ∂canonicalSubperiodRemainderReference b l hr v T, ∀ a ∈ keep site z.1 z.2,
      (0 < ∫ x, (W z.1 z.2 a q x).toReal) →
      let B := Finset.univ \ subperiodTerminalOtherRetained z.1 z.2 a R
      let A := deletionRetainedFixedAllowed b.side B (subperiodTerminalBathCenter z.1 z.2) clearance
      ((B.filter fun j ↦ torusDistance b.side (subperiodTerminalPairAnchor z.1 z.2 a 0)
        (subperiodTerminalBathCenter z.1 z.2 j) ≤ 7 * R).card ≤ d) ∧
      (∀ i x, K z.1 z.2 a i x ≤ ENNReal.ofReal (C / R ^ 3)) ∧
      (∀ i x, x ∈ torusMeshCell b.side site → x ∈ A → ENNReal.ofReal (c / R ^ 3) ≤ K z.1 z.2 a i x)) →
    CanonicalSubperiodTerminalEndpointBounds b v T l hr radius regularity clearance anchorCap visitorCap
      baseline fill site Q q α D error
        (error / (α * (volume : Measure X).real Q) * (densityCap * (4 * Real.pi * reachCap ^ 3))) := by
  intro R Q δ D M error hsr hRadius hTime hRoom hWidth hδ hHomeVol hSmall hReach hProfile hUnary
  have hR : 0 < R := div_pos b.side.property (Nat.cast_pos.mpr hm)
  have hRadius₀ := hR.le.trans hRadius
  have hVolume : 0 < (volume : Measure X).real Q := by
    have hw' := torusTerminalCubeWidth_pos b.side hm hn hw
    rw [measureReal_def, volume_torusTerminalCube b.side hm hn site sub hw₀ hw.le,
      ENNReal.toReal_ofReal (pow_nonneg hw'.le _)]
    positivity
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hError : 0 ≤ error := by dsimp only [error]; positivity
  apply canonicalSubperiodTerminalEndpointBounds_of_homeMass b v T l hr radius regularity clearance
    anchorCap visitorCap baseline fill hl ht hZ hRange hRadius₀ hε hq hq₁ hScale hqSmall hm site
    hMean Q hα hVolume hError hDensity hReach
  · filter_upwards [hProfile] with z hz
    exact canonicalSubperiodTerminalSiteProfile_le_mean_of_activeCertificates v l hr radius regularity clearance
      anchorCap visitorCap baseline fill hm hn site sub hw₀ hw hs ht₀ fraction hFraction J hRange q z
      hsr hRadius hTime hRoom hWidth hδ (fun a ha h ↦ (hz a ha h).1)
      (fun a ha h ↦ (hz a ha h).2)
  · filter_upwards [hUnary] with z hz
    intro a ha hSection
    obtain ⟨hCount, hUpper, hLower⟩ := hz a ha hSection
    have hSite := (mem_subperiodTerminalSiteRetention site z.1 z.2 a).mp ha
    have hHeight := (subperiodTerminalRetainedUnary_height_of_homeBounds v hr radius regularity clearance
      anchorCap visitorCap baseline fill z.1 z.2 a hm site hSite hs hc hC hsr hCount hHomeVol hUpper hLower).2
    obtain ⟨x, hx⟩ : ∃ x, W z.1 z.2 a q x ≠ 0 := by
      by_contra! h
      simp [h] at hSection
    exact subperiodTerminalActualCellProbability_sub_unary_le v l hr radius regularity clearance
      anchorCap visitorCap baseline fill z.1 z.2 a q R Q hs (hsr.trans hRadius)
      (subperiodTerminalRetainedUnaryRaw_reach_of_ne_zero v hr radius regularity clearance anchorCap
        visitorCap baseline fill z.1 z.2 a R)
      (integrable_subperiodTerminalRetainedUnaryRaw b v hr radius regularity clearance anchorCap
        visitorCap baseline fill z.1 a z.2 R) hSection hM (ae_of_all _ hHeight)
      (subperiodTerminalNearbyRetained_card_le_of_weight_ne_zero v l hr radius regularity clearance
        anchorCap visitorCap baseline fill z.1 z.2 a q R hx hRadius₀) hSmall

end
end BoseEinstein
