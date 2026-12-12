import BoseEinstein.DeletionTransportSubperiodRouteUnary

/-! # Actual normalized endpoint tilts on an accepted subperiod route -/

namespace BoseEinstein

open GoodSiteRouting MeasureTheory OpenArmFreezeContext Set
open scoped ENNReal Classical

noncomputable section

variable (b : Box) (v : Interaction) {t : ℝ} (ht : 0 < t)
  (τ σ : Equiv.Perm (Fin b.particles)) (F : Finset (Fin b.particles))
  (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
  (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
  (fill : CanonicalSubperiodLift b)

local notation "Live" => {i : Fin b.particles // i ∉ F}
local notation "Obs" => SubperiodFrozenMarkExterior b F
local notation "D" => canonicalSubperiodFreezeData b t radius regularity clearance anchorCap visitorCap
local notation "rec" => canonicalSubperiodArmRecord b F
local notation "density" => canonicalSubperiodRecordedArmDensity b v ht τ σ Finset.univ F radius regularity
  clearance anchorCap visitorCap baseline fill
local notation "paired" => canonicalSubperiodPairedArmFactor b v ht τ σ F radius regularity clearance
  anchorCap visitorCap baseline fill
local notation "arm" => canonicalSubperiodRouteArm b F
local notation "anchor" => canonicalSubperiodRouteArmAnchor b τ σ F

set_option maxHeartbeats 850000 in
/-- The physical label assignment on an accepted path satisfies every
unary and domination hypothesis of the torus likelihood bound. The
chosen Change preserves its distinguished label. -/
theorem canonicalSubperiodAcceptedEdgeTilt_bounds
    {base level : ℕ} {Good : (j : ℕ) → Child (base ^ j) → Prop} {x y : ℕ → Child base}
    (hm : 0 < base ^ level) (hRadius : radius = torusMeshWidth b.side (base ^ level))
    (e : Obs) (u : Live → Torus b.side) (hu : ∀ i, paired e i (u i) ≠ 0)
    (hPins : CanonicalSubperiodFrozenIncomingPins b (t := t) F e)
    (R : Finset Live) (home : R → Child (base ^ level))
    (hHome : ∀ i, anchor e i.val 0 ∈ torusMeshCell b.side (home i))
    (hRetained : ∀ i : R, torusDistance b.side (anchor e i.val 0) (anchor e i.val 1) ≤ radius)
    (hs : 0 ≤ clearance) (hsr : clearance ≤ radius)
    (hSmall : ((visitorCap + anchorCap : ℕ) : ℝ) * (4 * Real.pi * clearance ^ 3) ≤ radius ^ 3 / 2)
    {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hUpper : ∀ (i : R) d x, density (arm i.val d) (e, x) ≤ ENNReal.ofReal (C / radius ^ 3))
    (hLower : ∀ (i : R) d x, x ∈ canonicalSubperiodFixedAllowed b F clearance e →
      torusDistance b.side (anchor e i.val d) x ≤ 4 * radius →
      ENNReal.ofReal (c / radius ^ 3) ≤ density (arm i.val d) (e, x))
    (p : GoodRoutePath Good x y level) (a : Child (base ^ level) → R) (second : Bool) (initial : R)
    (hValid : deletionValidSiteLabels p.val.val.support.toFinset
      (if second then ancestor y level else ancestor x level) initial home a) :
    let f (i : R) := canonicalSubperiodRouteUnary b v ht τ σ F radius regularity clearance
      anchorCap visitorCap baseline fill e i.val
    let targets (k : Fin p.val.val.length) := canonicalSubperiodRouteEdgeTarget b F clearance e R u
      (deletionAcceptedOrderedSites p k.castSucc)
    let g := deletionAcceptedEdgeTilt p a home second initial hValid f targets
    let G := deletionRetainedUnaryDensityConstant c C
    let M := max G 2 / radius ^ 3
    let ratio := max 1 (2 * G)
    DeletionGibbsUnaryBounds volume M (fun i (_ : Unit) ↦ f i) ∧
    DeletionGibbsUnaryBounds volume M (fun i (_ : Unit) ↦ g i) ∧
    (∀ i x, f i x ≠ 0 → torusDistance b.side (anchor e i.val 0) x ≤ 6 * radius) ∧
    (∀ i ∉ p.val.val.support.toFinset.image a, g i = f i) ∧ g initial = f initial ∧
    ∀ i x, g i x ≤ ratio * f i x := by
  intro f targets g G M ratio
  obtain ⟨_, hf, hSupport, hRatio, hTargets⟩ := canonicalSubperiodRouteEnvironment_bounds b v ht τ σ F
    radius regularity clearance anchorCap visitorCap baseline fill hm hRadius e u hu hPins R home
    hHome hRetained hs hsr hSmall hc hC hUpper hLower
  have hAt (k : Fin (p.val.val.length + 1)) :
      home (a (deletionAcceptedOrderedSites p k)) = deletionAcceptedOrderedSites p k :=
    hValid.2 _ (deletionAcceptedOrderedSites_mem p k)
  have hTarget (k : Fin p.val.val.length) :
      Measurable (targets k) ∧ (∫ x, targets k x) = 1 ∧ (∀ x, 0 ≤ targets k x ∧ targets k x ≤ M) ∧
      ∀ x, targets k x ≤ ratio * f (a (deletionAcceptedOrderedSites p k.castSucc)) x ∧
        targets k x ≤ ratio * f (a (deletionAcceptedOrderedSites p k.succ)) x := by
    let i := a (deletionAcceptedOrderedSites p k.castSucc)
    let j := a (deletionAcceptedOrderedSites p k.succ)
    have hAdj : (periodicGrid (base ^ level)).Adj (home i) (home j) :=
      deletionAcceptedOrderedLabels_adj p a home hValid.2 k
    obtain ⟨hM, hNorm, hCap, hDom, _⟩ := hTargets i j hAdj
    change Measurable (targets k) ∧ (∫ x, targets k x) = 1 ∧
      (∀ x, 0 ≤ targets k x ∧ targets k x ≤ M) ∧
      ∀ x, targets k x ≤ ratio * f i x ∧ targets k x ≤ ratio * f j x
    have hEq : canonicalSubperiodRouteEdgeTarget b F clearance e R u (home i) = targets k :=
      congrArg (canonicalSubperiodRouteEdgeTarget b F clearance e R u) (hAt k.castSucc)
    simpa only [hEq] using And.intro hM (And.intro hNorm (And.intro hCap hDom))
  have hBounds : DeletionGibbsUnaryBounds volume M (fun k (_ : Unit) ↦ targets k) :=
    ⟨fun k _ ↦ (hTarget k).1, fun k _ ↦ (hTarget k).2.1, fun k _ z ↦ ((hTarget k).2.2.1 z).1,
      fun k _ ↦ ae_of_all _ fun z ↦ ((hTarget k).2.2.1 z).2⟩
  obtain ⟨hg, hOff, hInitial, hDom⟩ := deletionAcceptedEdgeTilt_properties volume p a home second initial
    hValid f targets hRatio hf hBounds (fun k ↦ (hTarget k).2.2.2)
  exact ⟨hf, hg, hSupport, hOff, hInitial, hDom⟩

/-- The local exterior mask and one-site edge losses give the positive
denominators in the second-moment bound. These sufficient smallness
bounds keep the normalized tilt ratio below twice its original value. -/
theorem deletionRouteExteriorRatio_bounds {M ratio vol : ℝ} {d dExt : ℕ}
    (hM : 0 ≤ M) (hRatio : 0 ≤ ratio) (hVol : 0 ≤ vol)
    (hOuter : M * ((dExt : ℝ) * vol) ≤ 1 / 2)
    (hInner : M * (((2 * d : ℕ) : ℝ) * vol) ≤ 1 / 4) (hOne : M * vol ≤ 1 / 8) :
    let c := 1 - M * ((dExt : ℝ) * vol)
    let ε := 4 * M * vol
    0 < c ∧ ratio / c ≤ 2 * ratio ∧
      0 < 1 - (M / c) * (((2 * d : ℕ) : ℝ) * vol) ∧
      (M / c) * vol / (1 - (M / c) * (((2 * d : ℕ) : ℝ) * vol)) ≤ ε ∧ ε ≤ 1 / 2 := by
  intro c ε
  have hc : 1 / 2 ≤ c := by dsimp [c]; linarith only [hOuter]
  have hc₀ : 0 < c := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hc
  have hInv (w : ℝ) (hw : 0 ≤ w) : w / c ≤ 2 * w := by
    apply (div_le_iff₀ hc₀).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hc (show 0 ≤ 2 * w by positivity)]
  let localMass := 1 - (M / c) * (((2 * d : ℕ) : ℝ) * vol)
  have hHalf : 1 / 2 ≤ localMass := by
    have hBound := mul_le_mul_of_nonneg_right (hInv M hM)
      (show 0 ≤ (((2 * d : ℕ) : ℝ) * vol) from mul_nonneg (by positivity) hVol)
    dsimp only [localMass]
    linarith only [hBound, hInner]
  have hPos : 0 < localMass := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hHalf
  refine ⟨hc₀, hInv ratio hRatio, hPos, ?_, ?_⟩
  · apply (div_le_iff₀ hPos).mpr
    have hBound := mul_le_mul_of_nonneg_right (hInv M hM) hVol
    have hprod := mul_le_mul_of_nonneg_left hHalf (show 0 ≤ ε from mul_nonneg (by positivity) hVol)
    dsimp only [ε] at hprod ⊢
    linarith only [hBound, hprod]
  · dsimp only [ε]
    linarith only [hOne]

end
end BoseEinstein
