import BoseEinstein.WarmTransportCrossedHeldSourceMargin

/-! The held-fibre margin for the full crossed source used by endpoint integration. -/

namespace BoseEinstein

open Filter MarkedSegment MeasureTheory ProbabilityTheory Set GoodSiteRouting OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal

noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 180000

variable {b : Box} {T : Temperature} {k base level : ℕ}

local notation "X" => Torus b.side
local notation "Index" => WarmTransportCrossedHeldSourceIndex b T k
local notation "Fibre" => WarmTransportCrossedHeldSourceFibre (b := b) (T := T) (k := k)
local notation "Active" => WarmTransportCrossedHeldActiveIndex b T k
local notation "Y" => WholePeriodCanonicalRemainder b T k
local notation "rep" => wholePeriodCanonicalRecordRepresentative b T k
local notation "Y[" z "]" => WholePeriodCanonicalRemainderFibre b T k (z).1
local notation "embed[" z "]" => (Sigma.mk (z).1 : Y[z] → Y)
local notation "B[" z "]" => (rep (z).1).warmTransportCrossedOrbitRepresentative (z).2.1
local notation "st[" z "]" => (rep (z).1).crossedStitch (B[z]).1 (B[z]).2
local notation "res[" z "]" => (rep (z).1).warmTransportCrossedReservedAnchor
local notation "ord[" z "]" => (rep (z).1).warmTransportCrossedHeldOrder (z).2.2
local notation "hOrd[" z "]" => (rep (z).1).warmTransportCrossedHeldOrder_noReserve (z).2.2
local notation "hFrozen[" z "]" => ((rep (z).1).warmTransportCrossedRouteSupport (B[z]).1 (B[z]).2 ord[z]).1
local notation "fill[" z "]" => (rep (z).1).stitch.canonicalFreezeFill (rep (z).1).tag.root
local notation "Held[" z "]" => Fibre (.inr z)

local notation "n[" z "]" => (z).2.2.val.card - 1
local notation "I[" z "]" => Fin (n[z] + 1)
local notation "tag[" z "]" => (rep (z).1).warmTransportCrossedAuxiliaryTag (B[z]).1 (B[z]).2 res[z]
local notation "mark[" z "]" => (ord[z]).trans ((rep (z).1).warmTransportCrossedFreeMark (B[z]).1 (B[z]).2)
local notation "root[" z "]" => (rep (z).1).warmTransportCrossedAuxiliaryTag_notMem (B[z]).1 (B[z]).2
  ord[z] res[z] hOrd[z]

variable (x y : ℕ → Child base)
  (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ)
  {q : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1) {sites : Set (Torus b.side)} (hSites : MeasurableSet sites)

local notation "κ[" z "]" => (rep (z).1).warmTransportCrossedHeldGibbsKernel (z).2.1 v r reg clearance cap visitors
  hq hq₁ hSites (z).2.2
local notation "ν" => warmTransportCrossedHeldSourceFibreMeasure (T := T) (k := k)
  v r reg clearance cap visitors q sites
local notation "A[" z "]" => warmTransportCrossedHeldSourceLabelledAcceptance
  (b := b) (T := T) (k := k) (depth := level + 1) x y (z : Index)
local notation "hA[" z "]" => measurableSet_warmTransportCrossedHeldSourceLabelledAcceptance
  (b := b) (T := T) (k := k) (depth := level + 1) x y (z : Index)
local notation "labels[" z "]" => (st[z]).warmTransportOrderedHomeLabels tag[z] mark[z] root[z] hFrozen[z]
local notation "norm[" z "]" => (st[z]).warmTransportOrderedNormalizedUnary tag[z] v r reg clearance cap visitors
  fill[z] mark[z] root[z] hFrozen[z]
local notation "weight[" z "]" => (st[z]).warmTransportOrderedEndpointLabelWeight tag[z] mark[z] root[z] hFrozen[z]
  v r reg clearance cap visitors fill[z]
local notation "edge[" z "]" => (st[z]).warmTransportCommonEdgeAllowed tag[z] mark[z] root[z] hFrozen[z]
  v r reg clearance cap visitors fill[z]
local notation "anchor[" z "]" => (st[z]).warmTransportOrderedIncomingAnchor tag[z] mark[z] root[z] hFrozen[z]
local notation "event[" z "]" => (st[z]).warmTransportClosedRetainedHeldEvent tag[z] mark[z] root[z] r sites

set_option maxHeartbeats 5000000 in
/-- All actual crossed source strata satisfy the local margin required for
the two-endpoint high-intensity comparison. The physical hypotheses are
pointwise unary bounds and threshold volumes on the original held law. -/
theorem ae_warmTransportCrossedHeldSigmaMargin_le
    (hb : 4 ≤ base) (hb30 : 30 < base) (quota : ℕ) (hQuota : 1 < quota)
    (hContract : Real.exp 1 * (12279600 / (base : ℝ)) < 1)
    (hWidth : r = torusMeshWidth b.side (base ^ (level + 1))) (hs₀ : 0 ≤ clearance) (hs : clearance ≤ r)
    {upper lower nominal η β βMin t₀ unmarked e γ : ℝ}
    (hLower : 0 < lower) (hNominal : 0 < nominal) (hr : nominal ≤ r)
    (hη : 0 < η) (hβMin : 0 < βMin) (hβ : βMin ≤ β) (ht₀ : 0 < t₀) (hTime : β ≤ t₀ * r ^ 2)
    (hUnmarked : 0 < unmarked) (he : 0 < e) (hγ : 0 < γ)
    (region : Child (base ^ (level + 1)) → Set X)
    (hCover : ∀ l : Child (base ^ (level + 1)), torusMeshCell b.side l ⊆ sites)
    (fallback : Measure Y) [IsProbabilityMeasure fallback]
    (c : Bool → ∀ z : Index, Fibre z → ℝ) (hc : ∀ s z, Measurable (c s z))
    (hc₀ : ∀ s z a, 0 ≤ c s z a) {bound : ℝ} (hcBound : ∀ s z a, c s z a ≤ bound)
    {clear route : ℝ} :
    let α := η / (halfPieces ⌊t₀ * r ^ 2 / β⌋₊ : ℝ)
    let hα : 0 ≤ α := div_nonneg hη.le (Nat.cast_nonneg _)
    let first := fun s : Bool ↦ if s then ancestor y (level + 1) else ancestor x (level + 1)
    let cell := torusMeshCell b.side (m := base ^ (level + 1))
    let home := fun (z : Active) (a : Held[z]) (i : I[z]) ↦ torusRouteHome b.side
      (pow_pos (by omega : 0 < base) (level + 1)) (anchor[z] a i)
    let low := lower / r ^ 3
    let M := max upper 2 / r ^ 3
    let B := 4 * Real.pi * clearance ^ 3
    let G := max 1 (2 / lower)
    let c₀ := η * βMin / (3 * t₀)
    let interaction := 56 * M * B + (max (2 / ((unmarked / 160) * c₀)) (2 / (e * (γ * c₀))) / nominal) * (2 * G - 1)
    let rate := Real.sqrt (Real.exp
      ((54 * (10233 * (base : ℝ)) / (1 - Real.exp 1 * (12279600 / (base : ℝ))) + 1) *
        (interaction * (379 * (base : ℝ) * 61 ^ 3))) - 1)
    let d := fun s : Bool ↦ α * (volume : Measure X).real (region (first s))
    quota = warmRoundedMarkQuota unmarked α r →
    (hU : ∀ s : Bool, MeasurableSet (region (first s))) →
    (hVolume : ∀ s : Bool, γ * r ^ 3 ≤ (volume : Measure X).real (region (first s))) →
    (∀ s (z : Active) a, c s (.inr z) a = deletionLabelWeight (weight[z] α (cell (first s)) (region (first s))) a) →
    (∀ z : Active, ∀ᵐ a ∂ν (.inr z),
      (∀ i p, norm[z] i (a, p) ≤ upper / r ^ 3) ∧
      (∀ i j, (periodicGrid (base ^ (level + 1))).Adj (home z a i) (home z a j) →
        r ^ 3 / 2 ≤ (volume : Measure X).real (edge[z] (home z a i) i j low a)) ∧
      ∀ s : Bool, (((labels[z] (cell (first s)) a).card : ℝ) * (M * (((2 * cap : ℕ) : ℝ) * B))) / d s ≤ clear) →
    M * (((cap + 1 : ℕ) : ℝ) * B) ≤ 1 / 8 →
    interaction * (379 * (base : ℝ) * 61 ^ 3) ≤ (319 * (10233 * (base : ℝ)))⁻¹ →
    rate ≤ route →
    let R := warmTransportCrossedHeldSourceLabelledRoute (b := b) (T := T) (k := k) (depth := level + 1) hb x y quota
      v r reg clearance cap visitors α region hα
    let L := fun s ↦ @warmTransportCrossedHeldSourceLabelledReadout b T k base (level + 1) x y
      v r reg clearance cap visitors q hq hq₁ sites hSites low fallback s
    let H := fun s ↦ @warmTransportCrossedHeldSourceHitKernel b T k
      v r reg clearance cap visitors q hq hq₁ (cell (first s)) sites (region (first s))
      (measurableSet_torusMeshCell b.side (first s)) hSites (hU s) (d s)
    let hd : ∀ s, 0 < d s := fun s ↦ mul_pos
      (by dsimp [α]; unfold halfPieces; positivity)
      ((show 0 < γ * r ^ 3 by have := hNominal.trans_le hr; positivity).trans_le (hVolume s))
    let _ (s) (z) : IsFiniteKernel (H s z) := isFiniteKernel_warmTransportCrossedHeldSourceHitKernel
      (b := b) (T := T) (k := k) v r reg clearance cap visitors hq hq₁
      (measurableSet_torusMeshCell b.side (first s)) hSites (hU s) (hd s) z
    let _ (s) (z) : IsMarkovKernel (L s z) := isMarkovKernel_warmTransportCrossedHeldSourceLabelledReadout
      (b := b) (T := T) (k := k) (depth := level + 1) x y v r reg clearance cap visitors
      hq hq₁ hSites low fallback s z
    ∀ s z, ∀ᵐ a ∂ν z, e / 2 ≤ c false z a → e / 2 ≤ c true z a →
      warmTransportRouteAcceptance (R z) A[z] a = 1 →
      let C := warmTransportAcceptedReadout (R z) A[z] (L s z)
      let _ : IsMarkovKernel C := isMarkovKernel_warmTransportAcceptedReadout (R z) A[z] hA[z] (L s z)
      let _ : IsFiniteKernel (warmTransportIntensityKernel C (hc s z)) :=
        isFiniteKernel_warmTransportIntensityKernel C (hc s z) (hcBound s z)
      ((H s z a).toSignedMeasure - (warmTransportIntensityKernel C (hc s z) a).toSignedMeasure).totalVariation univ ≤
        ENNReal.ofReal (clear + route * c s z a) := by
  intro α hα first cell home low M B G c₀ interaction rate d hRound hU hVolume hCeq hGeom hBudget
    hInteraction hRate R L H hd hH hL s z
  cases z with
  | inl z =>
    apply Eventually.of_forall
    intro a _ _ hAccept
    have hReject : warmTransportRouteAcceptance (R (.inl z)) A[.inl z] a = 0 := by
      simp [R, warmTransportRouteAcceptance, warmTransportCrossedHeldSourceLabelledRoute,
        warmTransportCrossedHeldSourceLabelledAcceptance, Kernel.const_apply,
        measureReal_def, Measure.dirac_apply' _ MeasurableSet.of_discrete]
    rw [hReject] at hAccept
    exact (zero_ne_one hAccept).elim
  | inr z =>
    have hGibbs := (rep z.1).ae_warmTransportCrossedHeldGibbsKernel_eq_normalized_raw z.2.1
      v r reg clearance cap visitors hq hq₁ hSites z.2.2
    have hEvent : ∀ᵐ a ∂ν (.inr z), a ∈ event[z] := by
      change ∀ᵐ a ∂(rep z.1).warmTransportCrossedHeldFibreMeasure z.2.1 v r reg clearance cap visitors q sites z.2.2,
        a ∈ event[z]
      rw [(rep z.1).warmTransportCrossedHeldFibreMeasure_eq_smul_exterior z.2.1
        v r reg clearance cap visitors hq hq₁ hSites z.2.2]
      exact Measure.ae_smul_measure (ae_restrict_mem
        ((st[z]).measurableSet_warmTransportClosedRetainedHeldEvent tag[z] mark[z] root[z] r sites hSites)) _
    filter_upwards [hGibbs, hEvent, hGeom z] with a hRaw ha hLocal
    intro hFalse hTrue hAccept
    let _ : IsMarkovKernel (R (.inr z)) := isMarkovKernel_warmTransportCrossedHeldSourceLabelledRoute
      (b := b) (T := T) (k := k) (depth := level + 1) hb x y quota v r reg clearance cap visitors α region hα (.inr z)
    let _ : IsMarkovKernel κ[z] := (rep z.1).isMarkovKernel_warmTransportCrossedHeldGibbsKernel z.2.1
      v r reg clearance cap visitors hq hq₁ hSites z.2.2
    have hAccept' : warmTransportRouteAcceptance ((st[z]).warmTransportHeldPhysicalKernel
        tag[z] mark[z] root[z] r quota (depth := level + 1) hb x y)
        (Prod.snd ⁻¹' {WarmRouteOutput.rejected}ᶜ) a = 1 := by
      have h := warmTransportCrossedHeldSourceLabelledRoute_acceptance (depth := level + 1)
        hb x y quota v r reg clearance cap visitors α region hα (.inr z) a
      exact h.symm.trans hAccept
    have hPattern := (st[z]).warmTransportHeldPhysicalKernel_patternAccepted_of_acceptance_one
      tag[z] mark[z] root[z] r quota hb x y a hAccept'
    have hAccept₀ : R (.inr z) a (Prod.mk a ⁻¹' A[.inr z]) ≠ 0 := by
      intro h0
      change (R (.inr z) a (Prod.mk a ⁻¹' A[.inr z])).toReal = 1 at hAccept
      rw [h0, ENNReal.toReal_zero] at hAccept
      exact zero_ne_one hAccept
    have hEnds (l : Child (base ^ (level + 1)))
        (hl : l = ancestor x (level + 1) ∨ l = ancestor y (level + 1)) :
        e / 2 ≤ deletionLabelWeight (weight[z] α (cell l) (region l)) a := by
      rcases hl with rfl | rfl
      · rw [hCeq false z a] at hFalse
        exact hFalse
      · rw [hCeq true z a] at hTrue
        exact hTrue
    have hVolume' (l : Child (base ^ (level + 1)))
        (hl : l = ancestor x (level + 1) ∨ l = ancestor y (level + 1)) :
        γ * r ^ 3 ≤ (volume : Measure X).real (region l) := by
      rcases hl with rfl | rfl
      · exact hVolume false
      · exact hVolume true
    have hNamed := (rep z.1).warmTransportCrossedLabelledEndpoint_signedMargin_le
      z.2.1 ord[z] res[z] hOrd[z] hFrozen[z] v r reg clearance cap visitors fill[z]
      (x := x) (y := y) κ[z] (warmTransportCrossedHeldLocalFallback z) hb hb30 quota hContract a s
      hWidth hs₀ hs hLower hRaw.1 hLocal.1 hNominal hr hη hβMin hβ ht₀ hTime hUnmarked he hγ
      region sites hCover ha hPattern (hU s) hRaw.2 hRound hQuota hVolume' hEnds hLocal.2.1
      hBudget hInteraction
    let clearHere := (((labels[z] (cell (first s)) a).card : ℝ) * (M * (((2 * cap : ℕ) : ℝ) * B))) / d s
    have hLocalBound : ENNReal.ofReal (clearHere + rate * c s (.inr z) a) ≤
        ENNReal.ofReal (clear + route * c s (.inr z) a) :=
      ENNReal.ofReal_le_ofReal (add_le_add (hLocal.2.2 s) (mul_le_mul_of_nonneg_right hRate (hc₀ s (.inr z) a)))
    have hMargin := warmTransportCrossedHeldSourceLabelledMargin_of_signed (depth := level + 1) x y
      v r reg clearance cap visitors hq hq₁ hSites low fallback s z (R (.inr z)) a
      (measurableSet_torusMeshCell b.side (first s)) (hU s) (hd s) (c s (.inr z)) (hc s (.inr z))
      (hc₀ s (.inr z) a) (hcBound s (.inr z)) hAccept₀
      (ENNReal.ofReal (clearHere + rate * c s (.inr z) a))
    apply (hMargin ?_).trans hLocalBound
    rw [hCeq]
    exact hNamed

end
end BoseEinstein
