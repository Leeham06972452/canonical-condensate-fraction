import BoseEinstein.CanonicalSubperiodTerminalCellRectangle
import BoseEinstein.CanonicalSubperiodTerminalNativeAcceptedTV

/-! # The canonical subperiod rectangle from the actual route comparison -/
namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set GoodSiteRouting OpenArmFreezeContext
open scoped Classical ENNReal

noncomputable section

variable (b : Box) (v : Interaction) (T : Temperature) (l : ℝ) {r : ℝ} (hr : 0 < r)
  (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
  (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
  (fill : SubperiodSplitArm b)

local notation "Pos" => Torus b.side
local notation "ν[" cutoff "," hm "]" => canonicalSubperiodTerminalCellEnvironment b v l hr radius regularity
  clearance anchorCap visitorCap baseline fill T cutoff hm
local notation "L[" hm "," site "," Q "]" => canonicalSubperiodTerminalIntensity v hr radius regularity
  clearance anchorCap visitorCap baseline fill hm site (Measure.real (volume : Measure Pos) Q) Q
local notation "η[" cutoff "," hm "]" => canonicalSubperiodTerminalCellMarginal v l hr radius regularity clearance
  anchorCap visitorCap baseline fill cutoff hm
local notation "F[" j "]" => Subtype.val (Sigma.fst (Sigma.fst j))
local notation "D[" j "]" => subperiodSplitRecordedMarkSet b F[j] (Sigma.snd (Sigma.fst j))
local notation "τ[" j "]" => canonicalRecordedAnchorRepresentative D[j] (Sigma.fst (Sigma.snd j))
local notation "σ[" j "]" => canonicalRecordedAnchorRepresentative D[j] (Sigma.fst (Sigma.snd (Sigma.snd j)))
local notation "initial[" j "]" => canonicalRepresentativeFreeAnchors D[j] τ[j]
local notation "ac[" j "]" => Equiv.symm (canonicalFreeAssignmentPairNames D[j] τ[j] σ[j])
  (Sigma.snd (Sigma.snd (Sigma.snd j)), initial[j])
local notation "R[" k "]" => canonicalSubperiodPairCellNamedRetained b (Sigma.fst k) initial[Sigma.fst k] (Sigma.snd k)
local notation "lift[" k "]" => canonicalSubperiodPairCellRetainedEquiv b (Sigma.fst k) initial[Sigma.fst k] (Sigma.snd k)
local notation "out[" k "]" => canonicalSubperiodPairCellExteriorEquiv b (Sigma.fst k) initial[Sigma.fst k] (Sigma.snd k)

set_option maxHeartbeats 3500000 in
/-- The canonical subperiod rectangle with its explicit physical route
error. The transport bound follows from the actual native Gibbs kernel
and the retained home supply on accepted paths. -/
theorem canonicalTerminalRectangle_ge_of_subperiodPhysicalRoutes
    (hl : 0 < l) (ht : l + r = T.val⁻¹ / 2) (hZ : 0 < interactionPartitionFunction b v T)
    (hSide : r ≤ b.side.val ^ 2) (hN : 0 < b.particles) (hRange : confinementRange v ≤ radius)
    {ε cutoff : ℝ} (hε : 0 < ε) (hCutoff : 0 < cutoff) (hCutoffHalf : cutoff ≤ 1 / 2)
    (hScale : ε ≤ cutoff ^ (4 * (anchorCap + 1)))
    (hCutoffSmall : 2 * (2 : ℝ) ^ (2 * anchorCap) * cutoff ≤ 1 / 3)
    (hMean : ∀ (τ σ : Equiv.Perm (Fin b.particles)) (F : Finset (Fin b.particles))
      (root : Fin b.particles) (hRoot : root ∉ F) (x y : Pos),
      SubperiodSplitDeficitBoundAE b root v l hr τ σ F hRoot radius regularity clearance
        anchorCap visitorCap baseline fill ε x y)
    {base depth level : ℕ} {x y : ℕ → Child base}
    (hb : 4 ≤ base) (hj : level < depth) (hb30 : 30 < base)
    (hContract : Real.exp 1 * (12279600 / (base : ℝ)) < 1)
    (hm : 0 < base ^ (level + 1))
    (hRadius : radius = torusMeshWidth b.side (base ^ (level + 1)))
    (hLarge : 1 ≤ radius)
    (hDistinct : ancestor x (level + 1) ≠ ancestor y (level + 1))
    (hs : 0 ≤ clearance) (hsr : clearance ≤ radius)
    (hCell : ((visitorCap + anchorCap : ℕ) : ℝ) * (4 * Real.pi * clearance ^ 3) ≤ radius ^ 3 / 2)
    {lower upper a δ e D errU errV reject localU localV replU replV : ℝ}
    (hLowerPos : 0 < lower) (hUpperPos : 0 < upper) (ha : 0 < a)
    (hδ : 0 < δ) (hδe : δ ≤ e) (hD : 0 < D)
    {U V : Set Pos} (hU : MeasurableSet U) (hV : MeasurableSet V)
    (hvolU : 0 < (volume : Measure Pos).real U) (hvolV : 0 < (volume : Measure Pos).real V)
    (accept : CanonicalSubperiodTerminalExterior b (base ^ (level + 1)) → ℝ)
    (hAccept : Measurable accept) (hProb : ∀ᵐ p ∂ν[cutoff,hm], accept p ∈ Icc (0 : ℝ) 1) :
    let siteU := ancestor x (level + 1)
    let siteV := ancestor y (level + 1)
    let vBall := 4 * Real.pi * clearance ^ 3
    let G := deletionRetainedUnaryDensityConstant lower upper
    let M := max G 2 / radius ^ 3
    let ratio := max 1 (2 * G)
    let d := 1 - M * (((visitorCap + anchorCap : ℕ) : ℝ) * vBall)
    let q := max ((2 / a) / radius) ((2 * (max G 2 / d) / δ) / radius)
    let κ := 14 * (4 * M * vBall) + q * (ratio / d - 1)
    let bound := Real.sqrt (Real.exp
      ((54 * (10233 * (base : ℝ)) / (1 - Real.exp 1 * (12279600 / (base : ℝ))) + 1) *
        (κ * (379 * (base : ℝ) * 61 ^ 3))) - 1)
    let routeError := bound + 6 * M * (anchorCap : ℝ) * vBall + bound
    M * (((visitorCap + anchorCap : ℕ) : ℝ) * vBall) ≤ 1 / 2 →
    M * (((2 * anchorCap : ℕ) : ℝ) * vBall) ≤ 1 / 4 → M * vBall ≤ 1 / 8 →
    κ * (379 * (base : ℝ) * 61 ^ 3) ≤ (319 * (10233 * (base : ℝ)))⁻¹ →
    (∫ p, |L[hm,siteU,U] p - e| ∂ν[cutoff,hm]) ≤ errU →
    (∫ p, |L[hm,siteV,V] p - e| ∂ν[cutoff,hm]) ≤ errV →
    (∫ p, 1 - accept p ∂ν[cutoff,hm]) ≤ reject →
    CanonicalSubperiodTerminalEndpointBounds b v T l hr radius regularity clearance anchorCap
      visitorCap baseline fill siteU U cutoff 1 D localU replU →
    CanonicalSubperiodTerminalEndpointBounds b v T l hr radius regularity clearance anchorCap
      visitorCap baseline fill siteV V cutoff 1 D localV replV →
    (∀ k, ∀ᵐ p ∂η[cutoff,hm] k,
      0 < commonDeletionWeight e δ (L[hm,siteU,U] ⟨k, p⟩) (L[hm,siteV,V] ⟨k, p⟩) * accept ⟨k, p⟩ →
      let f := (out[k]).symm p
      let home := fun i : R[k] ↦ torusRouteHome b.side hm
        (canonicalSubperiodPhysicalPairAnchor b k.1 p.1 ((lift[k]).symm i).val 0)
      let eligible := fun w ↦ (Finset.univ : Finset R[k]).filter (fun i ↦ home i = w)
      let density := canonicalSubperiodRecordedArmDensity b v hr (ac[k.1]).1.val (ac[k.1]).2.val Finset.univ
        F[k.1] radius regularity clearance anchorCap visitorCap baseline fill
      let anchor := canonicalSubperiodRouteArmAnchor b (ac[k.1]).1.val (ac[k.1]).2.val F[k.1]
      (∀ (i : R[k]) d z, density (canonicalSubperiodRouteArm b F[k.1] i.val d) (f.1, z) ≤
        ENNReal.ofReal (upper / radius ^ 3)) ∧
      (∀ (i : R[k]) d z, z ∈ canonicalSubperiodFixedAllowed b F[k.1] clearance f.1 →
        torusDistance b.side (anchor f.1 i.val d) z ≤ 4 * radius →
        ENNReal.ofReal (lower / radius ^ 3) ≤ density (canonicalSubperiodRouteArm b F[k.1] i.val d) (f.1, z)) ∧
      ∃ (Good : (i : ℕ) → Child (base ^ i) → Prop) (O : (i : ℕ) → Child (base ^ i) → Option (Obstacle base)),
        Accepted depth Good O x y ∧
        (∀ i < depth, ∀ (w : Child (base ^ i)) (u : Child base), Good i w → Safe (O i w) u →
          Good (i + 1) (nextPoint base i (w, u))) ∧
        ∀ path : GoodRoutePath Good x y (level + 1), ∀ w ∈ path.val.val.support.toFinset,
          w ≠ siteU → w ≠ siteV → a * radius ^ 3 / 2 ≤ ((eligible w).card : ℝ)) →
    let μ := uniformInsertedRoot b.side
    ENNReal.ofReal ((e - 2 * (errU + errV) - e * reject - e * routeError / 2 - replU - replV) / D) *
        (μ U * μ V) ≤ ∫⁻ p in U ×ˢ V, canonicalOpenCycleKernel b v T p.1 p.2 ∂μ.prod μ := by
  intro siteU siteV vBall G M ratio d q κ bound routeError hOuter hInner hOne hκ hErrU hErrV
    hReject hBoundsU hBoundsV hPhysical μ
  have hRouteError : 0 ≤ routeError := by
    have hG : 0 ≤ max G 2 := (by norm_num : (0 : ℝ) ≤ 2).trans (le_max_right G 2)
    have hR := zero_lt_one.trans_le hLarge
    dsimp only [routeError, bound, M, vBall]
    positivity
  let Q (two : Bool) := if two then V else U
  have hQ (two : Bool) : 0 < (volume : Measure Pos).real (Q two) := by cases two; exact hvolU; exact hvolV
  have hErrU' : (∫ p, |canonicalSubperiodTerminalIntensity v hr radius regularity clearance anchorCap
      visitorCap baseline fill hm siteU (1 * (volume : Measure Pos).real U) U p - e| ∂ν[cutoff,hm]) ≤ errU := by
    simpa only [one_mul] using hErrU
  have hErrV' : (∫ p, |canonicalSubperiodTerminalIntensity v hr radius regularity clearance anchorCap
      visitorCap baseline fill hm siteV (1 * (volume : Measure Pos).real V) V p - e| ∂ν[cutoff,hm]) ≤ errV := by
    simpa only [one_mul] using hErrV
  have h := canonicalTerminalRectangle_ge_of_subperiodPhysicalSamplers b v T l hr radius regularity clearance
    anchorCap visitorCap baseline fill hl ht hZ hSide hN hRange (hLarge.trans' zero_le_one) hε hCutoff hCutoffHalf hScale
    hCutoffSmall hMean hm siteU siteV hU hV hvolU hvolV (α := 1) zero_lt_one hD accept hAccept hProb
    hδ.le hδe hRouteError hErrU' hErrV' hReject hBoundsU hBoundsV
  simpa only [one_mul] using h (by
    rintro ⟨j, c⟩
    have hTV := canonicalSubperiodPairCellFixedRootEndpointLaw_totalVariation_le_ae b j v l hr radius regularity
      clearance anchorCap visitorCap baseline fill hb hj hb30 hContract hm hRadius hLarge hDistinct hl hSide cutoff
      c hs hsr hCell hLowerPos hUpperPos ha hδ hδe Q hQ (fun p ↦ accept ⟨⟨j, c⟩, p⟩) hOuter hInner hOne hκ
      (hPhysical ⟨j, c⟩)
    simpa [Q, siteU, siteV, canonicalSubperiodTerminalIntensity, routeError, bound, κ, q, ratio, d, M, G, vBall] using hTV)

end
end BoseEinstein


