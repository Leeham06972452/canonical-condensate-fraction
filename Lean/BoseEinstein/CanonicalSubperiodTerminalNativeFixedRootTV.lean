import BoseEinstein.CanonicalSubperiodTerminalNativeAnchors
import BoseEinstein.CanonicalSubperiodTerminalNativeRouteTV
import BoseEinstein.CanonicalSubperiodTerminalNativeSupport
import BoseEinstein.DeletionTransportCanonicalRetainedReindex
import BoseEinstein.DeletionTransportMeasuredStratumComparison
import BoseEinstein.DeletionTransportStratumSiteSampler

/-! # Fixed-root route comparison in the measured physical cell -/
namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set GoodSiteRouting OpenArmFreezeContext
open scoped Classical ENNReal
open private deletionCanonicalUniformRouteLaw_congr from BoseEinstein.DeletionTransportFrozenStratumComparison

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
local notation "Free" => CanonicalFreeMarks D
local notation "Live" => {i : Fin b.particles // i ∉ F}
local notation "E[" c "]" => CanonicalSubperiodPairCellFibre b j c
local notation "out[" c "]" => canonicalSubperiodPairCellExteriorEquiv b j initial c
local notation "pos[" c "]" => canonicalSubperiodPairCellRetainedPositionsEquiv b j initial c
local notation "R[" c "]" => canonicalSubperiodPairCellNamedRetained b j initial c
local notation "lift[" c "]" => canonicalSubperiodPairCellRetainedEquiv b j initial c
local notation "tag[" root "]" => canonicalSubperiodPairOriginalRootTag b F s τ σ root
local notation "density" => canonicalSubperiodRecordedArmDensity b v hr (Subtype.val (Prod.fst ac))
  (Subtype.val (Prod.snd ac)) Finset.univ F radius regularity clearance anchorCap visitorCap baseline fill
local notation "anchor" => canonicalSubperiodRouteArmAnchor b (Subtype.val (Prod.fst ac))
  (Subtype.val (Prod.snd ac)) F
local notation "paired" => canonicalSubperiodPairedArmFactor b v hr (Subtype.val (Prod.fst ac))
  (Subtype.val (Prod.snd ac)) F radius regularity clearance anchorCap visitorCap baseline fill
local notation "named" => canonicalSubperiodTerminalRepresentativeKernel b j v l hr radius regularity clearance
  anchorCap visitorCap baseline fill
local notation "gibbs" => canonicalSubperiodTerminalGibbsKernel b j v l hr radius regularity clearance
  anchorCap visitorCap baseline fill
local notation "rawGibbs" => canonicalSubperiodTerminalRepresentativeRawGibbs b j v hr radius regularity clearance
  anchorCap visitorCap baseline fill
local notation "weight" => canonicalSubperiodPairCellEndpointWeight b j v hr radius regularity clearance
  anchorCap visitorCap baseline fill
local notation "intensity" => canonicalSubperiodTerminalCellIntensity v hr radius regularity clearance
  anchorCap visitorCap baseline fill
local notation "fixed" => canonicalSubperiodPairCellFixedRootEndpointLaw b j v hr radius regularity clearance
  anchorCap visitorCap baseline fill

set_option maxHeartbeats 4500000 in
/-- At a physical exterior with a positive completion, the fixed-original-root
endpoint mixtures satisfy the route comparison on the actual chosen Gibbs
kernel. Interior sites use uniform draws from the retained physical home
fibres, and the endpoint atoms are the actual native unary masses. -/
theorem canonicalSubperiodPairCellFixedRootEndpointLaw_totalVariation_le
    {base depth level : ℕ} {Good : (i : ℕ) → Child (base ^ i) → Prop}
    {O : (i : ℕ) → Child (base ^ i) → Option (Obstacle base)} {x y : ℕ → Child base}
    (hb : 4 ≤ base) (hj : level < depth) (hb30 : 30 < base) (hAccept : Accepted depth Good O x y)
    (hChild : ∀ i < depth, ∀ (w : Child (base ^ i)) (u : Child base), Good i w → Safe (O i w) u →
      Good (i + 1) (nextPoint base i (w, u)))
    (hContract : Real.exp 1 * (12279600 / (base : ℝ)) < 1)
    (hm : 0 < base ^ (level + 1))
    (hRadius : radius = torusMeshWidth b.side (base ^ (level + 1)))
    (hLarge : 1 ≤ radius)
    (hDistinct : ancestor x (level + 1) ≠ ancestor y (level + 1))
    (hl : 0 < l) (hSide : r ≤ b.side.val ^ 2) (cutoff : ℝ)
    (c : CanonicalSubperiodPairCellCode b j (base ^ (level + 1))) (p : E[c])
    (hCompact : canonicalSubperiodPhysicalCompactPairs b j
      (torusMeshWidth b.side (base ^ (level + 1))) p.1 = c.1)
    (hPins : CanonicalSubperiodFrozenIncomingPins b (t := r) F (out[c].symm p).1)
    (u : Live → Pos) (hu : ∀ i, paired (out[c].symm p).1 i (u i) ≠ 0)
    (huOut : ∀ i : {i : Live // i ∉ R[c]}, u i.val = (out[c].symm p).2 i)
    (hGibbs : named hl hSide cutoff hm c (out[c].symm p) = rawGibbs c (out[c].symm p))
    (hs : 0 ≤ clearance) (hsr : clearance ≤ radius)
    (hCell : ((visitorCap + anchorCap : ℕ) : ℝ) * (4 * Real.pi * clearance ^ 3) ≤ radius ^ 3 / 2)
    {lower upper q a : ℝ} (hLowerPos : 0 < lower) (hUpperPos : 0 < upper) (hq : 0 ≤ q)
    (ha : 0 < a) (hInteriorAtom : (2 / a) / radius ≤ q)
    (hUpper : ∀ (i : R[c]) d z, density (canonicalSubperiodRouteArm b F i.val d) ((out[c].symm p).1, z) ≤
      ENNReal.ofReal (upper / radius ^ 3))
    (hLower : ∀ (i : R[c]) d z, z ∈ canonicalSubperiodFixedAllowed b F clearance (out[c].symm p).1 →
      torusDistance b.side (anchor (out[c].symm p).1 i.val d) z ≤ 4 * radius →
      ENNReal.ofReal (lower / radius ^ 3) ≤ density (canonicalSubperiodRouteArm b F i.val d) ((out[c].symm p).1, z))
    (denom : Bool → ℝ) (hDenom : ∀ two, 0 ≤ denom two) (Q : Bool → Set Pos) (root : Free) :
    let site := fun two : Bool ↦ if two then ancestor y (level + 1) else ancestor x (level + 1)
    let home := fun i : R[c] ↦ torusRouteHome b.side hm
      (canonicalSubperiodPhysicalPairAnchor b j p.1 ((lift[c]).symm i).val 0)
    let eligible := fun w ↦ (Finset.univ : Finset R[c]).filter (fun i ↦ home i = w)
    let W := fun two (i : R[c]) ↦ weight hm c ((lift[c]).symm i) (site two) (denom two) (Q two) p
    let I := fun two ↦ intensity hm ⟨j, c⟩ (site two) (denom two) (Q two) p
    let vBall := 4 * Real.pi * clearance ^ 3
    let G := deletionRetainedUnaryDensityConstant lower upper
    let M := max G 2 / radius ^ 3
    let ratio := max 1 (2 * G)
    let d := 1 - M * (((visitorCap + anchorCap : ℕ) : ℝ) * vBall)
    let κ := 14 * (4 * M * vBall) + q * (ratio / d - 1)
    let bound := ENNReal.ofReal (Real.sqrt (Real.exp
      ((54 * (10233 * (base : ℝ)) / (1 - Real.exp 1 * (12279600 / (base : ℝ))) + 1) *
        (κ * (379 * (base : ℝ) * 61 ^ 3))) - 1))
    let _ := isMarkovKernel_canonicalSubperiodTerminalGibbsKernel b j v l hr radius regularity clearance
      anchorCap visitorCap baseline fill hl hSide cutoff hm c
    (∀ two, 0 < I two) →
    (∀ two i, W two i / I two ≤ q) →
    (∀ path : GoodRoutePath Good x y (level + 1), ∀ w ∈ path.val.val.support.toFinset,
      w ≠ site false → w ≠ site true → a * radius ^ 3 / 2 ≤ ((eligible w).card : ℝ)) →
    M * (((visitorCap + anchorCap : ℕ) : ℝ) * vBall) ≤ 1 / 2 →
    M * (((2 * anchorCap : ℕ) : ℝ) * vBall) ≤ 1 / 4 → M * vBall ≤ 1 / 8 →
    κ * (379 * (base : ℝ) * 61 ^ 3) ≤ (319 * (10233 * (base : ℝ)))⁻¹ →
    ((fixed hm c (gibbs hl hSide cutoff hm c) (site false) (denom false) (Q false) p root) -
      (fixed hm c (gibbs hl hSide cutoff hm c) (site true) (denom true) (Q true) p root)).totalVariation univ ≤
      bound + ENNReal.ofReal (6 * M * (anchorCap : ℝ) * vBall) + bound := by
  intro site home eligible W I vBall G M ratio d κ bound hMarkov hI hEndAtom hSupply hOuter hInner hOne hκ
  let e := (out[c]).symm p
  have hHome (i : R[c]) := canonicalSubperiodPairCellRepresentativeHome_mem b j hm c p i
  have hRetained (i : R[c]) : torusDistance b.side (anchor e.1 i.val 0) (anchor e.1 i.val 1) ≤ radius :=
    hRadius.symm ▸ canonicalSubperiodPairCellRepresentative_retained b j c p hCompact i
  have hW (two : Bool) (i : R[c]) : 0 ≤ W two i :=
    canonicalSubperiodPairCellEndpointWeight_nonneg b j v hr radius regularity clearance anchorCap visitorCap
      baseline fill hm (c := c) ((lift[c]).symm i) (site two) (hDenom two) (Q two) p
  have hWt (two : Bool) : ∑ i, W two i = I two := by
    exact (lift[c]).symm.sum_comp (fun a ↦ weight hm c a (site two) (denom two) (Q two) p)
  let endpoint (two : Bool) : PMF R[c] :=
    PMF.ofFinset (fun i ↦ ENNReal.ofReal (W two i / I two)) Finset.univ
      (by rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ div_nonneg (hW two i) (hI two).le),
              ← Finset.sum_div, hWt, div_self (hI two).ne', ENNReal.ofReal_one])
      (fun i hi ↦ (hi (Finset.mem_univ i)).elim)
  have hAtomEq (two : Bool) (i : R[c]) : (endpoint two).toMeasure.real {i} = W two i / I two := by
    rw [measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton i)]
    exact ENNReal.toReal_ofReal (div_nonneg (hW two i) (hI two).le)
  have hEndHome (two : Bool) (i : R[c]) (hi : i ∈ (endpoint two).support) : home i = site two := by
    by_contra hn
    have hz : W two i = 0 := by
      dsimp only [W, home] at *
      unfold canonicalSubperiodPairCellEndpointWeight
      exact ite_eq_right hn
    exact (PMF.mem_support_iff _ _).mp hi (by change ENNReal.ofReal (W two i / I two) = 0; simp [hz])
  let draw := deletionStratumSitePMF (site false) (site true) endpoint eligible
  have hDraw (path : GoodRoutePath Good x y (level + 1)) :=
    deletionStratumSitePMF_properties (site false) (site true) hDistinct endpoint eligible home
      path.val.val.support.toFinset hq (hEndHome false) (hEndHome true)
      (fun two i ↦ (hAtomEq two i).trans_le (hEndAtom two i))
      (fun w hw h₁ h₂ ↦ by
        have hCard := hSupply path w hw h₁ h₂
        have hNonempty : (eligible w).Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp
          ((show 0 < a * radius ^ 3 / 2 by positivity).trans_le hCard : (0 : ℝ) < _))
        refine ⟨hNonempty, fun i hi ↦ (Finset.mem_filter.mp hi).2, ?_⟩
        have := deletionInteriorLabelProbability_le (eligible w) ha (zero_lt_one.trans_le hLarge)
          (c := 1) (α := 1) zero_lt_one (by simpa using deletionMarkingScale_subperiod hLarge)
          (by simpa using hCard)
        exact (by simpa using this : ((eligible w).card : ℝ)⁻¹ ≤ (2 / a) / radius).trans hInteriorAtom)
  let k := canonicalSubperiodPairCellRouteEmbedding b j c root
  let held := canonicalSubperiodPairCellRouteHeld b j c root p
  let eqv := (lift[c]).symm
  let k' := eqv.toEmbedding.trans k
  let held' := deletionCanonicalReindexHeld b tag[root] eqv k held
  have hResult := canonicalSubperiodMeasuredStratum_terminalTV_le b v hr ac.1.val ac.2.val tag[root]
    radius regularity clearance anchorCap visitorCap baseline fill hb hj hb30 hAccept hChild hContract
    hRadius e.1 u hu hPins R[c] home hHome hRetained hs hsr hCell hLowerPos hUpperPos hq hUpper hLower
    k' held' p.2.1 endpoint (fun _ ↦ draw)
    (fun two path ↦ by cases two; exact (hDraw path).1; exact (hDraw path).2.1)
    (fun path ↦ (hDraw path).2.2.1) (fun path ↦ (hDraw path).2.2.2) hOuter hInner hOne hκ
  obtain ⟨hFin, hTV⟩ := hResult
  let P := rawGibbs c e
  have hPi : deletionExteriorConditional volume
      (deletionRetainedPositionWeight R[c] (fun x y ↦ torusDistance b.side x y ≤ clearance)
        (canonicalSubperiodRetainedUnary b v hr ac.1.val ac.2.val F radius regularity clearance
          anchorCap visitorCap baseline fill e.1))
      (fun i : {i : Live // i ∉ R[c]} ↦ u i.val) = P := by
    rw [show (fun i : {i : Live // i ∉ R[c]} ↦ u i.val) = e.2 from funext huOut]
    rfl
  have hNative : gibbs hl hSide cutoff hm c p = P.map (fun z ↦ z ∘ (lift[c])) := by
    unfold canonicalSubperiodTerminalGibbsKernel
    rw [Kernel.comap_apply, Kernel.map_apply _ (pos[c]).measurable, hGibbs]
    rfl
  have hLaw (two : Bool) : fixed hm c (gibbs hl hSide cutoff hm c) (site two) (denom two) (Q two) p root =
      ∑ i : R[c], (endpoint two).toMeasure.real {i} •
        @deletionCanonicalUniformRouteLaw R[c] b tag[root] k' i held' e.1 p.2.1 _ hFin := by
    let GNative := gibbs hl hSide cutoff hm c
    let f (i : c.1) := (weight hm c i (site two) (denom two) (Q two) p / I two) •
      deletionCanonicalUniformRouteLaw b tag[root] k i held p.1 p.2.1 (GNative p)
    change ∑ i, f i = _
    rw [← eqv.sum_comp f]
    apply Finset.sum_congr rfl
    intro i _
    let hFiniteP : IsFiniteMeasure P := hPi ▸ hFin
    have hRoute :
      deletionCanonicalUniformRouteLaw b tag[root] k (eqv i) held p.1 p.2.1 (GNative p) =
        @deletionCanonicalUniformRouteLaw R[c] b tag[root] k' i held' e.1 p.2.1 _ hFin := by
      calc
        deletionCanonicalUniformRouteLaw b tag[root] k (eqv i) held p.1 p.2.1 (GNative p) =
            deletionCanonicalUniformRouteLaw b tag[root] k (eqv i) held p.1 p.2.1
              (P.map (fun z ↦ z ∘ (lift[c]))) :=
          deletionCanonicalUniformRouteLaw_congr b tag[root] k rfl held p.1 p.2.1 hNative
        _ = deletionCanonicalUniformRouteLaw b tag[root] k' i held' e.1 p.2.1 P :=
          deletionCanonicalUniformRouteLaw_reindex b tag[root] eqv k i held p.1 p.2.1 P
        _ = _ := @deletionCanonicalUniformRouteLaw_congr R[c] b tag[root] k' i i rfl held' e.1 p.2.1 _ _
          hFiniteP hFin hPi.symm
    exact congrArg₂ (fun (q : ℝ) (m : SignedMeasure (SubperiodRemainder b)) ↦ q • m)
      (hAtomEq two i).symm hRoute
  rw [hLaw false, hLaw true]
  exact hTV

end
end BoseEinstein


