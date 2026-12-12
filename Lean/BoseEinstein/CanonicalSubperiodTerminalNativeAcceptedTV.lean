import BoseEinstein.CanonicalSubperiodTerminalNativeEndpointAtoms
import BoseEinstein.CanonicalDeletionEndpointAffinity

/-! # The accepted physical comparison almost everywhere in its native cell -/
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
local notation "Free" => CanonicalFreeMarks D
local notation "E[" c "]" => CanonicalSubperiodPairCellFibre b j c
local notation "out[" c "]" => canonicalSubperiodPairCellExteriorEquiv b j initial c
local notation "R[" c "]" => canonicalSubperiodPairCellNamedRetained b j initial c
local notation "lift[" c "]" => canonicalSubperiodPairCellRetainedEquiv b j initial c
local notation "density" => canonicalSubperiodRecordedArmDensity b v hr (Subtype.val (Prod.fst ac))
  (Subtype.val (Prod.snd ac)) Finset.univ F radius regularity clearance anchorCap visitorCap baseline fill
local notation "anchor" => canonicalSubperiodRouteArmAnchor b (Subtype.val (Prod.fst ac))
  (Subtype.val (Prod.snd ac)) F
local notation "gibbs" => canonicalSubperiodTerminalGibbsKernel b j v l hr radius regularity clearance
  anchorCap visitorCap baseline fill
local notation "marginal" => canonicalSubperiodTerminalCellMarginal v l hr radius regularity clearance
  anchorCap visitorCap baseline fill
local notation "weight" => canonicalSubperiodPairCellEndpointWeight b j v hr radius regularity clearance
  anchorCap visitorCap baseline fill
local notation "intensity" => canonicalSubperiodTerminalCellIntensity v hr radius regularity clearance
  anchorCap visitorCap baseline fill
local notation "fixed" => canonicalSubperiodPairCellFixedRootEndpointLaw b j v hr radius regularity clearance
  anchorCap visitorCap baseline fill

set_option maxHeartbeats 3200000 in
/-- On an accepted native cell the actual two endpoint mixtures satisfy the
fixed-original-name bound simultaneously for every original root. Only the
route geometry and the physical arm density bounds are needed on the
accepted region. The Gibbs support and endpoint atom bounds follow from
the actual native disintegration and the common intensity cutoff. -/
theorem canonicalSubperiodPairCellFixedRootEndpointLaw_totalVariation_le_ae
    {base depth level : ℕ} {x y : ℕ → Child base}
    (hb : 4 ≤ base) (hj : level < depth) (hb30 : 30 < base)
    (hContract : Real.exp 1 * (12279600 / (base : ℝ)) < 1)
    (hm : 0 < base ^ (level + 1))
    (hRadius : radius = torusMeshWidth b.side (base ^ (level + 1)))
    (hLarge : 1 ≤ radius)
    (hDistinct : ancestor x (level + 1) ≠ ancestor y (level + 1))
    (hl : 0 < l) (hSide : r ≤ b.side.val ^ 2) (cutoff : ℝ)
    (c : CanonicalSubperiodPairCellCode b j (base ^ (level + 1)))
    (hs : 0 ≤ clearance) (hsr : clearance ≤ radius)
    (hCell : ((visitorCap + anchorCap : ℕ) : ℝ) * (4 * Real.pi * clearance ^ 3) ≤ radius ^ 3 / 2)
    {lower upper a δ e : ℝ} (hLowerPos : 0 < lower) (hUpperPos : 0 < upper)
    (ha : 0 < a) (hδ : 0 < δ) (hδe : δ ≤ e)
    (Q : Bool → Set Pos) (hQ : ∀ two, 0 < (volume : Measure Pos).real (Q two))
    (accept : E[c] → ℝ) :
    let site := fun two : Bool ↦ if two then ancestor y (level + 1) else ancestor x (level + 1)
    let denom := fun two ↦ (volume : Measure Pos).real (Q two)
    let I := fun p two ↦ intensity hm ⟨j, c⟩ (site two) (denom two) (Q two) p
    let η := marginal cutoff hm ⟨j, c⟩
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
    let _ := isMarkovKernel_canonicalSubperiodTerminalGibbsKernel b j v l hr radius regularity clearance
      anchorCap visitorCap baseline fill hl hSide cutoff hm c
    M * (((visitorCap + anchorCap : ℕ) : ℝ) * vBall) ≤ 1 / 2 →
    M * (((2 * anchorCap : ℕ) : ℝ) * vBall) ≤ 1 / 4 → M * vBall ≤ 1 / 8 →
    κ * (379 * (base : ℝ) * 61 ^ 3) ≤ (319 * (10233 * (base : ℝ)))⁻¹ →
    (∀ᵐ p ∂η, 0 < commonDeletionWeight e δ (I p false) (I p true) * accept p →
      let home := fun i : R[c] ↦ torusRouteHome b.side hm
        (canonicalSubperiodPhysicalPairAnchor b j p.1 ((lift[c]).symm i).val 0)
      let eligible := fun w ↦ (Finset.univ : Finset R[c]).filter (fun i ↦ home i = w)
      (∀ (i : R[c]) d z, density (canonicalSubperiodRouteArm b F i.val d) ((out[c].symm p).1, z) ≤
        ENNReal.ofReal (upper / radius ^ 3)) ∧
      (∀ (i : R[c]) d z, z ∈ canonicalSubperiodFixedAllowed b F clearance (out[c].symm p).1 →
        torusDistance b.side (anchor (out[c].symm p).1 i.val d) z ≤ 4 * radius →
        ENNReal.ofReal (lower / radius ^ 3) ≤ density (canonicalSubperiodRouteArm b F i.val d) ((out[c].symm p).1, z)) ∧
      ∃ (Good : (i : ℕ) → Child (base ^ i) → Prop) (O : (i : ℕ) → Child (base ^ i) → Option (Obstacle base)),
        Accepted depth Good O x y ∧
        (∀ i < depth, ∀ (w : Child (base ^ i)) (u : Child base), Good i w → Safe (O i w) u →
          Good (i + 1) (nextPoint base i (w, u))) ∧
        ∀ path : GoodRoutePath Good x y (level + 1), ∀ w ∈ path.val.val.support.toFinset,
          w ≠ site false → w ≠ site true → a * radius ^ 3 / 2 ≤ ((eligible w).card : ℝ)) →
    ∀ᵐ p ∂η, 0 < commonDeletionWeight e δ (I p false) (I p true) * accept p → ∀ root : Free,
      ((fixed hm c (gibbs hl hSide cutoff hm c) (site false) (denom false) (Q false) p root) -
        (fixed hm c (gibbs hl hSide cutoff hm c) (site true) (denom true) (Q true) p root)).totalVariation univ ≤
        ENNReal.ofReal (bound + 6 * M * (anchorCap : ℝ) * vBall + bound) := by
  intro site denom I η vBall G M ratio d q κ bound hMarkov hOuter hInner hOne hκ hPhysical
  have hCompletion := canonicalSubperiodTerminalCellMarginal_positiveCompletion_ae b j v l hr radius
    regularity clearance anchorCap visitorCap baseline fill hl hSide cutoff hm c
  have hVersion := canonicalSubperiodTerminalRepresentativeKernel_eq_rawGibbs_ae b j v l hr radius
    regularity clearance anchorCap visitorCap baseline fill hl hSide cutoff hm c
  filter_upwards [hCompletion, hVersion, hPhysical] with p hp hGibbs hPhys
  intro hpWeight root
  obtain ⟨hCompact, hPins, u, huOut, hu⟩ := hp
  obtain ⟨hUpper, hLower, Good, O, hAccept, hChild, hSupply⟩ := hPhys hpWeight
  have hWeight₀ := (commonDeletionWeight_mem_Icc hδ.le hδe (I p false) (I p true)).1
  have hWeight : 0 < commonDeletionWeight e δ (I p false) (I p true) :=
    lt_of_le_of_ne hWeight₀ fun hz ↦ by rw [← hz, zero_mul] at hpWeight; exact lt_irrefl _ hpWeight
  have hCut : δ / 2 ≤ min (I p false) (I p true) := by
    by_contra hn
    rw [commonDeletionWeight, ite_eq_right hn] at hWeight
    exact lt_irrefl _ hWeight
  have hI (two : Bool) : δ / 2 ≤ I p two := by
    cases two
    · exact hCut.trans (min_le_left ..)
    · exact hCut.trans (min_le_right ..)
  have hd : 0 < d := by dsimp only [d]; linarith only [hOuter]
  have hq : 0 ≤ q := (by positivity : 0 ≤ (2 / a) / radius).trans (le_max_left ..)
  have hAtom (two : Bool) (i : R[c]) :
      weight hm c ((lift[c]).symm i) (site two) (denom two) (Q two) p / I p two ≤ q :=
    (canonicalSubperiodPairCellEndpointProbability_le b j v hr radius regularity clearance anchorCap
      visitorCap baseline fill hm hRadius hLarge c p hCompact hPins u hu huOut hs hsr hCell
      hLowerPos hUpperPos hδ hUpper hLower (site two) (Q two) (hQ two) ((lift[c]).symm i) hd (hI two)).trans
      (le_max_right ..)
  have h := canonicalSubperiodPairCellFixedRootEndpointLaw_totalVariation_le b j v l hr radius regularity clearance
    anchorCap visitorCap baseline fill hb hj hb30 hAccept hChild hContract hm hRadius hLarge hDistinct
    hl hSide cutoff c p hCompact hPins u hu huOut hGibbs hs hsr hCell hLowerPos hUpperPos hq ha (le_max_left ..)
    hUpper hLower denom (fun two ↦ (hQ two).le) Q root (fun two ↦ (by positivity : 0 < δ / 2).trans_le (hI two))
    hAtom hSupply hOuter hInner hOne hκ
  have hMid : 0 ≤ 6 * M * (anchorCap : ℝ) * vBall := by
    have hG : 0 ≤ max G 2 := (by norm_num : (0 : ℝ) ≤ 2).trans (le_max_right G 2)
    have hR := zero_lt_one.trans_le hLarge
    dsimp only [M, vBall]
    positivity
  rw [ENNReal.ofReal_add (add_nonneg (Real.sqrt_nonneg _) hMid) (Real.sqrt_nonneg _),
    ENNReal.ofReal_add (Real.sqrt_nonneg _) hMid]
  exact h

end
end BoseEinstein
