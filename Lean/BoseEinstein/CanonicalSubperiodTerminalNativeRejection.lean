import BoseEinstein.CanonicalSubperiodTerminalNativeAcceptance

/-! # The physical count and rejection estimate at the native terminal record -/
namespace BoseEinstein

open MeasureTheory Set GoodSiteRouting OpenArmFreezeContext
open scoped Classical ENNReal

noncomputable section

variable (b : Box)

local notation "Ω[" m "]" => CanonicalSubperiodTerminalExterior b m
local notation "π[" j "]" => Sigma.snd (Sigma.snd (Sigma.snd j))

/-- The native compact-cell count agrees with the physical retained-count
test on the support of its measured marginal. -/
theorem canonicalSubperiodTerminalSiteCount_eq_retainedLabels
    {m : ℕ} (hm : 0 < m) (site : Child m) (p : Ω[m])
    (hc : canonicalSubperiodPhysicalCompactPairs b p.1.1 (torusMeshWidth b.side m) p.2.1 = p.1.2.1) :
    let pair := π[p.1.1]
    let anchor := canonicalSubperiodPhysicalPairAnchor b p.1.1 p.2.1
    let incoming := fun a ↦ anchor a 0
    let outgoing := fun a ↦ anchor (pair.symm a) 1
    canonicalSubperiodTerminalSiteCount b hm site p =
      (deletionRetainedSiteLabels b.side site Finset.univ pair incoming outgoing (torusMeshWidth b.side m)).card := by
  intro pair anchor incoming outgoing
  let R := p.1.2.1
  let emb : R ↪ CanonicalSubperiodPairAnchor b p.1.1 := ⟨Subtype.val, Subtype.val_injective⟩
  let U := (Finset.univ : Finset R).filter
    (fun a ↦ torusRouteHome b.side hm (anchor a.val 0) = site)
  have hEq : U.map emb =
      deletionRetainedSiteLabels b.side site Finset.univ pair incoming outgoing (torusMeshWidth b.side m) := by
    ext a
    rw [mem_deletionRetainedSiteLabels, Finset.mem_map]
    simp only [Finset.mem_univ, true_and]
    have hCompact : a ∈ R ↔ torusDistance b.side (incoming a) (outgoing (pair a)) ≤ torusMeshWidth b.side m := by
      rw [show R = canonicalSubperiodPhysicalCompactPairs b p.1.1 (torusMeshWidth b.side m) p.2.1 from hc.symm]
      simp [canonicalSubperiodPhysicalCompactPairs, incoming, outgoing, anchor]
    constructor
    · rintro ⟨i, hi, he⟩
      change i.val = a at he
      subst a
      exact ⟨hCompact.mp i.property, (torusRouteHome_eq_iff b.side hm _ _).mp (Finset.mem_filter.mp hi).2⟩
    · rintro ⟨hR, hHome⟩
      refine ⟨⟨a, hCompact.mpr hR⟩, ?_, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (torusRouteHome_eq_iff b.side hm _ _).mpr hHome⟩
  calc
    _ = (U.card : ℝ) := rfl
    _ = ((U.map emb).card : ℝ) := by rw [Finset.card_map]
    _ = _ := by rw [hEq]

/-- The direct physical readout performs the same good-site test as the
unrefined paired anchor record. -/
theorem canonicalSubperiodTerminalFineBad_read
    {m : ℕ} (hm : 0 < m) (a : ℝ) (w : GoodSiteWitness.Position)
    (j : CanonicalSubperiodPairStratum b) (p : CanonicalSubperiodPairFibre b j) :
    let c := canonicalSubperiodPairCellCode b j hm p
    let z : Ω[m] := ⟨⟨j, c⟩, canonicalSubperiodPairCellRead b j c p⟩
    let pair := π[j]
    let anchor := canonicalSubperiodPhysicalPairAnchor b j p.1
    canonicalSubperiodTerminalFineBad b hm a (torusMeshWidth b.side m) z w ↔
      deletionRetainedFineBad b.side m Finset.univ pair (fun k ↦ anchor k 0) (fun k ↦ anchor (pair.symm k) 1)
        (torusMeshWidth b.side m) a 1 w := by
  intro c z pair anchor
  have hCount (hw : ∀ k, w k < m) :
      canonicalSubperiodTerminalSiteCount b hm (fun k ↦ ⟨w k, hw k⟩) z =
        (deletionRetainedSiteLabels b.side (fun k ↦ ⟨w k, hw k⟩) Finset.univ pair
          (fun k ↦ anchor k 0) (fun k ↦ anchor (pair.symm k) 1) (torusMeshWidth b.side m)).card :=
    canonicalSubperiodTerminalSiteCount_eq_retainedLabels b hm (fun k ↦ ⟨w k, hw k⟩) z rfl
  unfold canonicalSubperiodTerminalFineBad deletionRetainedFineBad
  constructor
  · rintro ⟨hw, h⟩
    exact ⟨hw, by simpa only [mul_one, hCount hw] using h⟩
  · rintro ⟨hw, h⟩
    exact ⟨hw, by simpa only [mul_one, hCount hw] using h⟩

/-- A balanced witness bound for the measured native bad sites bounds the
rejection charge in the actual canonical terminal rectangle. -/
theorem canonicalSubperiodTerminalRouteRejection_le
    {base : ℕ} (hb : 4 ≤ base) (H J : ℕ) (hm : 0 < base ^ (H + J))
    (a radius : ℝ) (x y : ℕ → Child base) (ν : Measure Ω[base ^ (H + J)]) [IsProbabilityMeasure ν]
    (p : ℝ≥0∞) {R ζ : ℝ} (hR : R ≤ (base : ℝ) ^ J) (hζ : 0 ≤ ζ) (hζb : (base : ℝ) ^ ζ = 2)
    (hBad : ∀ S : Finset GoodSiteWitness.Position, GoodSiteWitness.BalancedPeriodicSites (base ^ H) (base ^ J) R ζ S →
      ν {p | ∀ v ∈ S, canonicalSubperiodTerminalFineBad b hm a radius p v} ≤ p ^ S.card) :
    let p' := (base : ℝ≥0∞) ^ 6 * p
    p' < 1 → (base : ℝ≥0∞) ^ 6 * p' ^ (1 / (61 ^ 3 : ℝ)) < 1 →
    (∫ p, 1 - canonicalSubperiodTerminalRouteAcceptance b hm a radius x y p ∂ν) ≤ rejectionBound base p'.toReal := by
  intro p' hp hq
  let A := {p | canonicalSubperiodTerminalRouteAccepted b hm a radius x y p}
  have hA : MeasurableSet A := measurableSet_canonicalSubperiodTerminalRouteAccepted b hm a radius x y
  have hAcc : 1 - rejectionBound base p'.toReal ≤ ν.real A :=
    routeEnvironmentAcceptance_mass_ge_of_balanced hb ν H J
      (canonicalSubperiodTerminalFineBad b hm a radius)
      (measurableSet_canonicalSubperiodTerminalFineBad b hm a radius) x y p hR hζ hζb hBad hp hq
  have hMass := measureReal_inter_add_sdiff (μ := ν) (s := Set.univ) hA
  rw [Set.univ_inter, ← Set.compl_eq_univ_sdiff, show ν.real univ = 1 by simp [measureReal_def]] at hMass
  rw [integral_one_sub_canonicalSubperiodTerminalRouteAcceptance]
  change ν.real Aᶜ ≤ _
  linarith only [hMass, hAcc]

end
end BoseEinstein


