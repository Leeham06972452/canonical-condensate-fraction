import BoseEinstein.ColdNativeBoundedTerminalDiameter
import BoseEinstein.ColdNativePathAssembly
import BoseEinstein.DeletionTransportSubperiodBathClocks
import BoseEinstein.CanonicalSubperiodPathSelectionLaw

/-! # Physical clocks and terminal subdivision in the ordered cold limit -/

namespace BoseEinstein

open Filter MeasureTheory Set GoodSiteRouting OpenArmFreezeContext
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped Topology

open private integral_bounded_on_liftedBranch from BoseEinstein.OpenArmCanonicalSurvivingDiagonalLower

noncomputable section

/-- One subdivision chosen using only the dimensionless time and trim
works at the physical terminal scale for every positive mesh width. -/
theorem exists_torusTerminalCube_subdivision_uniform
    {t₀ w : ℝ} (ht₀ : 0 < t₀) (htOne : t₀ ≤ 1) (hw : w ≤ 1 / 8) :
    ∃ n : ℕ, 0 < n ∧ ∀ (side : SideLength) {m : ℕ}, 0 < m →
      let R := torusMeshWidth side m
      let width := torusTerminalCubeWidth side m n w
      t₀ ^ 2 * R / 4 ≤ width ∧ 2 * width ≤ t₀ ^ 2 * R := by
  let unitSide : SideLength := ⟨1, zero_lt_one⟩
  have hSquare : t₀ ^ 2 ≤ 1 := by
    simpa using pow_le_pow_left₀ ht₀.le htOne 2
  have hFits : t₀ ^ 2 / 2 ≤ torusMeshWidth unitSide 1 * (1 - 2 * w) := by
    simp only [unitSide, torusMeshWidth, Nat.cast_one, div_one, one_mul]
    linarith
  obtain ⟨n, hn, hLower, hUpper⟩ :=
    exists_torusTerminalCubeWidth_between unitSide 1 (show 0 < t₀ ^ 2 / 2 by positivity) hFits
  have hLo : t₀ ^ 2 / 4 ≤ (1 - 2 * w) / (n : ℝ) := by
    simp only [torusTerminalCubeWidth, torusMeshWidth, unitSide, Nat.cast_one, div_one, one_mul] at hLower
    linarith
  have hHi : (1 - 2 * w) / (n : ℝ) ≤ t₀ ^ 2 / 2 := by
    simpa only [torusTerminalCubeWidth, torusMeshWidth, unitSide, Nat.cast_one, div_one, one_mul]
      using hUpper
  refine ⟨n, hn, ?_⟩
  intro side m hm R width
  have hR : 0 < R := div_pos side.property (Nat.cast_pos.mpr hm)
  have hWidth : width = R * ((1 - 2 * w) / (n : ℝ)) := mul_div_assoc _ _ _
  rw [hWidth]
  constructor
  · calc
      _ = R * (t₀ ^ 2 / 4) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hLo hR.le
  · calc
      _ ≤ 2 * (R * (t₀ ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hHi hR.le) (by norm_num)
      _ = _ := by ring

/-- In each selected stratum the comparison clock with a same-half
frozen partner is the corresponding chronological fragment in the
original permutation labels. -/
theorem canonicalSubperiodSelectedBathTimes_eq_physicalFragment
    {b : Box} (j : CanonicalSubperiodSelectedStratum b) (p : CanonicalSubperiodSelectedFibre b j)
    {β r : ℝ} (hr : 0 < r) (hShort : 2 * r < β)
    (a : RemainingArm j.2.1.val) (f : FrozenArm j.2.1.val) (hHalf : a.val.2 = f.val.2) :
    let frozen := j.2.1.val
    let τ := j.1.1
    let σ := j.1.2
    let assign := subperiodCanonicalAssignment τ σ a.val.2
    let fragment := MarkedSegment.SubperiodFragment.arm (decide (a.val.2 = 1))
    let record := (canonicalSubperiodArmRecord b frozen (p.1, 0)).2
    let C := fragment.comparisonTimes fragment σ hr hShort (assign.symm a.val.1) (assign.symm f.val.1)
    let times := canonicalSubperiodBathTimes τ σ frozen r record a f
    times.phase = C.phase ∧ ∀ n, times.overlap n = C.overlap n := by
  intro frozen τ σ assign fragment record C times
  have hFragment : fragment ≠ .exterior := by
    unfold fragment MarkedSegment.SubperiodFragment.arm
    split <;> decide
  have hLabels : assign.symm a.val.1 ≠ assign.symm f.val.1 := by
    intro hEq
    have hNames := assign.symm.injective hEq
    exact a.property (hNames.symm ▸ f.property)
  have hβ : 0 < β := by linarith
  refine ⟨(canonicalSubperiodBathTimes_eq_physicalFragment τ σ frozen r record a f
    fragment hFragment hr hShort hHalf).1, fun n ↦ ?_⟩
  ext x
  rcases x with ⟨s, q⟩
  change (s, q) ∈ (canonicalSubperiodBathTimes τ σ frozen r record a f).overlap n ↔
    fragment.overlap fragment σ β r (assign.symm a.val.1) (assign.symm f.val.1) s q ∧
      fragment.phase β r s - fragment.phase β r q = (n : ℝ) * β
  rw [canonicalSubperiodBathTimes_overlap_iff,
    MarkedSegment.SubperiodFragment.overlap_same_iff fragment σ hr hShort]
  simp only [hHalf, true_and]
  constructor
  · rintro ⟨rfl, rfl⟩
    exact ⟨⟨rfl, hLabels⟩, by simp⟩
  · rintro ⟨⟨rfl, _⟩, hShift⟩
    rw [sub_self] at hShift
    have hn := (mul_eq_zero.mp hShift.symm).resolve_right hβ.ne'
    exact ⟨by exact_mod_cast hn, rfl⟩

/-- The normalized lifted diameter cost is exactly its expectation on any
full-path coupling of the selected law with the original paths. -/
theorem canonicalSubperiodTerminalTrimmedDiameterCost_eq_selectionPathIntegral
    (b : Box) (v : Interaction) (T : Temperature) {l r : ℝ} (hl : 0 < l) (hr : 0 < r)
    (R w : ℝ) {Q : Set (Torus b.side)} (hQ : MeasurableSet Q)
    (hVol : 0 < (volume : Measure (Torus b.side)).real Q)
    {P : Measure (CanonicalSubperiodPathSelectionSample b)}
    (hPath : MeasurePreserving (canonicalSubperiodPathSelectionPath b) P
      (canonicalSubperiodLiftedMeasure b v T l hr)) :
    canonicalSubperiodTerminalTrimmedDiameterCost b v T l hr R w Q =
      ∫ p, (canonicalSubperiodTerminalDiameterLossAt b r (subperiodTerminalTrimDiameter R w) Q
          (canonicalSubperiodPathSelectionPath b p) : ℝ) /
        (volume : Measure (Torus b.side)).real Q ∂P := by
  let V := (volume : Measure (Torus b.side)).real Q
  let count := canonicalSubperiodTerminalDiameterLossAt b r (subperiodTerminalTrimDiameter R w) Q
  let read (p : CanonicalSubperiodArmArray b) := (count p : ℝ) / V
  have hRead : Measurable read := ((measurable_of_countable (fun n : ℕ ↦ (n : ℝ))).comp
    (measurable_canonicalSubperiodTerminalDiameterLossAt b r _ hQ)).div_const V
  have hIntegrable (τ σ : Equiv.Perm (Fin b.particles)) :
      Integrable read (canonicalSubperiodLiftedBranchMeasure b v l hr τ σ) := by
    refine integral_bounded_on_liftedBranch b v hl hr τ σ hRead (M := (b.particles : ℝ) / V) ?_
    intro p
    have hBound : count p ≤ b.particles := (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
    change ‖(count p : ℝ) / V‖ ≤ _
    rw [Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg _) hVol.le)]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hBound) hVol.le
  change canonicalSubperiodBranchAverage b v T l hr (fun _ _ ↦ read) =
    ∫ p, read (canonicalSubperiodPathSelectionPath b p) ∂P
  rw [canonicalSubperiodBranchAverage_eq_integral b v T hr read hIntegrable,
    ← hPath.map_eq, integral_map hPath.measurable.aemeasurable hRead.aestronglyMeasurable]

set_option maxHeartbeats 1700000 in
/-- For bounded repulsion, the small diameter cost holds in the ordered
cold limit on a subdivision chosen before the nominal width, density and box.
The same short arm fits inside its physical half-period and has the exact
outward clock. -/
theorem eventually_canonicalBoundedSubperiod_selectedClocks_and_terminalDiameter
    (v : BoundedRepulsion) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0))
    (hCold : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 0))
    {base : ℕ} (hBase : 0 < base) {ε : ℝ} (hε : 0 < ε) :
    ∃ threshold > (0 : ℝ), ∀ t₀ ∈ Ioo (0 : ℝ) threshold,
      ∃ n : ℕ, 0 < n ∧
      ∀ᶠ nominal : ℝ in atTop, ∀ᶠ i in atTop, ∀ᶠ box in thermodynamic (ρ i),
        let b := scaledBox (hρ i) box
        let f := (Interaction.bounded v).densityDilation (hρ i)
        let τ := densityDilationTemperature (hρ i) (T i)
        let K := densityDilationHealingLength (.bounded v) (hρ i)
        ∀ mesh : RoundedCondensateMesh (base : ℝ) (4 * K) nominal b.side.val,
          let m := mesh.siteCount
          let R := torusMeshWidth b.side m
          let r := t₀ * R ^ 2
          let l := τ.val⁻¹ / 2 - r
          let w := t₀ ^ (1 / 4 : ℝ)
          let width := torusTerminalCubeWidth b.side m n w
          t₀ ^ 2 * R / 4 ≤ width ∧ 2 * width ≤ t₀ ^ 2 * R ∧
          r ∈ Icc (t₀ * nominal ^ 2) (t₀ * ((base : ℝ) * nominal) ^ 2) ∧
          r ≤ b.side.val ^ 2 ∧
          ∃ (hr : 0 < r) (hl : 0 < l) (hShort : r < τ.val⁻¹ / 2),
            l + r = τ.val⁻¹ / 2 ∧
            (∀ s : Time, suffixTime (subperiodCutTime l r hl hr) (reverseTime s) =
              reverseTime (prefixTime (canonicalColdArmClock τ r hr hShort) s)) ∧
            ∀ (site : Child m) (cell : Child n),
              canonicalSubperiodTerminalTrimmedDiameterCost b f τ l hr R w
                (torusTerminalCube b.side site w cell) ≤ ε := by
  obtain ⟨a, ha, hDiameter⟩ :=
    eventually_canonicalBoundedSubperiodTerminalTrimmedDiameterCost_cold_on_roundedMeshes
      v ρ T hρ hρ₀ hCold hBase hε
  refine ⟨min a ((1 / 8 : ℝ) ^ 4), lt_min ha (by norm_num), fun t₀ ht ↦ ?_⟩
  have htSmall := ht.2.le.trans (min_le_right a ((1 / 8 : ℝ) ^ 4))
  have htOne := htSmall.trans (by norm_num : ((1 / 8 : ℝ) ^ 4) ≤ 1)
  let w := t₀ ^ (1 / 4 : ℝ)
  have hw : w ≤ 1 / 8 := by
    have h := Real.rpow_le_rpow ht.1.le htSmall (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 8)] at h
    norm_num at h
    exact h
  obtain ⟨n, hn, hWidth⟩ := exists_torusTerminalCube_subdivision_uniform ht.1 htOne hw
  refine ⟨n, hn, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    hDiameter t₀ ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩] with nominal hNom hDiameterNom
  filter_upwards [hDiameterNom, eventually_roundedColdSubperiod_clocks (.bounded v) ρ T hρ hCold
    hBase hNom ht.1] with i hDiameterI hClocks
  filter_upwards [hDiameterI] with box hDiameterBox
  intro b f τ K mesh m R r l w width
  have hm : 0 < m := mesh.siteCount_pos hBase
  obtain ⟨hWidthLo, hWidthHi⟩ := hWidth b.side hm
  have hRound : R ∈ Ico nominal ((base : ℝ) * nominal) := by
    change torusMeshWidth b.side mesh.siteCount ∈ _
    rw [mesh.torusMeshWidth_siteCount hBase]
    exact mesh.fineSide_mem
  have hR : 0 < R := hNom.trans_le hRound.1
  have hRSide : R ≤ b.side.val :=
    div_le_self b.side.property.le (Nat.one_le_cast.2 hm)
  obtain ⟨hr, hl⟩ := hClocks b.side mesh
  have hClock : l + r = τ.val⁻¹ / 2 := sub_add_cancel _ _
  have hShort : r < τ.val⁻¹ / 2 := sub_pos.mp hl
  have hTimeSide : r ≤ b.side.val ^ 2 :=
    (mul_le_of_le_one_left (sq_nonneg R) htOne).trans (pow_le_pow_left₀ hR.le hRSide 2)
  refine ⟨hWidthLo, hWidthHi,
    ⟨mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hNom.le hRound.1 _) ht.1.le,
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR.le hRound.2.le _) ht.1.le⟩,
    hTimeSide, hr, hl, hShort, hClock, canonicalSubperiod_outwardClock τ hl hr hClock hShort, ?_⟩
  exact hDiameterBox mesh hr hn (pow_le_pow_left₀ (by positivity) hWidthLo 3) hWidthHi

end
end BoseEinstein
