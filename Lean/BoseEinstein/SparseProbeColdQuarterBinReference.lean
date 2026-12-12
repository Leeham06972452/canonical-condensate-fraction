import BoseEinstein.SparseProbeColdQuarterBathSplit
import BoseEinstein.SparseProbeWarmCanonicalReference

/-! A common Gaussian reference for the actual cold centered microscopic bin. -/

namespace BoseEinstein

open MeasureTheory MarkedSegment OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.GaussianPacking
open OpenArmFreezeContext
open scoped ENNReal NNReal Classical

open private sparseProbe_map_oriented_le from BoseEinstein.SparseProbeWarmActualBinMajorant

noncomputable section

local notation "Frozen" root => (Finset.univ.erase root)

/-- Both time directions use the same two deterministic pins, one from
the anchor cell and one from the proposed new quarter position. -/
def sparseProbeColdQuarterBinReference (L : SideLength) (t : ℝ) (s₀ s₁ : Time)
    {H : ℝ} (origin : Point) (cell : SparseProbeAnchorOffset H) (x : Torus L) : SparseProbeWarmBinReference :=
  let readAnchor := decide ((s₁ : ℝ) ≤ 1 / 2)
  let t₀ := if readAnchor then s₀ else reverseTime s₁
  let t₁ := if readAnchor then s₁ else reverseTime s₀
  let σ := Real.sqrt (2 * t)
  let δ := (t₁ : ℝ) - (t₀ : ℝ)
  let c := sparseProbeAnchorOffsetCenter H origin cell
  let v := sparseProbeCoarseLift L origin x
  ⟨if readAnchor then Bridge.mean c v t₀ else Bridge.mean v c t₀,
    (NNReal.mk (σ ^ 2) (sq_nonneg _)) * Real.toNNReal ((t₀ : ℝ) * (1 - (t₁ : ℝ)) / (1 - δ)),
    (NNReal.mk (σ ^ 2) (sq_nonneg _)) * Real.toNNReal (δ * (1 - δ)), σ * Real.sqrt δ, !readAnchor⟩

theorem sparseProbeColdQuarterBinReference_near (L : SideLength) (t : ℝ) (s₀ s₁ : Time)
    {H : ℝ} (hH : 1 ≤ H) (origin : Point) (cell : SparseProbeAnchorOffset H) (x : Torus L)
    (hx : ∀ l, dist (localTorusPositionProject L origin l) (x l) ≤ 3 * H / 2) :
    torusDistance L (localTorusPositionProject L origin)
      (localTorusPositionProject L (sparseProbeColdQuarterBinReference L t s₀ s₁ origin cell x).center) ≤ 6 * H :=
  sparseProbeAnchorOffset_referenceMean_near L hH origin cell x hx _ _

theorem sparseProbeColdQuarterBinReference_microscopic (L : SideLength) {t u H : ℝ}
    (ht : 0 ≤ t) (hu : 0 ≤ u) (s₀ s₁ : Time) (hs : s₀ ≤ s₁)
    (hShort : t * ((s₁ : ℝ) - (s₀ : ℝ)) ≤ u ^ 2) (origin : Point) (cell : SparseProbeAnchorOffset H) (x : Torus L) :
    let ref := sparseProbeColdQuarterBinReference L t s₀ s₁ origin cell x
    Real.sqrt (4 * (ref.incrementVariance : ℝ)) ≤ 3 * u ∧ |ref.bridgeScale| ≤ 3 * u := by
  intro ref
  let readAnchor := decide ((s₁ : ℝ) ≤ 1 / 2)
  let t₀ := if readAnchor then s₀ else reverseTime s₁
  let t₁ := if readAnchor then s₁ else reverseTime s₀
  let δ := (t₁ : ℝ) - (t₀ : ℝ)
  have hδ : δ = (s₁ : ℝ) - (s₀ : ℝ) := by
    by_cases h : (s₁ : ℝ) ≤ 1 / 2
    · simp only [δ, t₀, t₁, readAnchor, decide_eq_true_eq, h, ite_true]
    · simp only [δ, t₀, t₁, readAnchor, decide_eq_true_eq, h, ite_false]
      change (1 - (s₀ : ℝ)) - (1 - (s₁ : ℝ)) = _
      ring
  have hδ₀ : 0 ≤ δ := hδ.symm ▸ sub_nonneg.mpr (show (s₀ : ℝ) ≤ (s₁ : ℝ) from hs)
  have hδ₁ : δ ≤ 1 := by rw [hδ]; linarith only [s₀.property.1, s₁.property.2]
  have hδTime : t * δ ≤ u ^ 2 := hδ.symm ▸ hShort
  have hVar : (ref.incrementVariance : ℝ) = (2 * t) * (δ * (1 - δ)) := by
    change (((NNReal.mk (Real.sqrt (2 * t) ^ 2) (sq_nonneg _)) * Real.toNNReal (δ * (1 - δ)) : ℝ≥0) : ℝ) = _
    rw [NNReal.coe_mul, Real.coe_toNNReal _ (mul_nonneg hδ₀ (sub_nonneg.mpr hδ₁))]
    change Real.sqrt (2 * t) ^ 2 * (δ * (1 - δ)) = _
    rw [Real.sq_sqrt (by positivity)]
  have hVar' : (ref.incrementVariance : ℝ) ≤ 2 * u ^ 2 := by
    rw [hVar]
    have h := mul_le_mul_of_nonneg_left (show 1 - δ ≤ 1 by linarith only [hδ₀])
      (show 0 ≤ 2 * t * δ by positivity)
    nlinarith only [h, hδTime]
  constructor
  · rw [← Real.sqrt_sq (show 0 ≤ 3 * u by positivity)]
    exact Real.sqrt_le_sqrt (by nlinarith only [hVar', sq_nonneg u])
  · change |Real.sqrt (2 * t) * Real.sqrt δ| ≤ _
    rw [abs_of_nonneg (by positivity), ← Real.sqrt_mul (by positivity : 0 ≤ 2 * t),
      ← Real.sqrt_sq (show 0 ≤ 3 * u by positivity)]
    exact Real.sqrt_le_sqrt (by nlinarith only [hδTime, sq_nonneg u])

set_option maxHeartbeats 2200000 in
/-- In either reading direction one common centered Gaussian measure
dominates the exact cold replant noise on a buffered bin. -/
theorem exists_sparseProbeColdQuarterBin_le_reference {buffer : ℝ} (hBuffer : 0 < buffer) :
    ∃ P : ℝ≥0∞, P ≠ ∞ ∧ ∀ (b : Box) {t H : ℝ}, 1 / 2 ≤ t → 3 * H ≤ t → 6 * H < b.side.val →
      ∀ (τ σ : Equiv.Perm (Fin b.particles)) (root : Fin b.particles)
        (e : SubperiodFrozenMarkExterior b (Frozen root)) (d : Fin 2) (x : Torus b.side)
        (origin : Point) (cell : SparseProbeAnchorOffset H) (s₀ s₁ : Time) (hs : s₀ ≤ s₁),
      ((s₁ : ℝ) ≤ 1 / 2 ∨ 1 / 2 ≤ (s₀ : ℝ)) →
      0 < (s₁ : ℝ) - (s₀ : ℝ) → (s₁ : ℝ) - (s₀ : ℝ) ≤ 1 / 8 → t * ((s₁ : ℝ) - (s₀ : ℝ)) ≤ 1 →
      buffer ≤ t * (s₀ : ℝ) →
      (∀ j, dist (localTorusPositionProject b.side origin j) (x j) ≤ 3 * H / 2) →
      let anchor := staticProbeRootAnchor b τ σ root e.1.1 d
      (∀ j, dist (localTorusPositionProject b.side origin j) (anchor j) ≤ 3 * H / 2) →
      anchor ∈ sparseProbeRelativeAnchorCell b.side H origin cell →
      Bridge.law.map (fun β ↦ (sparseProbeColdQuarterCenteredPath b t τ σ root e d x β).comp
        (sparseProbeBridgeBinTime s₀ s₁ hs)) ≤
      P • (sparseProbeColdQuarterBinReference b.side t s₀ s₁ origin cell x).law b.side := by
  obtain ⟨P, hP, hMajor⟩ := exists_sparseProbePinnedBin_le_uniformReference_of_binDrift
    (W := 1) (M := 1 / 2) (by norm_num) (by norm_num) hBuffer
  refine ⟨P, hP, ?_⟩
  intro b t H ht hSpeed hBox τ σ root e side x origin cell s₀ s₁ hs hHalf hWidth hWidth₈ hTime hDelay hx anchor hAnchor hCell
  let y := sparseProbeCoarseLift b.side origin anchor
  let v := sparseProbeCoarseLift b.side origin x
  let c := sparseProbeAnchorOffsetCenter H origin cell
  let F := sparseProbePinnedBin b.side t y v s₀ s₁ hs
  have hChart : (fun β ↦ (sparseProbeColdQuarterCenteredPath b t τ σ root e side x β).comp
      (sparseProbeBridgeBinTime s₀ s₁ hs)) = F := by
    funext β
    rw [sparseProbeColdQuarterCenteredPath_chart b t τ σ root e side x β origin hBox hAnchor hx]
    rfl
  have hNear : ∀ j, |y j - c j| ≤ 1 / 2 := sparseProbeCoarseLift_dist_anchorOffsetCenter_le b.side H origin cell hCell
  have hDrift (j : Fin 3) : ((s₁ : ℝ) - (s₀ : ℝ)) * (v j - y j) ^ 2 ≤ (2 * t) * 1 := by
    have hy : |y j - origin j| ≤ 3 * H / 2 :=
      (sparseProbeCoarseLift_sub_abs_eq_coordinateDist b.side origin anchor j).trans_le (hAnchor j)
    have hv : |v j - origin j| ≤ 3 * H / 2 :=
      (sparseProbeCoarseLift_sub_abs_eq_coordinateDist b.side origin x j).trans_le (hx j)
    have hPin : |v j - y j| ≤ t := by
      refine (abs_sub_le (v j) (origin j) (y j)).trans ?_
      rw [abs_sub_comm (origin j) (y j)]
      linarith only [hy, hv, hSpeed]
    have hSq := pow_le_pow_left₀ (abs_nonneg _) hPin 2
    rw [sq_abs] at hSq
    calc
      _ ≤ ((s₁ : ℝ) - (s₀ : ℝ)) * t ^ 2 := mul_le_mul_of_nonneg_left hSq hWidth.le
      _ ≤ (2 * t) * 1 := by
        have h := mul_le_mul_of_nonneg_right hTime (show 0 ≤ t by linarith only [ht])
        nlinarith only [h, ht]
  rw [hChart]
  by_cases h₁ : (s₁ : ℝ) ≤ 1 / 2
  · have h := hMajor b.side ht y v c s₀ s₁ hs true h₁ hWidth hWidth₈ (fun _ ↦ hDelay) hDrift hNear
    simpa only [F, sparseProbeColdQuarterBinReference, SparseProbeWarmBinReference.law, decide_eq_true_eq,
      h₁, ite_true, decide_true, Bool.not_true, sparseProbeOrientBin, Bool.false_eq_true, ite_false] using h
  · have h₂ := hHalf.resolve_left h₁
    have hRev : reverseTime s₁ ≤ reverseTime s₀ := by
      change 1 - (s₁ : ℝ) ≤ 1 - (s₀ : ℝ)
      exact sub_le_sub_left (show (s₀ : ℝ) ≤ (s₁ : ℝ) from hs) 1
    have h₂' : (reverseTime s₀ : ℝ) ≤ 1 / 2 := by
      change 1 - (s₀ : ℝ) ≤ 1 / 2
      linarith only [h₂]
    have hWidth' : (reverseTime s₀ : ℝ) - (reverseTime s₁ : ℝ) = (s₁ : ℝ) - (s₀ : ℝ) := by
      change (1 - (s₀ : ℝ)) - (1 - (s₁ : ℝ)) = _
      ring
    let G := sparseProbePinnedBin b.side t v y (reverseTime s₁) (reverseTime s₀) hRev
    let rev := sparseProbeOrientBin b.side true
    have hFlip : F = (rev ∘ G) ∘ sparseProbeReverseBridge := by
      funext β
      have h := sparseProbePinnedBin_reverse b.side t y v β s₀ s₁ hs hRev
      change reverseConfigurationPath 1 b.side (F β) = G (sparseProbeReverseBridge β) at h
      simp only [Function.comp_apply, rev, sparseProbeOrientBin, ite_true, ← h, reverseConfigurationPath_reverse]
    have hD := hMajor b.side ht v y c (reverseTime s₁) (reverseTime s₀) hRev false h₂'
      (hWidth' ▸ hWidth) (hWidth' ▸ hWidth₈) (fun h ↦ Bool.noConfusion h)
      (fun j ↦ by rw [hWidth', show (y j - v j) ^ 2 = (v j - y j) ^ 2 by ring]; exact hDrift j) hNear
    have hG : Measurable G := measurable_sparseProbePinnedBin _ _ _ _ _ _ _
    have hRevMeas : Measurable rev := measurable_sparseProbeOrientBin _ _
    rw [hFlip, ← Measure.map_map (hRevMeas.comp hG) sparseProbeReverseBridge_preserving.measurable,
      sparseProbeReverseBridge_preserving.map_eq, ← Measure.map_map hRevMeas hG]
    have h := sparseProbe_map_oriented_le b.side true P hD
    rw [Measure.map_map hRevMeas (measurable_sparseProbeReadBinRecord _)] at h
    simpa only [G, rev, sparseProbeColdQuarterBinReference, SparseProbeWarmBinReference.law,
      decide_eq_true_eq, h₁, ite_false, decide_false, Bool.false_eq_true, Bool.not_false, Function.comp_def] using h

end
end BoseEinstein
