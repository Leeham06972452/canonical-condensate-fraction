import BoseEinstein.SparseProbeWarmBoundedQuarterContactCharge
import BoseEinstein.SparseProbeWarmBoundedBalancedBathError

/-! The balanced target assignment uses the same physical roots in the gain and bath averages. -/

namespace BoseEinstein

open MeasureTheory Set GoodSiteRouting MarkedSegment OpenArmWholePeriodStitch OAI.HardSphere OAI.HardSphere.Wiener
open scoped Classical ENNReal

open private measurePreserving_torus_add_right from BoseEinstein.UniformRootContact

noncomputable section

/-- Attach a quarter target to its unique coarse source and keep that
source's selected roots. The selection reads only the permutation and endpoints. -/
def warmBalancedQuarterRootTest (b : Box) {m : ℕ} {I Q : Type*} [Fintype I] [Fintype Q]
    (sites : I × Q ↪ Child m) (roots : I → Equiv.Perm (Fin b.particles) → LabelledEndpoints b → Finset (Fin b.particles)) :
    WarmQuarterRootTest b m := fun q i σ p ↦
  ∑ h : I × Q, if sites h = q ∧ i ∈ roots h.1 σ p.1 then 1 else 0

/-- At a given target the marked test is exactly membership in its coarse
source's retained-root set. -/
theorem warmBalancedQuarterRootTest_at (b : Box) {m : ℕ} {I Q : Type*} [Fintype I] [Fintype Q]
    (sites : I × Q ↪ Child m) (roots : I → Equiv.Perm (Fin b.particles) → LabelledEndpoints b → Finset (Fin b.particles))
    (h : I × Q) (i : Fin b.particles) (σ : Equiv.Perm (Fin b.particles))
    (p : LabelledEndpoints b × WholePeriodPathArray b) :
    warmBalancedQuarterRootTest b sites roots (sites h) i σ p = if i ∈ roots h.1 σ p.1 then 1 else 0 := by
  unfold warmBalancedQuarterRootTest
  rw [Finset.sum_eq_single_of_mem h (Finset.mem_univ h)]
  · simp only [true_and, eq_self]
  · intro h' _ hne
    exact ite_eq_right (fun hEq ↦ hne (sites.injective hEq.1))

/-- The balanced old-root test is measurable whenever the selected root
membership is measurable in the original endpoint positions. -/
theorem measurable_warmBalancedQuarterRootTest (b : Box) {m : ℕ} {I Q : Type*} [Fintype I] [Fintype Q]
    (sites : I × Q ↪ Child m) (roots : I → Equiv.Perm (Fin b.particles) → LabelledEndpoints b → Finset (Fin b.particles))
    (hRoots : ∀ h σ i, MeasurableSet {p | i ∈ roots h σ p})
    (q : Child m) (i : Fin b.particles) (σ : Equiv.Perm (Fin b.particles)) :
    Measurable (warmBalancedQuarterRootTest b sites roots q i σ) := by
  apply Finset.measurable_fun_sum
  intro h _
  exact measurable_const.ite ((MeasurableSet.const _).inter ((hRoots h.1 σ i).preimage measurable_fst)) measurable_const

set_option maxHeartbeats 1700000 in
/-- The normalized balanced contact mean is the sum of the old-root costs
on each source over all its physical target copies. -/
theorem warmQuarterRootMean_balanced_eq (b : Box) (v : Interaction) (T : Temperature) (k : ℕ)
    (w : Torus b.side → ℝ) {m : ℕ} {I Q : Type*} [Fintype I] [Fintype Q]
    (sites : I × Q ↪ Child m) (roots : I → Equiv.Perm (Fin b.particles) → LabelledEndpoints b → Finset (Fin b.particles))
    (hRoots : ∀ h σ i, MeasurableSet {p | i ∈ roots h σ p})
    (loss : WarmQuarterRootTest b m) (hLoss : ∀ q i σ, Measurable (loss q i σ)) :
    let S := Finset.univ.map sites
    let old := warmBalancedQuarterRootTest b sites roots
    let η := canonicalStaticFieldTiltedLaw b v T w (-1)
    let chrono (p : CanonicalLoopSample b) := fixedTwoCutChronologicalPaths b (sparseWholePeriodHalfTime T) (Equiv.refl _) p.1 p.2
    warmQuarterRootMean b v T k S w (fun q i σ p ↦ loss q i σ p * old q i σ p) =
      ∑ h : I × Q, ∫⁻ p, ∑ i ∈ roots h.1 p.1 p.2.1, loss (sites h) i p.1 (chrono p) ∂η := by
  intro S old η chrono
  unfold warmQuarterRootMean
  rw [Finset.sum_map]
  apply Finset.sum_congr rfl
  intro h _
  have hTag (i : Fin b.particles) : Measurable (fun p : CanonicalLoopSample b ↦
      loss (sites h) i p.1 (chrono p) * old (sites h) i p.1 (chrono p)) := by
    apply measurable_from_prod_countable_right
    intro σ
    exact ((hLoss (sites h) i σ).mul (measurable_warmBalancedQuarterRootTest b sites roots hRoots (sites h) i σ)).comp
      (measurable_fixedTwoCutChronologicalPaths b _ _ σ)
  change (∑ i, ∫⁻ p, loss (sites h) i p.1 (chrono p) * old (sites h) i p.1 (chrono p) ∂η) = _
  rw [← lintegral_finsetSum _ (fun i _ ↦ hTag i)]
  apply lintegral_congr
  intro p
  simp_rw [old, warmBalancedQuarterRootTest_at, show (chrono p).1 = p.2.1 from rfl, mul_ite, mul_one, mul_zero,
    ← Finset.sum_filter]
  rw [Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- Every coarse retained root appears once for each assigned quarter cell. -/
theorem warmQuarterRootMean_balanced_supply_eq (b : Box) (v : Interaction) (T : Temperature) (k : ℕ)
    (w : Torus b.side → ℝ) {m : ℕ} {I Q : Type*} [Fintype I] [Fintype Q]
    (sites : I × Q ↪ Child m) (roots : I → Equiv.Perm (Fin b.particles) → LabelledEndpoints b → Finset (Fin b.particles))
    (hRoots : ∀ h σ i, MeasurableSet {p | i ∈ roots h σ p}) :
    warmQuarterRootMean b v T k (Finset.univ.map sites) w (warmBalancedQuarterRootTest b sites roots) =
      (Fintype.card Q : ℝ≥0∞) * ∑ h : I, ∫⁻ p, ((roots h p.1 p.2.1).card : ℝ≥0∞)
        ∂canonicalStaticFieldTiltedLaw b v T w (-1) := by
  have h := warmQuarterRootMean_balanced_eq b v T k w sites roots hRoots (fun _ _ _ _ ↦ 1) (fun _ _ _ ↦ measurable_const)
  simp only [one_mul, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    ← Finset.mul_sum] at h
  exact h

set_option maxHeartbeats 2200000 in
/-- Sum the canonical bath charges over all balanced quarter copies at the
physical common offsets. This also applies to the actual bounded-repulsion
charge bound in a maximizing sector, where the sector weight is one. -/
theorem warmQuarterBalancedChargeMean_le_of_fixedOffset {I Q : Type*} [Fintype I] [Fintype Q]
    (b : Box) (T : Temperature) (k : ℕ) (η : Measure (CanonicalLoopSample b)) [SFinite η]
    {m : ℕ} (hm : 0 < m) (sites : I × Q ↪ Child m)
    (roots : I → CanonicalLoopSample b → Finset (Fin b.particles))
    (hRoots : ∀ i r, MeasurableSet {p | r ∈ roots i p})
    (u buffer : ℝ) (cutoff : Time) (R : ℝ) (E : ℝ≥0∞) :
    let D₀ := torusTrimmedMeshCell b.side (fun _ ↦ ⟨0, hm⟩) (3 / 8)
    let charge (i : Fin b.particles) := sparseProbeWarmCanonicalBathCharge b T k i u buffer cutoff R
    (∀ j : Q, ∀ z ∈ D₀,
      (∑ h, ∫⁻ old, ∑ i ∈ roots h old, charge i (old, z + sparseProbeMeshCoreShift b.side (sites (h, j))) ∂η) ≤ E) →
    (∑ h : I × Q, ∫⁻ old, ∑ i ∈ roots h.1 old,
      (∫⁻ x in sparseProbeCell b.side (sites h) (1 / 4), charge i (old, x)) ∂η) ≤
      E * ((Fintype.card Q : ℝ≥0∞) * ENNReal.ofReal ((torusMeshWidth b.side m / 4) ^ 3)) := by
  intro D₀ charge hOffset
  let η₀ := (volume : Measure (Torus b.side)).restrict D₀
  have hD₀ : MeasurableSet D₀ := measurableSet_torusTrimmedMeshCell b.side _ _
  have hVol : η₀ univ = ENNReal.ofReal ((torusMeshWidth b.side m / 4) ^ 3) := by
    rw [Measure.restrict_apply_univ, volume_torusTrimmedMeshCell b.side hm _ (by norm_num : (0 : ℝ) ≤ 3 / 8) (by norm_num)]
    congr 2
    ring
  let F (j : Q) (h : I) (i : Fin b.particles) (p : CanonicalLoopSample b × Torus b.side) :=
    charge i (p.1, p.2 + sparseProbeMeshCoreShift b.side (sites (h, j)))
  have hF (j : Q) (h : I) (i : Fin b.particles) : Measurable (F j h i) :=
    (measurable_sparseProbeWarmCanonicalBathCharge b T k i u buffer cutoff R).comp
      (measurable_fst.prodMk (measurable_snd.add_const _))
  have hJ (j : Q) : (∑ h, ∫⁻ old, ∑ i ∈ roots h old, ∫⁻ z, F j h i (old, z) ∂η₀ ∂η) ≤
      E * ENNReal.ofReal ((torusMeshWidth b.side m / 4) ^ 3) := by
    have h := sparseProbe_warmBathCommonRootAverage_le_ae η η₀ 1 E roots hRoots (F j) (hF j) (by
      filter_upwards [ae_restrict_mem hD₀] with z hz
      simpa only [one_mul, F] using hOffset j z hz)
    simpa only [one_mul, hVol] using h
  have hShift (h : I × Q) (old : CanonicalLoopSample b) (i : Fin b.particles) :
      (∫⁻ x in sparseProbeCell b.side (sites h) (1 / 4), charge i (old, x)) =
        ∫⁻ z, F h.2 h.1 i (old, z) ∂η₀ := by
    have hC : Measurable (fun x : Torus b.side ↦ charge i (old, x)) :=
      (measurable_sparseProbeWarmCanonicalBathCharge b T k i u buffer cutoff R).comp measurable_prodMk_left
    have hCell : sparseProbeCell b.side (sites h) (1 / 4) =
        sparseProbeShiftedCore b.side D₀ (sparseProbeMeshCoreShift b.side (sites h)) := by
      unfold sparseProbeCell
      rw [show (1 - (1 / 4 : ℝ)) / 2 = 3 / 8 by norm_num]
      exact torusTrimmedMeshCell_eq_sparseProbeShiftedCore b.side hm (sites h) (by norm_num)
    rw [hCell, ← sparseProbe_map_restrict_rootOffset b.side hD₀ (sparseProbeMeshCoreShift b.side (sites h))]
    exact lintegral_map hC (measurePreserving_torus_add_right b.side _).measurable
  simp_rw [hShift, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  exact (Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hJ j).trans_eq (by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ac_rfl)

set_option maxHeartbeats 2600000 in
/-- The exact centered contact mean of the bounded replant loses the self
fraction of the retained mean plus the integrated physical centered bath
charge. The targets use their original uniform quarter-cell volumes. -/
theorem exists_warmBoundedQuarterBalancedContactMean_le {c₀ A H : ℝ}
    (hc₀ : 0 < c₀) (hA : 0 ≤ A) (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {I Q : Type*} [Fintype I] [Fintype Q]
    (b : Box) (a : BoundedRepulsion) (T : Temperature) (k : ℕ) (w : Torus b.side → ℝ)
    [SFinite (canonicalStaticFieldTiltedLaw b (.bounded a) T w (-1))]
      {m : ℕ} (hm : 0 < m) (sites : I × Q ↪ Child m)
      (roots : I → Equiv.Perm (Fin b.particles) → LabelledEndpoints b → Finset (Fin b.particles)),
      (∀ h σ i, MeasurableSet {p | i ∈ roots h σ p}) →
      (∀ h (old : CanonicalLoopSample b) i, i ∈ roots h old.1 old.2.1 → halfPieces k < rootedCycleLength old.1 i) →
      let η := canonicalStaticFieldTiltedLaw b (.bounded a) T w (-1)
      let t := (halfPieces k : ℝ) * (T.val⁻¹ / 2)
      let chrono (p : CanonicalLoopSample b) := fixedTwoCutChronologicalPaths b (sparseWholePeriodHalfTime T) (Equiv.refl _) p.1 p.2
      let D (h : I × Q) := sparseProbeCell b.side (sites h) (1 / 4)
      (∀ h old i, i ∈ roots h.1 old.1 old.2.1 → ∀ hLong : halfPieces k < rootedCycleLength old.1 i,
        let s := sparseWholePeriodStitch b T k old.1 i hLong
        let root := sparseWholePeriodActiveRoot b T k old.1 i hLong
        let e := s.sparseRootExterior root (chrono old)
        ∀ x ∈ D h, ∀ d : Bool, torusDistance b.side (s.sparseWholePeriodAnchor root e.1 d) x ≤
          (H / 2) * Real.sqrt (2 * t)) →
      c₀ ≤ T.val⁻¹ / 2 → ∀ {u buffer : ℝ}, 0 < u → a.range ≤ A * u → 4 * u ^ 2 ≤ T.val⁻¹ / 2 →
      ∀ (cutoff : Time), 0 < (cutoff : ℝ) → buffer < T.val⁻¹ / 2 →
        buffer + u ^ 2 ≤ (T.val⁻¹ / 2) * (cutoff : ℝ) → ∀ E : ℝ≥0∞,
      let D₀ := torusTrimmedMeshCell b.side (fun _ ↦ ⟨0, hm⟩) (3 / 8)
      let charge (i : Fin b.particles) := sparseProbeWarmCanonicalBathCharge b T k i u buffer cutoff a.range
      (∀ j : Q, ∀ z ∈ D₀, (∑ h, ∫⁻ old, ∑ i ∈ roots h old.1 old.2.1,
        charge i (old, z + sparseProbeMeshCoreShift b.side (sites (h, j))) ∂η) ≤ E) →
      let S := Finset.univ.map sites
      let old := warmBalancedQuarterRootTest b sites roots
      let W := warmQuarterRootMean b (.bounded a) T k S w
      let count := sparseWarmPhysicalMeshSize u (T.val⁻¹ / 2)
      let self := ENNReal.ofReal (C * u * t) + ((count * (2 * halfPieces k) ^ 2 : ℕ) : ℝ≥0∞) *
        sparseWarmSelfWindingTail b.side.val (Real.sqrt (2 * t)) H
      let vol := ENNReal.ofReal ((torusMeshWidth b.side m / 4) ^ 3)
      W (fun q i σ p ↦ ENNReal.ofReal (warmQuarterRootCenteredContactLoss b a T k q i σ p) * old q i σ p) ≤
        vol * self * W old + E * ((Fintype.card Q : ℝ≥0∞) * vol) := by
  obtain ⟨C, hC, hContact⟩ := exists_warmQuarterRootCenteredContactLoss_le_canonicalCharge hc₀ hA hH
  refine ⟨C, hC, ?_⟩
  intro I Q _ _ b a T k w _ m hm sites roots hRoots hLong η t chrono D hPins hβ u buffer hu hRange hMesh cutoff
    hCut hBuffer hCutTime E D₀ charge hOffset S old W count self vol
  let retained (h : I) (p : CanonicalLoopSample b) := roots h p.1 p.2.1
  have hRoot (h : I) (i : Fin b.particles) : MeasurableSet {p | i ∈ retained h p} := by
    have hB : Measurable (fun p : CanonicalLoopSample b ↦ (if i ∈ retained h p then (1 : ℝ≥0∞) else 0)) := by
      apply measurable_from_prod_countable_right
      intro σ
      exact measurable_const.ite ((hRoots h σ i).preimage measurable_fst) measurable_const
    have hEq : (fun p : CanonicalLoopSample b ↦ (if i ∈ retained h p then (1 : ℝ≥0∞) else 0)) ⁻¹'
        ({1} : Set ℝ≥0∞) = {p | i ∈ retained h p} := by
      ext p
      by_cases hp : i ∈ retained h p <;> simp [hp]
    rw [← hEq]
    exact hB (measurableSet_singleton _)
  have hBath := warmQuarterBalancedChargeMean_le_of_fixedOffset b T k η hm sites retained hRoot u buffer cutoff a.range E hOffset
  have hV (h : I × Q) : (volume : Measure (Torus b.side)) (D h) = vol := by
    rw [volume_sparseProbeCell b.side hm _ (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 1)]
    congr 1
    ring
  let F (h : I × Q) (i : Fin b.particles) (p : CanonicalLoopSample b) := ∫⁻ x in D h, charge i (p, x)
  have hPoint (h : I × Q) (p : CanonicalLoopSample b) (i : Fin b.particles) (hi : i ∈ retained h.1 p) :
      ENNReal.ofReal (warmQuarterRootCenteredContactLoss b a T k (sites h) i p.1 (chrono p)) ≤ vol * self + F h i p := by
    have hi' := hLong h.1 p i hi
    have hb := hContact b a T k (sites h) p i hi' hβ (hPins h p i hi hi') hu hRange hMesh cutoff hCut hBuffer hCutTime
    change _ ≤ (volume : Measure (Torus b.side)) (D h) * self + F h i p at hb
    rwa [hV h] at hb
  have hRead := warmQuarterRootMean_balanced_eq b (.bounded a) T k w sites roots hRoots
    (fun q i σ p ↦ ENNReal.ofReal (warmQuarterRootCenteredContactLoss b a T k q i σ p))
    (fun q i σ ↦ (measurable_warmQuarterRootCenteredContactLoss b a T k q i σ).ennreal_ofReal)
  have hOld := warmQuarterRootMean_balanced_eq b (.bounded a) T k w sites roots hRoots (fun _ _ _ _ ↦ 1)
    (fun _ _ _ ↦ measurable_const)
  simp only [one_mul] at hOld
  change W old = _ at hOld
  refine hRead.trans_le ?_
  calc
    _ ≤ ∑ h : I × Q, ∫⁻ p, ∑ i ∈ retained h.1 p, (vol * self + F h i p) ∂η :=
      Finset.sum_le_sum fun h _ ↦ lintegral_mono fun p ↦ Finset.sum_le_sum fun i hi ↦ hPoint h p i hi
    _ = vol * self * W old + ∑ h : I × Q, ∫⁻ p, ∑ i ∈ retained h.1 p, F h i p ∂η := by
      have hMeas (h : I × Q) : Measurable (fun p ↦ ∑ i ∈ retained h.1 p, (1 : ℝ≥0∞)) :=
        measurable_sparseProbeFilteredRootSum (retained h.1) (hRoot h.1) _ (fun _ ↦ measurable_const)
      simp_rw [Finset.sum_add_distrib, show ∀ (h : I × Q) (p : CanonicalLoopSample b),
        (∑ _i ∈ retained h.1 p, vol * self) = (vol * self) * ∑ _i ∈ retained h.1 p, (1 : ℝ≥0∞) from
          fun h p ↦ by rw [Finset.mul_sum]; simp only [mul_one],
        lintegral_add_left ((hMeas _).const_mul _), lintegral_const_mul _ (hMeas _), Finset.sum_add_distrib,
        ← Finset.mul_sum]
      rw [hOld]
    _ ≤ _ := add_le_add le_rfl hBath

end
end BoseEinstein
