import BoseEinstein.SweptDifferenceEntropy
import BoseEinstein.FreeEndpointKernel

/-!
# Averaging a bath contact over the inserted root

At fixed path samples, translating the inserted root absorbs their
relative starting position. Haar averaging gives the swept volume of
the increment difference divided by torus volume.
-/

namespace BoseEinstein

open MeasureTheory Set InformationTheory
open OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

/-- The starting point on the torus and the lifted increment of a half-path. -/
abbrev TorusHalfPath (L : SideLength) := Torus L × HalfIncrementPath

private theorem volume_torus_univ (L : SideLength) :
    (volume : Measure (Torus L)) univ = ENNReal.ofReal (L.val^3) := by
  rw [volume_pi, Measure.pi_univ]
  simp only [AddCircle.measure_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ENNReal.ofReal_pow L.property.le]

/-- The independent uniform translation of the inserted path. -/
def uniformInsertedRoot (L : SideLength) : Measure (Torus L) :=
  (ENNReal.ofReal (L.val^3))⁻¹ • volume

instance (L : SideLength) : IsProbabilityMeasure (uniformInsertedRoot L) := by
  constructor
  rw [uniformInsertedRoot, Measure.smul_apply, smul_eq_mul, volume_torus_univ,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (pow_pos L.property _)).ne' ENNReal.ofReal_ne_top]

private theorem measurePreserving_torus_add_right (L : SideLength) (a : Torus L) :
    MeasurePreserving (fun x : Torus L ↦ x + a) volume volume := by
  let _ : ∀ _ : Fin 3, (volume : Measure (AddCircle L.val)).IsAddHaarMeasure :=
    fun _ ↦ circleVolume_isAddHaarMeasure L
  let _ : (volume : Measure (Torus L)).IsAddHaarMeasure :=
    Measure.pi.isAddHaarMeasure (fun _ : Fin 3 ↦ (volume : Measure (AddCircle L.val)))
  let _ : (volume : Measure (Torus L)).IsAddRightInvariant := IsAddLeftInvariant.isAddRightInvariant
  exact measurePreserving_add_right volume a

private theorem torusDistance_eq_sub_zero (L : SideLength) (x y : Torus L) :
    torusDistance L x y = torusDistance L (x-y) 0 := by
  simp only [torusDistance, Pi.sub_apply, Pi.zero_apply, dist_eq_norm, sub_zero]

/-- For fixed half-paths, the translations that produce an equal-time contact. -/
def contactingInsertedRoots (L : SideLength) (R : ℝ) (bath inserted : TorusHalfPath L) :
    Set (Torus L) :=
  {z | ∃ u : Time,
    torusDistance L (torusIncrementPath L (z + inserted.1) inserted.2 u)
      (torusIncrementPath L bath.1 bath.2 u) ≤ R}

theorem contactingInsertedRoots_eq_preimage (L : SideLength) (R : ℝ)
    (bath inserted : TorusHalfPath L) :
    contactingInsertedRoots L R bath inserted =
      (fun z : Torus L ↦ z + (inserted.1 - bath.1)) ⁻¹'
        sweptTorusNeighborhood L R 0 (bath.2 - inserted.2) := by
  have hdist (z : Torus L) (u : Time) :
      torusDistance L (torusIncrementPath L (z + inserted.1) inserted.2 u)
        (torusIncrementPath L bath.1 bath.2 u) =
      torusDistance L (z + (inserted.1 - bath.1)) (torusIncrementPath L 0 (bath.2 - inserted.2) u) := by
    have hsub : torusIncrementPath L (z + inserted.1) inserted.2 u -
        torusIncrementPath L bath.1 bath.2 u =
          z + (inserted.1 - bath.1) - torusIncrementPath L 0 (bath.2 - inserted.2) u := by
      funext j
      simp only [torusIncrementPath, Pi.sub_apply, Pi.add_apply, Pi.zero_apply,
        ContinuousMap.sub_apply, AddCircle.coe_sub, zero_add]
      abel
    exact (torusDistance_eq_sub_zero _ _ _).trans
      ((congrArg (fun w ↦ torusDistance L w 0) hsub).trans (torusDistance_eq_sub_zero _ _ _).symm)
  ext z
  simp only [contactingInsertedRoots, sweptTorusNeighborhood, mem_ofPred_eq, mem_preimage, hdist]

theorem uniformInsertedRoot_contactingInsertedRoots (L : SideLength) (R : ℝ)
    (bath inserted : TorusHalfPath L) :
    uniformInsertedRoot L (contactingInsertedRoots L R bath inserted) =
      volume (sweptTorusNeighborhood L R 0 (bath.2 - inserted.2)) / ENNReal.ofReal (L.val^3) := by
  have hS : MeasurableSet (sweptTorusNeighborhood L R 0 (bath.2 - inserted.2)) :=
    (measurable_const.prodMk (measurable_id : Measurable (id : Torus L → Torus L)))
      (sweptTorusNeighborhood_joint_isClosed L R (0 : Torus L)).measurableSet
  rw [uniformInsertedRoot, Measure.smul_apply, smul_eq_mul, contactingInsertedRoots_eq_preimage,
    (measurePreserving_torus_add_right L (inserted.1 - bath.1)).measure_preimage hS.nullMeasurableSet,
    div_eq_mul_inv]
  exact mul_comm _ _

/-- Contact for independent bath, inserted-path, and root samples. -/
def translatedHalfContact (L : SideLength) (R : ℝ) {α β : Type*}
    (bath : α → TorusHalfPath L) (inserted : β → TorusHalfPath L) :
    Set ((α × β) × Torus L) :=
  {p | p.2 ∈ contactingInsertedRoots L R (bath p.1.1) (inserted p.1.2)}

theorem measurableSet_translatedHalfContact (L : SideLength) (R : ℝ) {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {bath : α → TorusHalfPath L}
    {inserted : β → TorusHalfPath L} (hm : Measurable bath) (hn : Measurable inserted) :
    MeasurableSet (translatedHalfContact L R bath inserted) := by
  let F (p : (α × β) × Torus L) : HalfIncrementPath × Torus L :=
    ((bath p.1.1).2 - (inserted p.1.2).2, p.2 + ((inserted p.1.2).1 - (bath p.1.1).1))
  have ha := hm.comp (measurable_fst.fst : Measurable (fun p : (α × β) × Torus L ↦ p.1.1))
  have hb := hn.comp (measurable_fst.snd : Measurable (fun p : (α × β) × Torus L ↦ p.1.2))
  have hF : Measurable F := (ha.snd.sub hb.snd).prodMk (measurable_snd.add (hb.fst.sub ha.fst))
  have he : translatedHalfContact L R bath inserted =
      F ⁻¹' {p | p.2 ∈ sweptTorusNeighborhood L R 0 p.1} := by
    ext p
    simp only [translatedHalfContact, mem_ofPred_eq, contactingInsertedRoots_eq_preimage, mem_preimage, F]
  rw [he]
  exact hF (sweptTorusNeighborhood_joint_isClosed L R (0 : Torus L)).measurableSet

/-- The root average depends only on the increment marginals. Within either
sample, the starting position and increment may be arbitrarily dependent. -/
theorem measure_translatedHalfContact_eq (L : SideLength) (R : ℝ) {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν]
    {bath : α → TorusHalfPath L} {inserted : β → TorusHalfPath L}
    (hm : Measurable bath) (hn : Measurable inserted) :
    ((μ.prod ν).prod (uniformInsertedRoot L)) (translatedHalfContact L R bath inserted) =
      (∫⁻ p : HalfIncrementPath × HalfIncrementPath,
        volume (sweptTorusNeighborhood L R 0 (p.1 - p.2)) ∂
          ((μ.map (Prod.snd ∘ bath)).prod (ν.map (Prod.snd ∘ inserted)))) / ENNReal.ofReal (L.val^3) := by
  let a := Prod.snd ∘ bath
  let b := Prod.snd ∘ inserted
  let F (p : HalfIncrementPath × HalfIncrementPath) := volume (sweptTorusNeighborhood L R 0 (p.1 - p.2))
  have ha : Measurable a := measurable_snd.comp hm
  have hb : Measurable b := measurable_snd.comp hn
  have hF : Measurable F := (measurable_volume_sweptTorusNeighborhood L R 0).comp
    (measurable_fst.sub measurable_snd)
  have hJoint : Measurable (fun p : α × β ↦ F (a p.1, b p.2)) := hF.comp (ha.prodMap hb)
  rw [Measure.prod_apply (measurableSet_translatedHalfContact L R hm hn)]
  calc
    _ = ∫⁻ p : α × β, F (a p.1, b p.2) / ENNReal.ofReal (L.val^3) ∂μ.prod ν := by
      apply lintegral_congr
      intro p
      exact uniformInsertedRoot_contactingInsertedRoots L R (bath p.1) (inserted p.2)
    _ = (∫⁻ p : α × β, F (a p.1, b p.2) ∂μ.prod ν) / ENNReal.ofReal (L.val^3) := by
      simp only [div_eq_mul_inv]
      exact lintegral_mul_const _ hJoint
    _ = _ := by
      change _ = (∫⁻ p, F p ∂(μ.map a).prod (ν.map b)) / ENNReal.ofReal (L.val^3)
      rw [Measure.map_prod_map μ ν ha hb, lintegral_map hF (ha.prodMap hb)]
      rfl

/-- A root-averaged contact estimate using only entropy bounds on the two
increment marginals. -/
theorem exists_measure_translatedHalfContact_le_of_klDiv_ne_top :
    ∃ C : ℝ, 0 < C ∧ ∀ {t R : ℝ} (_ht : 0 < t) (_hR : 0 < R)
      (L : SideLength) {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
      (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
      {bath : α → TorusHalfPath L} {inserted : β → TorusHalfPath L}
      (_hm : Measurable bath) (_hn : Measurable inserted),
      klDiv (μ.map (Prod.snd ∘ bath)) (freeHalfIncrementLaw t) ≠ ∞ →
      klDiv (ν.map (Prod.snd ∘ inserted)) (freeHalfIncrementLaw t) ≠ ∞ →
      ((μ.prod ν).prod (uniformInsertedRoot L)) (translatedHalfContact L R bath inserted) ≤
        ENNReal.ofReal (C * (R^3 * (1 +
          (klDiv (μ.map (Prod.snd ∘ bath)) (freeHalfIncrementLaw t)).toReal +
          (klDiv (ν.map (Prod.snd ∘ inserted)) (freeHalfIncrementLaw t)).toReal) + 2*t*R) / L.val^3) := by
  obtain ⟨C, hC, h⟩ := exists_lintegral_sweptTorusNeighborhood_sub_le
  refine ⟨C, hC, fun {t R} ht hR L {α β} _ _ μ ν _ _ {bath inserted} hm hn hKμ hKν ↦ ?_⟩
  let a := μ.map (Prod.snd ∘ bath)
  let b := ν.map (Prod.snd ∘ inserted)
  let _ : IsProbabilityMeasure a :=
    (Measure.isProbabilityMeasure_map_iff (measurable_snd.comp hm).aemeasurable).mpr inferInstance
  let _ : IsProbabilityMeasure b :=
    (Measure.isProbabilityMeasure_map_iff (measurable_snd.comp hn).aemeasurable).mpr inferInstance
  have hBound := h ht hR L (0 : Torus L) a b hKμ hKν
  rw [measure_translatedHalfContact_eq L R μ ν hm hn, ENNReal.ofReal_div_of_pos (pow_pos L.property _)]
  gcongr

end
end BoseEinstein
