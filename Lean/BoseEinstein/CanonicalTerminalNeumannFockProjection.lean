import BoseEinstein.CanonicalTerminalNeumannTail

/-! # Box-independent finite Neumann projections in the Cartesian Fock space -/

namespace BoseEinstein

open MeasureTheory Set
open scoped ENNReal InnerProductSpace
open private cutInsideReindex cutInsideMeasure_eq_pi from BoseEinstein.CanonicalTerminalOccupationProjection
open private cutNeumannOrigin finite_cutNeumannCell finite_cutNeumannInside finite_cutNeumannOutside
  from BoseEinstein.CanonicalTerminalNeumannColumns

noncomputable section

private def sectorNeumannFlat (n : ℕ) : (Fin n → Fin 3 → ℝ) ≃ᵐ (Fin n × Fin 3 → ℝ) where
  toEquiv := ⟨fun x p ↦ x p.1 p.2, fun x i j ↦ x (i, j), fun _ ↦ rfl, fun _ ↦ rfl⟩
  measurable_toFun := Measurable.of_eval fun p ↦ (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
  measurable_invFun := Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ measurable_pi_apply (i, j)

private theorem measurePreserving_sectorNeumannFlat (n : ℕ) (o : Fin 3 → ℝ) (l : ℝ) :
    MeasurePreserving (sectorNeumannFlat n)
      (Measure.pi fun _ : Fin n ↦ (volume : Measure (Fin 3 → ℝ)).restrict (localHalfOpenCube o l))
      (localNeumannRectangleMeasure (fun p : Fin n × Fin 3 ↦ o p.2) l) := by
  refine ⟨(sectorNeumannFlat n).measurable, ?_⟩
  rw [localNeumannRectangleMeasure, localNeumannRectangle,
    show (volume : Measure (Fin n × Fin 3 → ℝ)) = Measure.pi (fun _ ↦ (volume : Measure ℝ)) from volume_pi,
    Measure.restrict_pi_pi]
  refine (Measure.pi_eq (fun s hs ↦ ?_)).symm
  have hPre : sectorNeumannFlat n ⁻¹' (univ.pi s) = univ.pi (fun i ↦ univ.pi fun j ↦ s (i, j)) := by
    ext x
    simp only [mem_preimage, mem_univ_pi, Prod.forall]
    rfl
  rw [Measure.map_apply (sectorNeumannFlat n).measurable (MeasurableSet.univ_pi hs), hPre,
    Measure.pi_pi, Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro i _
  rw [restrict_localHalfOpenCube_eq, localClosedCube, volume_pi, Measure.restrict_pi_pi, Measure.pi_pi]

/-- A Neumann product cosine in the common `n`-particle position sector. -/
def cartesianNeumannSectorMode (o : Fin 3 → ℝ) (l : ℝ) (n : ℕ) (k : Fin n × Fin 3 → ℕ) :
    CartesianCutSector (localHalfOpenCube o l) n :=
  Lp.compMeasurePreservingₗᵢ ℂ (sectorNeumannFlat n) (measurePreserving_sectorNeumannFlat n o l)
    (localNeumannRectangleModeL2 (fun p : Fin n × Fin 3 ↦ o p.2) l k)

theorem orthonormal_cartesianNeumannSectorMode (o : Fin 3 → ℝ) {l : ℝ} (hl : 0 < l) (n : ℕ) :
    Orthonormal ℂ (cartesianNeumannSectorMode o l n) :=
  (orthonormal_localNeumannRectangleModeL2 (fun p : Fin n × Fin 3 ↦ o p.2) hl).comp_linearIsometry
    (Lp.compMeasurePreservingₗᵢ ℂ (sectorNeumannFlat n) (measurePreserving_sectorNeumannFlat n o l))

private theorem ae_cartesianNeumannSectorMode (o : Fin 3 → ℝ) (l : ℝ) (n : ℕ) (k : Fin n × Fin 3 → ℕ) :
    (cartesianNeumannSectorMode o l n k : (Fin n → Fin 3 → ℝ) → ℂ) =ᵐ[
      Measure.pi fun _ : Fin n ↦ (volume : Measure (Fin 3 → ℝ)).restrict (localHalfOpenCube o l)]
      fun x ↦ (localNeumannRectangleMode (fun p : Fin n × Fin 3 ↦ o p.2) l k (sectorNeumannFlat n x) : ℂ) :=
  (Lp.coeFn_compMeasurePreserving _ (measurePreserving_sectorNeumannFlat n o l)).trans
    ((measurePreserving_sectorNeumannFlat n o l).quasiMeasurePreserving.ae (ae_localNeumannRectangleModeL2 _ _ _))

variable (b : Box) (S : Finset (Fin b.particles)) (o : Fin 3 → ℝ) (l : ℝ)

private def cutNeumannParticleReindex : Fin S.card ≃ S :=
  ((Fintype.equivFin S).trans (finCongr (Fintype.card_coe S))).symm

private def cutNeumannModeReindex : (LocalCubeDirection b S → ℕ) ≃ (Fin S.card × Fin 3 → ℕ) :=
  (Equiv.piCongrLeft (fun _ : S × Fin 3 ↦ ℕ)
    ((cutNeumannParticleReindex b S).prodCongr (Equiv.refl (Fin 3)))).symm

private theorem cutNeumannModeReindex_apply (k : LocalCubeDirection b S → ℕ) (p : Fin S.card × Fin 3) :
    cutNeumannModeReindex b S k p = k (cutNeumannParticleReindex b S p.1, p.2) := rfl

set_option maxHeartbeats 500000 in
private theorem cutInsideReindex_physicalCutNeumannMode (k : LocalCubeDirection b S → ℕ) :
    cutInsideReindex b S (localHalfOpenCube o l) (physicalCutNeumannMode b S o l k) =
      cartesianNeumannSectorMode o l S.card (cutNeumannModeReindex b S k) := by
  let e := cutNeumannParticleReindex b S
  let Q := localHalfOpenCube o l
  let R := MeasurableEquiv.piCongrLeft (fun _ : S ↦ Fin 3 → ℝ) e
  have hR : MeasurePreserving R
      (Measure.pi fun _ : Fin S.card ↦ (volume : Measure (Fin 3 → ℝ)).restrict Q)
      (cutInsideMeasure b S Q) := (cutInsideMeasure_eq_pi b S Q).symm ▸
        measurePreserving_piCongrLeft (fun _ : S ↦ (volume : Measure (Fin 3 → ℝ)).restrict Q) e
  apply Lp.ext
  have h₁ : (cutInsideReindex b S Q (physicalCutNeumannMode b S o l k) :
      (Fin S.card → Fin 3 → ℝ) → ℂ) =ᵐ[
      Measure.pi fun _ : Fin S.card ↦ (volume : Measure (Fin 3 → ℝ)).restrict Q]
        fun x ↦ physicalCutNeumannMode b S o l k (R x) :=
    Lp.coeFn_compMeasurePreserving _ hR
  filter_upwards [h₁, hR.quasiMeasurePreserving.ae (ae_physicalCutNeumannMode b S o l k),
    ae_cartesianNeumannSectorMode o l S.card (cutNeumannModeReindex b S k)] with x hx₁ hx₂ hx₃
  rw [hx₁, hx₂, hx₃]
  apply congrArg Complex.ofReal
  simp only [localNeumannRectangleMode]
  let d := e.prodCongr (Equiv.refl (Fin 3))
  rw [← d.prod_comp (fun p ↦ normalizedLocalNeumannCosine
    (cutNeumannOrigin b S o p) l (k p) (cutNeumannFlat b S (R x) p))]
  apply Finset.prod_congr rfl
  intro p _
  rw [cutNeumannModeReindex_apply]
  change normalizedLocalNeumannCosine (o p.2) l (k (e p.1, p.2)) ((R x) (e p.1) p.2) =
    normalizedLocalNeumannCosine (o p.2) l (k (e p.1, p.2)) (x p.1 p.2)
  rw [show (R x) (e p.1) = x p.1 from
    MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : S ↦ Fin 3 → ℝ) e x p.1]

private theorem physicalCutNeumannWindow_mem_reindex (N : ℕ) (k : LocalCubeDirection b S → ℕ) :
    k ∈ physicalCutNeumannWindow b S N ↔
      cutNeumannModeReindex b S k ∈ Finset.Iic (fun _ : Fin S.card × Fin 3 ↦ N) := by
  simp only [physicalCutNeumannWindow, Finset.mem_Iic, Pi.le_def, cutNeumannModeReindex_apply]
  refine ⟨fun h p ↦ h _, fun h p ↦ ?_⟩
  obtain ⟨i, j⟩ := p
  simpa using h ((cutNeumannParticleReindex b S).symm i, j)

/-- The common finite-rank Fock cutoff retains particle numbers at most `P`
and Neumann coordinate indices at most `N` in each retained sector. -/
def cartesianNeumannFockProjection (P N : ℕ) : CartesianCutFock (localHalfOpenCube o l) →L[ℂ]
    CartesianCutFock (localHalfOpenCube o l) :=
  ∑ n ∈ Finset.Iic P, ∑ k ∈ Finset.Iic (fun _ : Fin n × Fin 3 ↦ N),
    let w : CartesianCutFock (localHalfOpenCube o l) := lp.single 2 n (cartesianNeumannSectorMode o l n k)
    InnerProductSpace.rankOne ℂ w w

private theorem cartesianNeumannFockProjection_single (P N n : ℕ)
    (x : CartesianCutSector (localHalfOpenCube o l) n) :
    cartesianNeumannFockProjection o l P N (lp.single 2 n x) =
      if n ≤ P then lp.single 2 n (∑ k ∈ Finset.Iic (fun _ : Fin n × Fin 3 ↦ N),
        ⟪cartesianNeumannSectorMode o l n k, x⟫_ℂ • cartesianNeumannSectorMode o l n k) else 0 := by
  simp only [cartesianNeumannFockProjection, sum_apply, InnerProductSpace.rankOne_apply,
    lp.inner_single_left]
  have hzero (m : ℕ) (hm : m ≠ n) :
      (∑ k ∈ Finset.Iic (fun _ : Fin m × Fin 3 ↦ N),
        ⟪cartesianNeumannSectorMode o l m k, (lp.single 2 n x : CartesianCutFock (localHalfOpenCube o l)) m⟫_ℂ •
          (lp.single 2 m (cartesianNeumannSectorMode o l m k) : CartesianCutFock (localHalfOpenCube o l))) = 0 := by
    simp [Pi.single_eq_of_ne hm]
  by_cases hn : n ≤ P
  · rw [ite_eq_left hn, Finset.sum_eq_single n]
    · let L := lp.singleContinuousLinearMap ℂ (CartesianCutSector (localHalfOpenCube o l)) 2 n
      change (∑ k ∈ Finset.Iic (fun _ : Fin n × Fin 3 ↦ N),
        ⟪cartesianNeumannSectorMode o l n k, (lp.single 2 n x : CartesianCutFock (localHalfOpenCube o l)) n⟫_ℂ •
          L (cartesianNeumannSectorMode o l n k)) = L _
      simp only [lp.single_apply, Pi.single_eq_same, map_sum, map_smul]
    · exact fun m _ hm ↦ hzero m hm
    · exact fun h ↦ (h (Finset.mem_Iic.mpr hn)).elim
  · rw [ite_eq_right hn]
    exact Finset.sum_eq_zero fun m hm ↦ hzero m (fun he ↦ hn (he ▸ Finset.mem_Iic.mp hm))

set_option maxHeartbeats 600000 in
/-- The common Fock projection acts on each original physical branch by its
Neumann finite-mode projection, after the exact local particle reindexing. -/
theorem cartesianNeumannFockProjection_cutColumn
    (hSub : localHalfOpenCube o l ⊆ localHalfOpenCube 0 b.side.val)
    {J : Type*} (B : HilbertBasis J ℂ (Lp ℂ 2 (cutOutsideMeasure b S (localHalfOpenCube o l))))
    (P N : ℕ) (u : Jet b) (j : J) :
    let C := physicalCutColumn b S (measurableSet_localHalfOpenCube o l) hSub B u j
    let R := cutInsideReindex b S (localHalfOpenCube o l)
    cartesianNeumannFockProjection o l P N (lp.single 2 S.card (R C)) =
      if S.card ≤ P then lp.single 2 S.card (R (∑ k ∈ physicalCutNeumannWindow b S N,
        ⟪physicalCutNeumannMode b S o l k, C⟫_ℂ • physicalCutNeumannMode b S o l k)) else 0 := by
  let C := physicalCutColumn b S (measurableSet_localHalfOpenCube o l) hSub B u j
  let R := cutInsideReindex b S (localHalfOpenCube o l)
  change cartesianNeumannFockProjection o l P N (lp.single 2 S.card (R C)) =
    if S.card ≤ P then lp.single 2 S.card (R (∑ k ∈ physicalCutNeumannWindow b S N,
      ⟪physicalCutNeumannMode b S o l k, C⟫_ℂ • physicalCutNeumannMode b S o l k)) else 0
  rw [cartesianNeumannFockProjection_single]
  by_cases hS : S.card ≤ P
  · simp only [ite_eq_left hS]
    congr 1
    have hMode (k) : R (physicalCutNeumannMode b S o l k) =
        cartesianNeumannSectorMode o l S.card (cutNeumannModeReindex b S k) :=
      cutInsideReindex_physicalCutNeumannMode b S o l k
    simp only [map_sum, map_smul, ← R.inner_map_map, hMode]
    symm
    exact Finset.sum_equiv (cutNeumannModeReindex b S) (physicalCutNeumannWindow_mem_reindex b S N) (fun _ _ ↦ rfl)
  · simp only [ite_eq_right hS]

end
end BoseEinstein
