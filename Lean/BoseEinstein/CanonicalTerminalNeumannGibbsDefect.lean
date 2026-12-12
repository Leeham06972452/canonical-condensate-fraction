import BoseEinstein.CanonicalTerminalNeumannFockDefect
import BoseEinstein.CuttingCanonicalEigenjets
import BoseEinstein.CuttingGibbsEnergy

/-! # Neumann no-escape estimate for the physical canonical local state -/

namespace BoseEinstein

open MeasureTheory Set
open scoped ENNReal InnerProductSpace
open private finite_cutNeumannCell finite_cutNeumannOutside from BoseEinstein.CanonicalTerminalNeumannColumns

noncomputable section

/-- The kinetic integral of the original wave gradient in directions whose
particle lies in the indicated Cartesian cube. -/
def terminalJetLocalKinetic (b : Box) (o : Fin 3 → ℝ) (l : ℝ) (u : Jet b) : ℝ :=
  ∑ p : Direction b, ∫ X in {X | localTorusPositionLift b.side (X p.1) ∈ localHalfOpenCube o l}, ‖u.2 p X‖ ^ 2

private theorem terminalJetLocalKinetic_nonneg (b : Box) (o : Fin 3 → ℝ) (l : ℝ) (u : Jet b) :
    0 ≤ terminalJetLocalKinetic b o l u :=
  Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _

private theorem terminalJetLocalKinetic_le_energy (b : Box) (o : Fin 3 → ℝ) (l : ℝ)
    (v : Interaction) (u : Jet b) : terminalJetLocalKinetic b o l u ≤ quadraticEnergy b v u := by
  apply le_trans _ (le_add_of_nonneg_right (integral_nonneg fun X ↦
    mul_nonneg (v.pairEnergy_nonneg b X) (sq_nonneg _)))
  apply Finset.sum_le_sum
  intro p _
  rw [← integral_lp_norm_sq]
  exact setIntegral_le_integral ((Lp.memLp (u.2 p)).integrable_norm_pow (by norm_num))
    (.of_forall fun _ ↦ sq_nonneg _)

/-- Exact thermal local kinetic budget in the two canonical eigenjet representations. -/
def canonicalTerminalNeumannKineticMean (b : Box) (v : Interaction) (T : Temperature)
    (o : Fin 3 → ℝ) (l : ℝ) : ℝ :=
  match v with
  | .bounded v => ∑' i, gibbsEnergyWeight (boundedEigenenergy b v) T i *
      terminalJetLocalKinetic b o l (boundedEigenJet b v i)
  | .hardSphere a => ∑' i, gibbsEnergyWeight (hardSphereEigenenergy b a) T i *
      terminalJetLocalKinetic b o l (hardSphereEigenJet b a i)

variable (b : Box) (o : Fin 3 → ℝ) {l : ℝ}
  (hSub : localHalfOpenCube o l ⊆ localHalfOpenCube 0 b.side.val) (P N : ℕ)
  {J : Finset (Fin b.particles) → Type*}
  (B : ∀ S, HilbertBasis (J S) ℂ (Lp ℂ 2 (cutOutsideMeasure b S (localHalfOpenCube o l))))

private theorem terminalCutNumberTail_eq (ψ : ConfigurationL2 b) :
    (∑ S : Finset (Fin b.particles), if P < S.card then
      ‖localCubeCutRestrict b S (measurableSet_localHalfOpenCube o l) hSub ψ‖ ^ 2 else 0) =
        ∫ X in {X | P < localNumber (localTorusPositionLift b.side ⁻¹' localHalfOpenCube o l) X}, ‖ψ X‖ ^ 2 := by
  let Q := localHalfOpenCube o l
  let hQ := measurableSet_localHalfOpenCube o l
  let F : Finset (Fin b.particles) → ℝ := fun S ↦ if P < S.card then 1 else 0
  let A : Set (Configuration b) := {X | P < localNumber (localTorusPositionLift b.side ⁻¹' Q) X}
  have hA : MeasurableSet A := (measurable_localNumber
    ((measurePreserving_localTorusPositionLift b.side).measurable hQ)) MeasurableSet.of_discrete
  have h := sum_setIntegral_localCubeTorusCut b hQ F ((Lp.memLp ψ).integrable_norm_pow (by norm_num))
  simp only [norm_localCubeCutRestrict_sq]
  simp only [F, ite_mul, one_mul, zero_mul] at h
  trans ∫ X, (if P < (localCubeCutLabels b (Q := Q) X).card then ‖ψ X‖ ^ 2 else 0)
  · exact h
  rw [← integral_indicator hA]
  congr 1
  funext X
  change (if X ∈ A then ‖ψ X‖ ^ 2 else 0) = A.indicator (fun X ↦ ‖ψ X‖ ^ 2) X
  rw [Set.indicator]
  by_cases hx : X ∈ A <;> simp [hx]

set_option maxHeartbeats 750000 in
private theorem cartesianCutSpectralExpectation_neumannDefect {I : Type*}
    (hl : 0 < l) {v : Interaction} (p : I → ℝ) (u : I → Jet b)
    (hp : ∀ i, 0 ≤ p i) (hpS : Summable p) (hu : ∀ i, u i ∈ formDomain b v)
    (hu₁ : ∀ i, ‖(u i).1‖ = 1) (hE : Summable (fun i ↦ p i * quadraticEnergy b v (u i))) :
    (cartesianCutSpectralExpectation b (measurableSet_localHalfOpenCube o l) hSub B p (fun i ↦ (u i).1)
      (ContinuousLinearMap.id ℂ _ - cartesianNeumannFockProjection o l P N)).re ≤
      (spectralSpatialMeasure p (fun i ↦ (u i).1)).real
        {X | P < localNumber (localTorusPositionLift b.side ⁻¹' localHalfOpenCube o l) X} +
      (∑' i, p i * terminalJetLocalKinetic b o l (u i)) / (Real.pi * ((N + 1 : ℕ) : ℝ) / l) ^ 2 := by
  let Q := localHalfOpenCube o l
  let hQ := measurableSet_localHalfOpenCube o l
  let A : Set (Configuration b) := {X | P < localNumber (localTorusPositionLift b.side ⁻¹' Q) X}
  let T (i : I) := ∫ X in A, ‖(u i).1 X‖ ^ 2
  let K (i : I) := terminalJetLocalKinetic b o l (u i)
  let m := (Real.pi * ((N + 1 : ℕ) : ℝ) / l) ^ 2
  let H := CartesianCutFock Q
  let L : H →L[ℂ] H := ContinuousLinearMap.id ℂ H - cartesianNeumannFockProjection o l P N
  let E := Complex.reCLM.comp ((ContinuousLinearMap.apply ℂ ℂ L).restrictScalars ℝ)
  let F (i : I) := cartesianCutWaveExpectation b hQ hSub B (u i).1
  have hA : MeasurableSet A := (measurable_localNumber
    ((measurePreserving_localTorusPositionLift b.side).measurable hQ)) MeasurableSet.of_discrete
  have hpw : Summable (fun i ↦ p i * ‖(u i).1‖ ^ 2) := by simpa only [hu₁, one_pow, mul_one] using hpS
  have hF : Summable (fun i ↦ (p i : ℂ) • F i) := Summable.of_norm_bounded hpS (fun i ↦ by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hp i)]
    have h := norm_cartesianCutWaveExpectation_le b hQ hSub (fun S ↦ physicalCutNeumannBasis b S o hl) B (u i).1
    rw [hu₁, one_pow] at h
    exact mul_le_of_le_one_right (hp i) h)
  have hT : Summable (fun i ↦ p i * T i) := summable_weighted_setIntegral_lp_norm_sq p _ hp hpw A
  have hK : Summable (fun i ↦ p i * K i) := hE.of_nonneg_of_le
    (fun i ↦ mul_nonneg (hp i) (terminalJetLocalKinetic_nonneg b o l (u i)))
    (fun i ↦ mul_le_mul_of_nonneg_left (terminalJetLocalKinetic_le_energy b o l v (u i)) (hp i))
  have hS : Summable (fun i ↦ p i * (T i + K i / m)) := by
    simpa only [mul_add, mul_div_assoc] using hT.add (hK.div_const m)
  change E (∑' i, (p i : ℂ) • F i) ≤ (spectralSpatialMeasure p (fun i ↦ (u i).1)).real A + (∑' i, p i * K i) / m
  rw [E.map_tsum hF, measureReal_def,
    spectralSpatialMeasure_apply p (fun i ↦ (u i).1) hp hpw hA,
    ENNReal.toReal_ofReal (tsum_nonneg fun i ↦ mul_nonneg (hp i) (integral_nonneg fun _ ↦ sq_nonneg _))]
  have hBound (i : I) : E (F i) ≤ T i + K i / m := by
    have h := cartesianCutWaveExpectation_neumannDefect_le o hl P N b hSub B (hu i)
    rw [terminalCutNumberTail_eq b o hSub P (u i).1] at h
    exact h
  have hTerm (i : I) : E ((p i : ℂ) • F i) = p i * E (F i) := by
    change E (p i • F i) = p i * E (F i)
    rw [map_smul, smul_eq_mul]
  calc
    _ ≤ ∑' i, p i * (T i + K i / m) := Summable.tsum_le_tsum
      (fun i ↦ (hTerm i).le.trans (mul_le_mul_of_nonneg_left (hBound i) (hp i))) (E.summable hF) hS
    _ = _ := by
      simp only [mul_add, ← mul_div_assoc]
      rw [hT.tsum_add (hK.div_const m), tsum_div_const]

set_option maxHeartbeats 1250000 in
/-- Canonical sharp-cut Gibbs mass outside the common finite Fock cutoff is
controlled by the exact phase-zero occupation tail and the thermal local
Neumann kinetic budget. The estimate applies to both physical interactions. -/
theorem canonicalCartesianCutExpectation_neumannDefect_le (hl : 0 < l)
    (v : Interaction) (T : Temperature) (hZ : 0 < interactionPartitionFunction b v T) :
    (canonicalCartesianCutExpectation b (measurableSet_localHalfOpenCube o l) hSub B v T
      (ContinuousLinearMap.id ℂ _ - cartesianNeumannFockProjection o l P N)).re ≤
      (canonicalTerminalNumberLaw b v T (localTorusPositionLift b.side ⁻¹' localHalfOpenCube o l)).real
        {n | P < n} +
      canonicalTerminalNeumannKineticMean b v T o l / (Real.pi * ((N + 1 : ℕ) : ℝ) / l) ^ 2 := by
  let Q := localTorusPositionLift b.side ⁻¹' localHalfOpenCube o l
  have hQ : MeasurableSet Q := (measurePreserving_localTorusPositionLift b.side).measurable
    (measurableSet_localHalfOpenCube o l)
  have hGen {I : Type} (v : Interaction) (hZ : 0 < interactionPartitionFunction b v T)
      (E : I → ℝ) (u : I → Jet b) (hu : ∀ i, u i ∈ formDomain b v)
      (hu₁ : ∀ i, ‖(u i).1‖ = 1) (huE : ∀ i, quadraticEnergy b v (u i) = E i)
      (hS : Summable (boltzmannWeight E T)) (hS₂ : Summable (boltzmannWeight E (doubleTemperature T)))
      (hZE : partitionFunction E T = interactionPartitionFunction b v T)
      (hSpec : canonicalHalfPositionMeasure b v T = spectralSpatialMeasure (gibbsEnergyWeight E T) (fun i ↦ (u i).1)) :
      (cartesianCutSpectralExpectation b (measurableSet_localHalfOpenCube o l) hSub B
        (gibbsEnergyWeight E T) (fun i ↦ (u i).1)
        (ContinuousLinearMap.id ℂ _ - cartesianNeumannFockProjection o l P N)).re ≤
      (canonicalTerminalNumberLaw b v T Q).real {n | P < n} +
        (∑' i, gibbsEnergyWeight E T i * terminalJetLocalKinetic b o l (u i)) /
          (Real.pi * ((N + 1 : ℕ) : ℝ) / l) ^ 2 := by
    have hZE' : 0 < partitionFunction E T := hZE ▸ hZ
    have hES : Summable (fun i ↦ gibbsEnergyWeight E T i * quadraticEnergy b v (u i)) := by
      exact (summable_gibbsEnergyMoment E T (fun i ↦ huE i ▸ quadraticEnergy_nonneg b v (u i)) hZE' hS₂).congr
        (fun i ↦ by rw [huE, mul_comm])
    have h := cartesianCutSpectralExpectation_neumannDefect b o hSub P N B hl (gibbsEnergyWeight E T) u
      (fun i ↦ div_nonneg (boltzmannWeight_pos E T i).le hZE'.le) (hS.div_const _) hu hu₁ hES
    rw [canonicalTerminalNumberLaw, measureReal_def,
      Measure.map_apply (measurable_localNumber hQ) MeasurableSet.of_discrete, hSpec]
    exact h
  cases v with
  | bounded v =>
    have hSpec : canonicalHalfPositionMeasure b (.bounded v) T =
        spectralSpatialMeasure (gibbsEnergyWeight (boundedEigenenergy b v) T) (fun i ↦ (boundedEigenJet b v i).1) := by
      simp only [boundedEigenJet_fst]
      exact canonicalHalfPositionMeasure_bounded_eq_spectralSpatialMeasure b v T
    have hZE : partitionFunction (boundedEigenenergy b v) T = interactionPartitionFunction b (.bounded v) T := rfl
    have h := hGen (I := BoundedEigenIndex b v) (.bounded v) hZ (boundedEigenenergy b v) (boundedEigenJet b v) (boundedEigenJet_mem_formDomain b v)
      (orthonormal_boundedEigenJet_fst b v).norm_eq_one (quadraticEnergy_boundedEigenJet b v)
      (boundedBoltzmannTrace b v T).1 (boundedBoltzmannTrace b v (doubleTemperature T)).1 hZE hSpec
    change (cartesianCutSpectralExpectation b (measurableSet_localHalfOpenCube o l) hSub B
        (gibbsEnergyWeight (boundedEigenenergy b v) T) (fun i ↦ (boundedEigenJet b v i).1)
        (ContinuousLinearMap.id ℂ _ - cartesianNeumannFockProjection o l P N)).re ≤
      (canonicalTerminalNumberLaw b (.bounded v) T Q).real {n | P < n} + _
    exact h
  | hardSphere a =>
    have hZE : partitionFunction (hardSphereEigenenergy b a) T = interactionPartitionFunction b (.hardSphere a) T := rfl
    have hSpec : canonicalHalfPositionMeasure b (.hardSphere a) T =
        spectralSpatialMeasure (gibbsEnergyWeight (hardSphereEigenenergy b a) T) (fun i ↦ (hardSphereEigenJet b a i).1) := by
      simp only [hardSphereEigenJet_fst]
      exact canonicalHalfPositionMeasure_hardSphere_eq_spectralSpatialMeasure b a T hZ
    have h := hGen (I := HardSphereEigenIndex b a) (.hardSphere a) hZ (hardSphereEigenenergy b a) (hardSphereEigenJet b a)
      (hardSphereEigenJet_mem_formDomain b a) (orthonormal_hardSphereEigenJet_fst b a).norm_eq_one
      (quadraticEnergy_hardSphereEigenJet b a) (hardSphereBoltzmannTrace b a T).1
      (hardSphereBoltzmannTrace b a (doubleTemperature T)).1 hZE hSpec
    change (cartesianCutSpectralExpectation b (measurableSet_localHalfOpenCube o l) hSub B
        (gibbsEnergyWeight (hardSphereEigenenergy b a) T) (fun i ↦ (hardSphereEigenvector b a i).val)
        (ContinuousLinearMap.id ℂ _ - cartesianNeumannFockProjection o l P N)).re ≤
      (canonicalTerminalNumberLaw b (.hardSphere a) T Q).real {n | P < n} + _
    simpa only [hardSphereEigenJet_fst, canonicalTerminalNeumannKineticMean] using h

end
end BoseEinstein
