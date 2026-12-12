import BoseEinstein.PeriodicCartesianWeylSplit
import BoseEinstein.SharpScatteringSpectatorTrace

/-! # Product exponential sectors on the labelled canonical branches -/

namespace BoseEinstein

open Filter Function MeasureTheory Set
open scoped ENNReal InnerProductSpace
open private cartesianCutVolume from BoseEinstein.CanonicalTerminalCoherentProjection
open private terminalCartesianLift terminalConfigurationLift measurePreserving_terminalCartesianLift
  measurePreserving_terminalConfigurationLift from BoseEinstein.CanonicalTerminalModalFock
open private terminalMeshCoordinate_project from BoseEinstein.CanonicalTerminalOccupationRounding
open private cartesianFockExponential_sector_ae from BoseEinstein.CartesianFockExponential
open private localHalfOpenCube_ae_eq_terminalCube from BoseEinstein.CanonicalTerminalNeumannOccupationLimit
open private cutInsideMeasure_eq_pi cutInsideReindex cutBranchColumn
  from BoseEinstein.CanonicalTerminalOccupationProjection
open private cutInsideMeasure_finite cutOutsideMeasure_finite
  from BoseEinstein.CanonicalTerminalOccupationProjection
open private ae_cutInsideReindex from BoseEinstein.CanonicalTerminalSymmetricCut
open private exchangeColumnCLM exchangeColumn_cutProduct from BoseEinstein.SharpScatteringSpectatorTrace

noncomputable section

theorem localHalfOpenCube_subset_of_le {s t : ℝ} (h : s ≤ t) :
    localHalfOpenCube 0 s ⊆ localHalfOpenCube 0 t := by
  intro x hx j hj
  exact ⟨(hx j hj).1, (hx j hj).2.trans_le (add_le_add_right h _)⟩

private theorem terminalCartesianLift_ae_eq_localTorusPositionLift (L : SideLength) :
    terminalCartesianLift L =ᵐ[(volume : Measure (Torus L))] localTorusPositionLift L := by
  have h := (measurePreserving_terminalCartesianLift L).quasiMeasurePreserving.ae
    (show ∀ᵐ x ∂volume.restrict (cartesianTerminalCube L.val), x ∈ localHalfOpenCube 0 L.val by
      change ∀ᵐ x ∂cartesianCutVolume (cartesianTerminalCube L.val), x ∈ localHalfOpenCube 0 L.val
      rw [← cartesianCutVolume_halfOpen_eq_terminal L.val]
      exact ae_restrict_mem (measurableSet_localHalfOpenCube 0 L.val))
  filter_upwards [h] with x hx
  change terminalCartesianLift L x ∈ localHalfOpenCube 0 L.val at hx
  rw [← localTorusPositionLift_project_of_mem L _ hx]
  congr 1
  funext j
  exact terminalMeshCoordinate_project L (x j)

private theorem cartesianTorusSectorEquiv_exponential_ae (L : SideLength)
    (u : CartesianCutOrbital (cartesianTerminalCube L.val)) (n : ℕ) :
    cartesianTorusSectorEquiv L n ((cartesianFockExponential (cartesianTerminalCube L.val) u).val n)
      =ᵐ[(volume : Measure (Configuration ⟨n, L⟩))]
      fun x ↦ (∏ i, u (localTorusPositionLift L (x i))) / (Real.sqrt (n.factorial : ℝ) : ℂ) := by
  let e := (cartesianFockExponential (cartesianTerminalCube L.val) u).val n
  let h := measurePreserving_terminalConfigurationLift L n
  have hCharts : ∀ᵐ x ∂(volume : Measure (Configuration ⟨n, L⟩)), ∀ i,
      terminalCartesianLift L (x i) = localTorusPositionLift L (x i) :=
    ae_all_iff.mpr fun i ↦ (Measure.quasiMeasurePreserving_eval
      (fun _ : Fin n ↦ (volume : Measure (Torus L))) i).ae
      (terminalCartesianLift_ae_eq_localTorusPositionLift L)
  filter_upwards [Lp.coeFn_compMeasurePreserving e h,
    h.quasiMeasurePreserving.ae (cartesianFockExponential_sector_ae _ u n), hCharts]
    with x hE hP hC
  change cartesianTorusSectorEquiv L n e x = e (terminalConfigurationLift L n x) at hE
  change e (terminalConfigurationLift L n x) = _ at hP
  rw [hE, hP]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [terminalConfigurationLift, hC i]

variable (b : Box) (A : SideLength) (hAL : A.val ≤ b.side.val)

private abbrev sharpCube := localHalfOpenCube 0 A.val
private abbrev exteriorCube := cartesianTerminalCube b.side.val \ cartesianTerminalCube A.val

private theorem restrict_halfOpenExterior_eq_terminalExterior :
    cartesianCutVolume (localHalfOpenCube 0 b.side.val \ sharpCube A) =
      cartesianCutVolume (exteriorCube b A) := by
  apply Measure.restrict_congr_set
  filter_upwards [localHalfOpenCube_ae_eq_terminalCube b.side.val,
    localHalfOpenCube_ae_eq_terminalCube A.val] with x hL hA
  exact propext (and_congr (iff_of_eq hL) (not_congr (iff_of_eq hA)))

private theorem measurePreserving_outsideLift :
    MeasurePreserving (localTorusPositionLift b.side)
      ((volume : Measure (Torus b.side)).restrict (localTorusPositionLift b.side ⁻¹' sharpCube A)ᶜ)
      (cartesianCutVolume (exteriorCube b A)) := by
  let h := (measurePreserving_localTorusPositionLift b.side).restrict_preimage
    (measurableSet_localHalfOpenCube 0 A.val).compl
  rw [Measure.restrict_restrict (measurableSet_localHalfOpenCube 0 A.val).compl,
    ← sdiff_eq_compl_inter] at h
  change MeasurePreserving (localTorusPositionLift b.side) _
    (cartesianCutVolume (localHalfOpenCube 0 b.side.val \ sharpCube A)) at h
  rw [restrict_halfOpenExterior_eq_terminalExterior b A] at h
  exact h

private theorem cutOutsideMeasure_eq_pi (S : Finset (Fin b.particles)) :
    cutOutsideMeasure b S (sharpCube A) = Measure.pi fun _ : {i : Fin b.particles // i ∉ S} ↦
      (volume : Measure (Torus b.side)).restrict (localTorusPositionLift b.side ⁻¹' sharpCube A)ᶜ := by
  exact Measure.restrict_pi_pi _ _

private abbrev cutExteriorRank (S : Finset (Fin b.particles)) : ℕ :=
  Fintype.card {i : Fin b.particles // i ∉ S}

private def insideIndex (S : Finset (Fin b.particles)) : S ≃ Fin S.card :=
  (Fintype.equivFin S).trans (finCongr (Fintype.card_coe S))

private def exteriorIndex (S : Finset (Fin b.particles)) :
    {i : Fin b.particles // i ∉ S} ≃ Fin (cutExteriorRank b S) := Fintype.equivFin _

private theorem measurePreserving_exponentialBranchInside (S : Finset (Fin b.particles)) :
    MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : Fin S.card ↦ Fin 3 → ℝ) (insideIndex b S))
      (cutInsideMeasure b S (sharpCube A))
      (Measure.pi fun _ : Fin S.card ↦ cartesianCutVolume (cartesianTerminalCube A.val)) := by
  rw [cutInsideMeasure_eq_pi]
  simp_rw [← cartesianCutVolume_halfOpen_eq_terminal A.val]
  exact measurePreserving_piCongrLeft (fun _ : Fin S.card ↦ cartesianCutVolume (sharpCube A))
    (insideIndex b S)

private theorem measurePreserving_exponentialBranchOutside (S : Finset (Fin b.particles)) :
    MeasurePreserving (fun y : LocalCubeOutside b S ↦ fun i : Fin (cutExteriorRank b S) ↦
      localTorusPositionLift b.side (y ((exteriorIndex b S).symm i)))
      (cutOutsideMeasure b S (sharpCube A))
      (Measure.pi fun _ : Fin (cutExteriorRank b S) ↦ cartesianCutVolume (exteriorCube b A)) := by
  rw [cutOutsideMeasure_eq_pi b A]
  have h1 := measurePreserving_pi _ _ (fun _ : {i : Fin b.particles // i ∉ S} ↦
    measurePreserving_outsideLift b A)
  have h2 := measurePreserving_piCongrLeft
    (fun _ : Fin (cutExteriorRank b S) ↦ cartesianCutVolume (exteriorCube b A)) (exteriorIndex b S)
  convert h2.comp h1 using 1
  funext y i
  simp [Function.comp_apply, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]

private def exponentialBranchInside (S : Finset (Fin b.particles))
    (u : CartesianCutOrbital (cartesianTerminalCube A.val)) :
    Lp ℂ 2 (cutInsideMeasure b S (sharpCube A)) :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (measurePreserving_exponentialBranchInside b A S)
    ((cartesianFockExponential (cartesianTerminalCube A.val) u).val S.card)

private def exponentialBranchOutside (S : Finset (Fin b.particles))
    (u : CartesianCutOrbital (exteriorCube b A)) : Lp ℂ 2 (cutOutsideMeasure b S (sharpCube A)) :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (measurePreserving_exponentialBranchOutside b A S)
    ((cartesianFockExponential (exteriorCube b A) u).val (cutExteriorRank b S))

private theorem exponentialBranchInside_ae (S : Finset (Fin b.particles))
    (u : CartesianCutOrbital (cartesianTerminalCube A.val)) :
    exponentialBranchInside b A S u =ᵐ[cutInsideMeasure b S (sharpCube A)]
      fun x ↦ (∏ i : S, u (x i)) / (Real.sqrt (S.card.factorial : ℝ) : ℂ) := by
  let h := measurePreserving_exponentialBranchInside b A S
  filter_upwards [Lp.coeFn_compMeasurePreserving ((cartesianFockExponential _ u).val S.card) h,
    h.quasiMeasurePreserving.ae (cartesianFockExponential_sector_ae _ u S.card)] with x hU hX
  change exponentialBranchInside b A S u x = _ at hU
  rw [hU, Function.comp_apply, hX]
  congr 1
  exact Fintype.prod_equiv (insideIndex b S).symm _ _ (fun _ ↦ by
    simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply])

private theorem exponentialBranchOutside_ae (S : Finset (Fin b.particles))
    (u : CartesianCutOrbital (exteriorCube b A)) :
    exponentialBranchOutside b A S u =ᵐ[cutOutsideMeasure b S (sharpCube A)]
      fun x ↦ (∏ i : {i : Fin b.particles // i ∉ S}, u (localTorusPositionLift b.side (x i))) /
        (Real.sqrt ((cutExteriorRank b S).factorial : ℝ) : ℂ) := by
  let h := measurePreserving_exponentialBranchOutside b A S
  filter_upwards [Lp.coeFn_compMeasurePreserving ((cartesianFockExponential _ u).val (cutExteriorRank b S)) h,
    h.quasiMeasurePreserving.ae (cartesianFockExponential_sector_ae _ u (cutExteriorRank b S))]
    with x hU hX
  change exponentialBranchOutside b A S u x = _ at hU
  rw [hU, Function.comp_apply, hX]
  congr 1
  exact Fintype.prod_equiv (exteriorIndex b S).symm _ _ (fun _ ↦ rfl)

/-- The exterior cardinality for the labelled cut branch. -/
theorem cutExteriorRank_eq (S : Finset (Fin b.particles)) :
    cutExteriorRank b S = b.particles - S.card := by
  rw [cutExteriorRank, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]

private def binomialSectorCoefficient (S : Finset (Fin b.particles)) : ℂ :=
  ((Real.sqrt (S.card.factorial : ℝ) : ℂ) *
    (Real.sqrt ((cutExteriorRank b S).factorial : ℝ) : ℂ)) /
    (Real.sqrt (b.particles.factorial : ℝ) : ℂ)

include hAL in
/-- The labelled canonical restriction of a pure symmetric tensor is the
product of the two normalized exponential sectors with its binomial factor. -/
theorem localCubeCutRestrict_exponentialBranch (S : Finset (Fin b.particles))
    (u : CartesianCutOrbital (cartesianTerminalCube b.side.val)) :
    let I := cartesianOrbitalRestrict (cartesianTerminalCube_subset_of_le hAL)
    let O := cartesianOrbitalRestrict (show exteriorCube b A ⊆ _ from sdiff_subset)
    let v := cartesianTorusSectorEquiv b.side b.particles
      ((cartesianFockExponential (cartesianTerminalCube b.side.val) u).val b.particles)
    localCubeCutRestrict b S (measurableSet_localHalfOpenCube 0 A.val)
      (localHalfOpenCube_subset_of_le hAL) v =
      binomialSectorCoefficient b S • cutProductL2 (exponentialBranchInside b A S (I u))
        (exponentialBranchOutside b A S (O u)) := by
  intro I O v
  let μ := cutInsideMeasure b S (sharpCube A)
  let ν := cutOutsideMeasure b S (sharpCube A)
  let hQ := measurableSet_localHalfOpenCube (0 : Fin 3 → ℝ) A.val
  let hSub := localHalfOpenCube_subset_of_le hAL
  let uI := exponentialBranchInside b A S (I u)
  let uO := exponentialBranchOutside b A S (O u)
  have hInside : ∀ᵐ x ∂μ, ∀ i : S, I u (x i) = u (x i) := by
    change ∀ᵐ x ∂cutInsideMeasure b S (sharpCube A), _
    rw [cutInsideMeasure_eq_pi]
    change ∀ᵐ x ∂Measure.pi fun _ : S ↦ cartesianCutVolume (sharpCube A), _
    simp_rw [cartesianCutVolume_halfOpen_eq_terminal A.val]
    exact ae_all_iff.mpr fun i ↦ (Measure.quasiMeasurePreserving_eval
      (fun _ : S ↦ cartesianCutVolume (cartesianTerminalCube A.val)) i).ae
      (cartesianOrbitalRestrict_ae (cartesianTerminalCube_subset_of_le hAL) u)
  have hOutside : ∀ᵐ y ∂ν, ∀ i : {i : Fin b.particles // i ∉ S},
      O u (localTorusPositionLift b.side (y i)) = u (localTorusPositionLift b.side (y i)) := by
    change ∀ᵐ y ∂cutOutsideMeasure b S (sharpCube A), _
    rw [cutOutsideMeasure_eq_pi b A]
    exact ae_all_iff.mpr fun i ↦ (Measure.quasiMeasurePreserving_eval
      (fun _ : {i : Fin b.particles // i ∉ S} ↦ (volume : Measure (Torus b.side)).restrict
        (localTorusPositionLift b.side ⁻¹' sharpCube A)ᶜ) i).ae
      ((measurePreserving_outsideLift b A).quasiMeasurePreserving.ae
        (cartesianOrbitalRestrict_ae (show exteriorCube b A ⊆ _ from sdiff_subset) u))
  have hBranch : ∀ᵐ p ∂μ.prod ν, v (localCubeCutJoin b S p) =
      (∏ i, u (localTorusPositionLift b.side (localCubeCutJoin b S p i))) /
        (Real.sqrt (b.particles.factorial : ℝ) : ℂ) :=
    (measurePreserving_localCubeCutJoin b S hQ hSub).quasiMeasurePreserving.ae
      (ae_restrict_of_ae (cartesianTorusSectorEquiv_exponential_ae b.side u b.particles))
  have hPoints : ∀ᵐ x ∂μ, x ∈ localCubeInsideSet b S (sharpCube A) :=
    ae_restrict_mem (MeasurableSet.univ_pi fun _ ↦ hQ)
  apply Lp.ext
  filter_upwards [ae_localCubeCutRestrict b S hQ hSub v, hBranch,
    (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := ν)).ae (exponentialBranchInside_ae b A S (I u)),
    (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := ν)).ae (exponentialBranchOutside_ae b A S (O u)),
    (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := ν)).ae hInside,
    (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := ν)).ae hOutside,
    (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := ν)).ae hPoints,
    cutProductL2_ae uI uO, Lp.coeFn_smul (binomialSectorCoefficient b S) (cutProductL2 uI uO)]
    with p hW hB hI hO hRi hRo hp hP hC
  change localCubeCutRestrict b S hQ hSub v p = _ at hW
  change _ = v (localCubeCutJoin b S p) at hW
  change uI p.1 = _ at hI
  change uO p.2 = _ at hO
  change (binomialSectorCoefficient b S • cutProductL2 uI uO) p = _ at hC
  change _ = uI p.1 * uO p.2 at hP
  change (∀ i : S, I u (p.1 i) = u (p.1 i)) at hRi
  change (∀ i : {i : Fin b.particles // i ∉ S}, O u (localTorusPositionLift b.side (p.2 i)) =
    u (localTorusPositionLift b.side (p.2 i))) at hRo
  change localCubeCutRestrict b S hQ hSub v p =
    (binomialSectorCoefficient b S • cutProductL2 uI uO) p
  rw [hW, hB, hC, Pi.smul_apply, hP, hI, hO]
  simp_rw [hRi, hRo]
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun i : Fin b.particles ↦ i ∈ S)]
  have h₁ (i : S) : localTorusPositionLift b.side (localCubeCutJoin b S p i) = p.1 i := by
    rw [localCubeCutJoin_apply, dite_eq_left i.property]
    exact localTorusPositionLift_project_of_mem b.side (p.1 i) (hSub (mem_univ_pi.mp hp i))
  have h₂ (i : {i : Fin b.particles // i ∉ S}) : localCubeCutJoin b S p i = p.2 i := by
    rw [localCubeCutJoin_apply, dite_eq_right i.property]
  simp_rw [h₁, h₂, smul_eq_mul]
  unfold binomialSectorCoefficient
  have hDf (n : ℕ) : (Real.sqrt (n.factorial : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by exact_mod_cast n.factorial_pos))
  field_simp [hDf]
  rw [@mul_comm ℂ]
  congr 1
  apply Finset.prod_congr
  · ext; simp
  · intro _ _; rfl

theorem cutInsideReindex_exponentialBranchInside (S : Finset (Fin b.particles))
    (u : CartesianCutOrbital (cartesianTerminalCube A.val)) :
    cutInsideReindex b S (sharpCube A) (exponentialBranchInside b A S u) =
      (cartesianHalfOpenExponential A u).val S.card := by
  let e := insideIndex b S
  let μ := cartesianCutVolume (sharpCube A)
  let ν := cartesianCutVolume (cartesianTerminalCube A.val)
  have hMeas : μ = ν := cartesianCutVolume_halfOpen_eq_terminal A.val
  have hIn := exponentialBranchInside_ae b A S u
  have hRe := ae_cutInsideReindex b S (exponentialBranchInside b A S u)
  have hComp : MeasurePreserving (fun x : Fin S.card → Fin 3 → ℝ ↦ x ∘ e)
      (Measure.pi fun _ : Fin S.card ↦ μ) (cutInsideMeasure b S (sharpCube A)) := by
    rw [cutInsideMeasure_eq_pi]
    convert measurePreserving_piCongrLeft (fun _ : S ↦ μ) e.symm using 1
    funext x i
    simp [Function.comp_apply, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
  have hB := cartesianHalfOpenSymmetricEquiv_symm_apply_sector_ae A.val
    (cartesianFockExponential (cartesianTerminalCube A.val) u) S.card
  have hF := cartesianFockExponential_sector_ae (cartesianTerminalCube A.val) u S.card
  change ∀ᵐ x ∂Measure.pi fun _ : Fin S.card ↦ ν, _ at hF
  rw [← hMeas] at hF
  apply Lp.ext
  filter_upwards [hRe, hComp.quasiMeasurePreserving.ae hIn, hB, hF] with x hx hNew hEq hU
  change cutInsideReindex b S (sharpCube A) (exponentialBranchInside b A S u) x =
    exponentialBranchInside b A S u (x ∘ e) at hx
  change exponentialBranchInside b A S u (x ∘ e) = _ at hNew
  rw [hx, hNew, hEq, hU]
  congr 1
  exact Fintype.prod_equiv e _ _ (fun _ ↦ rfl)

include hAL in
theorem cutBranchColumn_exponentialBranch
    {J : Finset (Fin b.particles) → Type*}
    (B : ∀ S, HilbertBasis (J S) ℂ (Lp ℂ 2 (cutOutsideMeasure b S (sharpCube A))))
    (S : Finset (Fin b.particles)) (j : J S)
    (u : CartesianCutOrbital (cartesianTerminalCube b.side.val)) :
    let I := cartesianOrbitalRestrict (cartesianTerminalCube_subset_of_le hAL)
    let O := cartesianOrbitalRestrict (show exteriorCube b A ⊆ _ from sdiff_subset)
    let v := cartesianTorusSectorEquiv b.side b.particles
      ((cartesianFockExponential (cartesianTerminalCube b.side.val) u).val b.particles)
    cutBranchColumn b (measurableSet_localHalfOpenCube 0 A.val)
      (localHalfOpenCube_subset_of_le hAL) B v S j =
      (binomialSectorCoefficient b S * ⟪B S j, exponentialBranchOutside b A S (O u)⟫_ℂ) •
        (cartesianHalfOpenExponential A (I u)).val S.card := by
  intro I O v
  let _ : IsFiniteMeasure (cutInsideMeasure b S (sharpCube A)) := inferInstance
  let _ : IsFiniteMeasure (cutOutsideMeasure b S (sharpCube A)) := inferInstance
  unfold cutBranchColumn
  rw [localCubeCutRestrict_exponentialBranch b A hAL S u]
  let uI := exponentialBranchInside b A S (I u)
  let uO := exponentialBranchOutside b A S (O u)
  let C := exchangeColumnCLM (ν := cutInsideMeasure b S (sharpCube A)) (B S j)
  change cutInsideReindex b S (sharpCube A)
    (C (binomialSectorCoefficient b S • cutProductL2 uI uO)) =
      (binomialSectorCoefficient b S * ⟪B S j, uO⟫_ℂ) •
        (cartesianHalfOpenExponential A (I u)).val S.card
  have hProd : C (cutProductL2 uI uO) = ⟪B S j, uO⟫_ℂ • uI := exchangeColumn_cutProduct _ _ _
  rw [C.map_smul, hProd, map_smul, map_smul, mul_smul]
  exact congrArg (fun y ↦ binomialSectorCoefficient b S • (⟪B S j, uO⟫_ℂ • y))
    (cutInsideReindex_exponentialBranchInside b A S (I u))

end
end BoseEinstein
