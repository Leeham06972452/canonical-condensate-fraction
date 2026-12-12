import BoseEinstein.SharpScatteringCutRow
import BoseEinstein.SharpScatteringSpectatorTrace
import BoseEinstein.LocalStateTranslationMeasure

/-! # Bath measure transport on an annular scattering cut -/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped Classical ComplexConjugate ENNReal NNReal
open private cutInsideMeasure_eq_pi from BoseEinstein.CanonicalTerminalOccupationProjection

noncomputable section

variable {b : Box} {S : Finset (Fin b.particles)}

section Measures

variable {l : ℝ} (i : S)

/-- The root measure in the Cartesian cut. -/
abbrev annularCutRootMeasure (l : ℝ) : Measure (Fin 3 → ℝ) :=
  volume.restrict (annularScatteringCutCube l)

/-- The product measure on the labels other than the designated root. -/
abbrev annularCutCoordinateBathMeasure {X β : Type*} [MeasurableSpace X] [Fintype β]
    (μ : Measure X) (i : β) : Measure ({k : β // k ≠ i} → X) :=
  shellConfigurationMeasure μ {k : β // k ≠ i}

/-- The product bath law on a fixed labelled cut. -/
def annularCutBathMeasure (l : ℝ) (i : S) :
    Measure (({k : S // k ≠ i} → Fin 3 → ℝ) × LocalCubeOutside b S) :=
  (annularCutCoordinateBathMeasure (annularCutRootMeasure l) i).prod
    ((volume : Measure (LocalCubeOutside b S)).restrict (localCubeOutsideSet b S (annularScatteringCutCube l)))

instance annularCutBathMeasure_isFiniteMeasure : IsFiniteMeasure (annularCutBathMeasure l i) := by
  unfold annularCutBathMeasure
  infer_instance

theorem measurePreserving_merge_annularCutInside :
    MeasurePreserving (fun p : (Fin 3 → ℝ) × (({k : S // k ≠ i} → Fin 3 → ℝ) × LocalCubeOutside b S) ↦
      ((splitShellConfiguration i).symm (p.1, p.2.1), p.2.2))
      ((annularCutRootMeasure l).prod (annularCutBathMeasure l i))
      (localCubeCutMeasure b S (annularScatteringCutCube l)) := by
  let μ := annularCutRootMeasure l
  let ν := annularCutCoordinateBathMeasure μ i
  let τ := (volume : Measure (LocalCubeOutside b S)).restrict (localCubeOutsideSet b S (annularScatteringCutCube l))
  have hInside : (volume : Measure (LocalCubeInside b S)).restrict (localCubeInsideSet b S (annularScatteringCutCube l)) =
      shellConfigurationMeasure μ S := by
    change (Measure.pi (fun _ : S ↦ (volume : Measure (Fin 3 → ℝ)))).restrict (localCubeInsideSet b S _) = _
    rw [localCubeInsideSet, Measure.restrict_pi_pi]
  have hSplit := (measurePreserving_splitShellConfiguration μ i).symm (splitShellConfiguration i)
  have hAssoc := (measurePreserving_prodAssoc μ ν τ).symm MeasurableEquiv.prodAssoc
  unfold localCubeCutMeasure
  rw [hInside]
  exact (hSplit.prod (MeasurePreserving.id τ)).comp hAssoc

theorem measurePreserving_merge_annularCutBathJoin (hL : 1 + 6 * l ≤ b.side.val) :
    MeasurePreserving (fun p : (Fin 3 → ℝ) × (({k : S // k ≠ i} → Fin 3 → ℝ) × LocalCubeOutside b S) ↦
      (splitShellConfiguration i.val).symm
        (localTorusPositionProject b.side p.1, annularCutBathJoin i p.2.1 p.2.2))
      ((annularCutRootMeasure l).prod (annularCutBathMeasure l i))
      ((volume : Measure (Configuration b)).restrict (localCubeTorusCut b S (annularScatteringCutCube l))) := by
  have h := (measurePreserving_localCubeCutJoin b S (measurableSet_localHalfOpenCube _ _)
    (annularScatteringCutCube_subset_fundamental b.side hL)).comp
      (measurePreserving_merge_annularCutInside (l := l) i)
  convert h using 1
  · funext p
    exact merge_annularCutBathJoin i p.2.1 p.2.2 p.1
  · rfl

theorem measurable_annularCutBathJoin :
    Measurable (fun p : ({k : S // k ≠ i} → Fin 3 → ℝ) × LocalCubeOutside b S ↦
      annularCutBathJoin i p.1 p.2) := by
  apply measurable_pi_iff.mpr
  intro k
  by_cases h : k.val ∈ S
  · simp only [annularCutBathJoin, dite_eq_left h]
    exact (continuous_localTorusPositionProject b.side).measurable.comp
      ((measurable_pi_apply _).comp measurable_fst)
  · simp only [annularCutBathJoin, dite_eq_right h]
    exact (measurable_pi_apply _).comp measurable_snd

theorem quasiMeasurePreserving_annularCutBathJoin (hl : 0 < l) (hL : 1 + 6 * l ≤ b.side.val) :
    Measure.QuasiMeasurePreserving (fun p : ({k : S // k ≠ i} → Fin 3 → ℝ) × LocalCubeOutside b S ↦
      annularCutBathJoin i p.1 p.2) (annularCutBathMeasure l i)
      (annularCutCoordinateBathMeasure (volume : Measure (Torus b.side)) i.val) := by
  let μ := annularCutRootMeasure l
  let ν := annularCutBathMeasure l i
  let η := annularCutCoordinateBathMeasure (volume : Measure (Torus b.side)) i.val
  let F := fun p : ({k : S // k ≠ i} → Fin 3 → ℝ) × LocalCubeOutside b S ↦ annularCutBathJoin i p.1 p.2
  have hμ : 0 < μ univ := by
    rw [show μ = (volume : Measure (Fin 3 → ℝ)).restrict (localClosedCube 0 (1 + 6 * l)) from
      restrict_localHalfOpenCube_eq 0 _, Measure.restrict_apply_univ,
      volume_localClosedCube _ (by linarith : 0 ≤ 1 + 6 * l)]
    exact ENNReal.ofReal_pos.mpr (pow_pos (by linarith) _)
  let : NeBot (ae μ) := ae_neBot.mpr (by
    intro hZero
    simp [hZero] at hμ)
  let : IsFiniteMeasure ν := annularCutBathMeasure_isFiniteMeasure i
  have hProject := (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure (Torus b.side))) (ν := η)).comp
    (measurePreserving_splitShellConfiguration (volume : Measure (Torus b.side)) i.val).quasiMeasurePreserving
  have hJoin := (measurePreserving_merge_annularCutBathJoin i hL).quasiMeasurePreserving
  refine ⟨measurable_annularCutBathJoin i, Measure.AbsolutelyContinuous.mk fun E hE hNull ↦ ?_⟩
  have hAvoid : ∀ᵐ Y ∂η, Y ∉ E := by simpa only [ae_iff, not_not, ofPred_mem_eq] using hNull
  have hOnProduct : ∀ᵐ p ∂μ.prod ν, F p.2 ∉ E := by
    filter_upwards [hJoin.ae (ae_restrict_of_ae (hProject.ae hAvoid))] with p hp
    simpa only [Function.comp_apply, MeasurableEquiv.apply_symm_apply, F] using hp
  have hBath : ∀ᵐ y ∂ν, F y ∉ E :=
    (ae_shellFibre hOnProduct).mono (fun _ h ↦ h.exists.choose_spec)
  rw [Measure.map_apply (measurable_annularCutBathJoin i) hE]
  change ν {a | F a ∈ E} = 0
  simpa only [ae_iff, not_not] using hBath

end Measures

section Operator

variable {l : ℝ} (i : S)

local notation "R" => annularScatteringCutCube l
local notation "P" => annularScatteringPartnerCube l
local notation "Pₜ" => localTorusPositionLift b.side ⁻¹' P
local notation "μ₀" => annularCutRootMeasure l
local notation "ν₀" => annularCutCoordinateBathMeasure μ₀ i
local notation "τ₀" => Measure.restrict (volume : Measure (LocalCubeOutside b S)) (localCubeOutsideSet b S R)

private theorem measurePreserving_merge_annularCutInsideProduct :
    MeasurePreserving (fun p : ((Fin 3 → ℝ) × ({k : S // k ≠ i} → Fin 3 → ℝ)) × LocalCubeOutside b S ↦
      ((splitShellConfiguration i).symm p.1, p.2))
      (Measure.prod (Measure.prod μ₀ ν₀) τ₀) (localCubeCutMeasure b S R) :=
  (measurePreserving_merge_annularCutInside (l := l) i).comp (measurePreserving_prodAssoc μ₀ ν₀ τ₀)

/-- The root split on the interior factor of the labelled cut. -/
theorem measurePreserving_split_annularCutInside :
    MeasurePreserving (splitShellConfiguration (X := Fin 3 → ℝ) i).symm
      (Measure.prod μ₀ ν₀) (cutInsideMeasure b S R) := by
  rw [cutInsideMeasure_eq_pi]
  exact (measurePreserving_splitShellConfiguration μ₀ i).symm (splitShellConfiguration i)

/-- The cut wave with its local root split off and the exterior spectator last. -/
def annularCutCartesianJointWave (hL : 1 + 6 * l ≤ b.side.val) (g : ConfigurationL2 b) :
    Lp ℂ 2 (Measure.prod (Measure.prod μ₀ ν₀) τ₀) :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (measurePreserving_merge_annularCutInsideProduct i)
    (localCubeCutRestrict b S (measurableSet_localHalfOpenCube _ _)
      (annularScatteringCutCube_subset_fundamental b.side hL) g)

theorem annularCutCartesianJointWave_ae (hL : 1 + 6 * l ≤ b.side.val) (g : ConfigurationL2 b) :
    annularCutCartesianJointWave i hL g =ᵐ[Measure.prod (Measure.prod μ₀ ν₀) τ₀]
      fun p ↦ g (localCubeCutJoin b S ((splitShellConfiguration i).symm p.1, p.2)) := by
  let hPres := measurePreserving_merge_annularCutInsideProduct (l := l) i
  let hSub := annularScatteringCutCube_subset_fundamental b.side hL
  let hSet := measurableSet_localHalfOpenCube 0 (1 + 6 * l)
  exact (Lp.coeFn_compMeasurePreserving (localCubeCutRestrict b S hSet hSub g) hPres).trans
    (hPres.quasiMeasurePreserving.ae (ae_localCubeCutRestrict b S hSet hSub g))

/-- Taking a spectator column of the split joint wave gives the split of the
same spectator column in the original local branch. -/
theorem localExchangeOutputColumn_annularCutCartesianJointWave
    (hL : 1 + 6 * l ≤ b.side.val) (g : ConfigurationL2 b) (v : Lp ℂ 2 τ₀) :
    localExchangeOutputColumn (annularCutCartesianJointWave i hL g) v =
      Lp.compMeasurePreservingₗᵢ ℂ (splitShellConfiguration i).symm
        (measurePreserving_split_annularCutInside (l := l) i)
        (localExchangeOutputColumn (μ := cutInsideMeasure b S R)
          (localCubeCutRestrict b S (measurableSet_localHalfOpenCube _ _)
            (annularScatteringCutCube_subset_fundamental b.side hL) g) v) :=
  localExchangeOutputColumn_compMeasurePreserving (measurePreserving_split_annularCutInside i)
    (localCubeCutRestrict b S (measurableSet_localHalfOpenCube _ _)
      (annularScatteringCutCube_subset_fundamental b.side hL) g) v

private theorem ae_annularCutCoordinateBathMeasure_mem {β : Type*} [Fintype β] (k : β) :
    ∀ᵐ Y ∂annularCutCoordinateBathMeasure μ₀ k, ∀ j, Y j ∈ R := by
  apply ae_all_iff.mpr
  intro j
  exact (Measure.quasiMeasurePreserving_eval (fun _ : {k' : β // k' ≠ k} ↦ μ₀) j).ae
    (ae_restrict_mem (measurableSet_localHalfOpenCube _ _))

variable (hl : 0 < l) (j : {k : S // k ≠ i})

local notation "Kₜ" => torusScatteringShellKernel b.side (sharpScatteringAnnulusDensity l)
local notation "Dₜ" => torusScatteringExclusion b.side l
local notation "Kₑ" => annularScatteringCartesianKernel l
local notation "Dₑ" => annularScatteringCartesianExclusion l
set_option quotPrecheck false in
local notation "B" => (sharpScatteringAnnulus_data hl).2.2.2.choose
set_option quotPrecheck false in
local notation "hB" => (sharpScatteringAnnulus_data hl).2.2.2.choose_spec
local notation "hPₑ" => measurableSet_localHalfOpenCube (fun _ ↦ 3 * l) 1
set_option quotPrecheck false in
local notation "hPₜ" => (measurePreserving_localTorusPositionLift b.side).measurable hPₑ
local notation "hKₜ" =>
  measurable_torusScatteringShellKernel b.side (measurable_sharpScatteringAnnulusDensity l)

/-- A single annular shell pair amplitude in the full torus Hilbert space. -/
def annularTorusPairOperator (r : Fin b.particles) (s : {k : Fin b.particles // k ≠ r}) :
    ConfigurationL2 b →L[ℂ]
      Lp ℂ 2 (annularCutCoordinateBathMeasure (volume : Measure (Torus b.side)) r) :=
  isolatedShellPairOperator volume Kₜ Pₜ Dₜ hKₜ hPₜ
    (measurableSet_torusScatteringExclusion b.side l) B
    (torusScatteringShellKernel_bound b.side (measurable_sharpScatteringAnnulusDensity l) hB)
    r s

/-- The torus pair corresponding to two local labels of a cut. -/
def annularCutTorusPairOperator :
    ConfigurationL2 b →L[ℂ]
      Lp ℂ 2 (annularCutCoordinateBathMeasure (volume : Measure (Torus b.side)) i.val) :=
  annularTorusPairOperator hl i.val (annularCutBathLabel i j)

/-- The annular shell pair operator in the local cut, acting as the identity on the spectator. -/
def annularCutCartesianJointPairOperator :
    Lp ℂ 2 (Measure.prod (Measure.prod μ₀ ν₀) τ₀) →L[ℂ] Lp ℂ 2 (annularCutBathMeasure l i) :=
  shellSpectatorOperator (μ := μ₀) (ν := ν₀) (τ := τ₀) (isolatedShellRow Kₑ P Dₑ j)
    (measurable_isolatedShellRow (measurable_annularScatteringCartesianKernel l) hPₑ
      (measurableSet_annularScatteringCartesianExclusion l) j) B
    (isolatedShellRow_bound (annularScatteringCartesianKernel_rowBound hl) P Dₑ j)

/-- On any fixed labelled branch the full torus pair amplitude pulls back
to the Cartesian shell pair operator with the exterior carried unchanged. -/
theorem annularCutTorusPairOperator_ae_cartesianJoint
    (hL : 1 + 6 * l ≤ b.side.val)
    (hChart : ∀ x ∈ R, ∀ y ∈ R, positionDisplacementNorm (x - y) < b.side.val / 2)
    (g : ConfigurationL2 b) :
    (fun p ↦ annularCutTorusPairOperator i hl j g (annularCutBathJoin i p.1 p.2))
      =ᵐ[annularCutBathMeasure l i]
      annularCutCartesianJointPairOperator i hl j (annularCutCartesianJointWave i hL g) := by
  let G := annularCutCartesianJointWave i hL g
  let Row := isolatedShellRow Kₑ P Dₑ j
  have hRow : Measurable Row := measurable_isolatedShellRow (measurable_annularScatteringCartesianKernel l)
    hPₑ (measurableSet_annularScatteringCartesianExclusion l) j
  have hTor := (quasiMeasurePreserving_annularCutBathJoin i hl hL).ae
    (isolatedShellPairOperator_ae volume Kₜ Pₜ Dₜ hKₜ hPₜ
      (measurableSet_torusScatteringExclusion b.side l) B
      (torusScatteringShellKernel_bound b.side (measurable_sharpScatteringAnnulusDensity l) hB)
      (annularCutBathLabel i j) g)
  have hCart := shellSpectatorOperator_ae Row hRow B
    (isolatedShellRow_bound (annularScatteringCartesianKernel_rowBound hl) P Dₑ j) G
  have hAssoc := (measurePreserving_prodAssoc μ₀ ν₀ τ₀).symm MeasurableEquiv.prodAssoc
  have hWave := ae_shellFibre (hAssoc.quasiMeasurePreserving.ae (annularCutCartesianJointWave_ae i hL g))
  have hY := (Measure.quasiMeasurePreserving_fst (μ := ν₀) (ν := τ₀)).ae
    (ae_annularCutCoordinateBathMeasure_mem (l := l) i)
  have hZ := (Measure.quasiMeasurePreserving_snd (μ := ν₀) (ν := τ₀)).ae
    (ae_restrict_mem (μ := (volume : Measure (LocalCubeOutside b S)))
      (MeasurableSet.univ_pi (fun _ ↦ (measurableSet_localHalfOpenCube 0 (1 + 6 * l)).preimage
        (measurePreserving_localTorusPositionLift b.side).measurable |>.compl)))
  filter_upwards [hTor, hCart, hWave, hY, hZ] with p hTorP hCartP hWaveP hYP hZP
  change annularCutTorusPairOperator i hl j g (annularCutBathJoin i p.1 p.2) =
    shellSpectatorOperator Row hRow B
      (isolatedShellRow_bound (annularScatteringCartesianKernel_rowBound hl) P Dₑ j) G p
  unfold annularCutTorusPairOperator annularTorusPairOperator
  rw [hTorP, hCartP,
    annularScatteringFibre_cutJoin hl hL hChart i j p.1 p.2 hYP hZP (Lp.stronglyMeasurable g).measurable]
  apply integral_congr_ae
  filter_upwards [hWaveP] with x hx
  exact congrArg (conj (Row (x, p.1)) * ·) hx.symm

end Operator

section RestrictedBath

variable {l : ℝ} (i : S)

/-- Positions of the remaining labels on the torus bath branch for `S`. -/
def annularCutTorusBathSet (l : ℝ) (i : S) : Set ({k : Fin b.particles // k ≠ i.val} → Torus b.side) :=
  {Y | ∀ k : {k : Fin b.particles // k ≠ i.val},
    localTorusPositionLift b.side (Y k) ∈ annularScatteringCutCube l ↔ k.val ∈ S}

theorem annularCutTorusBathSet_preimage :
    (splitShellConfiguration (X := Torus b.side) i.val).symm ⁻¹'
        localCubeTorusCut b S (annularScatteringCutCube l) =
      (localTorusPositionLift b.side ⁻¹' annularScatteringCutCube l) ×ˢ annularCutTorusBathSet l i := by
  ext p
  rw [mem_preimage, mem_localCubeTorusCut, mem_prod]
  constructor
  · intro hp
    refine ⟨?_, fun k ↦ ?_⟩
    · exact (by rw [← mergeShellConfiguration_root i.val p.1 p.2]; exact (hp i.val).mpr i.property)
    · rw [← mergeShellConfiguration_bath i.val p.1 p.2 k]
      exact hp k.val
  · rintro ⟨hp, hb⟩ k
    by_cases hk : k = i.val
    · subst k
      rw [mergeShellConfiguration_root]
      exact iff_of_true hp i.property
    · rw [show (splitShellConfiguration i.val).symm p k = p.2 ⟨k, hk⟩ from
        mergeShellConfiguration_bath i.val p.1 p.2 ⟨k, hk⟩]
      exact hb ⟨k, hk⟩

theorem measurableSet_annularCutTorusBathSet : MeasurableSet (annularCutTorusBathSet l i) := by
  have hQ : MeasurableSet (localTorusPositionLift b.side ⁻¹' annularScatteringCutCube l) :=
    (measurePreserving_localTorusPositionLift b.side).measurable
    (measurableSet_localHalfOpenCube 0 (1 + 6 * l))
  have he : annularCutTorusBathSet l i =
      ⋂ k : {k : Fin b.particles // k ≠ i.val},
        (fun Y ↦ Y k) ⁻¹' (if k.val ∈ S then
          localTorusPositionLift b.side ⁻¹' annularScatteringCutCube l
          else (localTorusPositionLift b.side ⁻¹' annularScatteringCutCube l)ᶜ) := by
    ext Y
    simp only [annularCutTorusBathSet, mem_ofPred_eq, mem_iInter, mem_preimage]
    apply forall_congr'
    intro k
    by_cases hk : k.val ∈ S <;> simp [hk]
  rw [he]
  apply MeasurableSet.iInter
  intro k
  by_cases hk : k.val ∈ S
  · simpa only [ite_eq_left hk] using hQ.preimage (measurable_pi_apply k)
  · simpa only [ite_eq_right hk] using hQ.compl.preimage (measurable_pi_apply k)

private theorem measurePreserving_annularCutRootProject (hL : 1 + 6 * l ≤ b.side.val) :
    MeasurePreserving (localTorusPositionProject b.side) (annularCutRootMeasure l)
      ((volume : Measure (Torus b.side)).restrict (localTorusPositionLift b.side ⁻¹' annularScatteringCutCube l)) := by
  have h := (measurePreserving_localTorusPositionLift b.side).restrict_preimage
    (measurableSet_localHalfOpenCube 0 (1 + 6 * l))
  change MeasurePreserving _ _
    ((volume : Measure (Fin 3 → ℝ)).restrict (localHalfOpenCube 0 b.side.val) |>.restrict (annularScatteringCutCube l)) at h
  rw [Measure.restrict_restrict_of_subset (annularScatteringCutCube_subset_fundamental b.side hL)] at h
  let hp := (continuous_localTorusPositionProject b.side).measurable
  refine ⟨hp, ?_⟩
  rw [show annularCutRootMeasure l = _ from h.map_eq.symm, Measure.map_map hp h.measurable,
    show localTorusPositionProject b.side ∘ localTorusPositionLift b.side = id from
      funext (localTorusPositionProject_lift b.side), Measure.map_id]
  rfl

/-- The bath chart transports the entire product measure onto the restricted torus branch. -/
theorem measurePreserving_annularCutBathJoin (hl : 0 < l) (hL : 1 + 6 * l ≤ b.side.val) :
    MeasurePreserving (fun p : ({k : S // k ≠ i} → Fin 3 → ℝ) × LocalCubeOutside b S ↦
      annularCutBathJoin i p.1 p.2) (annularCutBathMeasure l i)
      ((annularCutCoordinateBathMeasure (volume : Measure (Torus b.side)) i.val).restrict
        (annularCutTorusBathSet l i)) := by
  let μ := annularCutRootMeasure l
  let ν := annularCutBathMeasure l i
  let η := annularCutCoordinateBathMeasure (volume : Measure (Torus b.side)) i.val
  let μT := (volume : Measure (Torus b.side)).restrict (localTorusPositionLift b.side ⁻¹' annularScatteringCutCube l)
  let νT := η.restrict (annularCutTorusBathSet l i)
  let e := splitShellConfiguration (X := Torus b.side) i.val
  let F := fun p : ({k : S // k ≠ i} → Fin 3 → ℝ) × LocalCubeOutside b S ↦ annularCutBathJoin i p.1 p.2
  have hF : Measurable F := measurable_annularCutBathJoin i
  have hSet : MeasurableSet (localCubeTorusCut b S (annularScatteringCutCube l)) :=
    measurableSet_localCubeTorusCut b S (measurableSet_localHalfOpenCube 0 (1 + 6 * l))
  have hRestrict := ((measurePreserving_splitShellConfiguration (volume : Measure (Torus b.side)) i.val).symm
    e).restrict_preimage hSet
  rw [show e.symm ⁻¹' localCubeTorusCut b S (annularScatteringCutCube l) =
    (localTorusPositionLift b.side ⁻¹' annularScatteringCutCube l) ×ˢ annularCutTorusBathSet l i from
      annularCutTorusBathSet_preimage (l := l) i, ← Measure.prod_restrict] at hRestrict
  have hProd : MeasurePreserving (fun p ↦ (localTorusPositionProject b.side p.1, F p.2))
      (μ.prod ν) (μT.prod νT) := by
    have h := ((hRestrict.symm e.symm)).comp (measurePreserving_merge_annularCutBathJoin i hL)
    convert h using 1
    funext p
    change _ = e (e.symm _)
    rw [e.apply_symm_apply]
  have hMass := congrArg (fun m : Measure (Torus b.side) ↦ m univ)
    (measurePreserving_annularCutRootProject (b := b) (l := l) hL).map_eq
  rw [Measure.map_apply (continuous_localTorusPositionProject b.side).measurable MeasurableSet.univ,
    preimage_univ] at hMass
  have hPos : 0 < μ univ := by
    rw [show μ = (volume : Measure (Fin 3 → ℝ)).restrict (localClosedCube 0 (1 + 6 * l)) from
      restrict_localHalfOpenCube_eq 0 _, Measure.restrict_apply_univ,
      volume_localClosedCube _ (by linarith : 0 ≤ 1 + 6 * l)]
    exact ENNReal.ofReal_pos.mpr (pow_pos (by linarith) _)
  refine ⟨hF, ?_⟩
  ext E hE
  have hRect := congrArg (fun m : Measure (Torus b.side × _) ↦ m (univ ×ˢ E)) hProd.map_eq
  rw [Measure.map_apply hProd.measurable (MeasurableSet.univ.prod hE),
    show (fun p ↦ (localTorusPositionProject b.side p.1, F p.2)) ⁻¹' (univ ×ˢ E) =
      univ ×ˢ (F ⁻¹' E) by ext p; simp, Measure.prod_prod, Measure.prod_prod, ← hMass] at hRect
  rw [Measure.map_apply hF hE]
  exact (ENNReal.mul_left_inj hPos.ne' (measure_ne_top μ univ)).mp
    ((mul_comm _ _).trans (hRect.trans (mul_comm _ _)))

end RestrictedBath

section Partition

variable {l : ℝ}

theorem annularCutTorusPairOperator_setIntegral_norm_sq
    (i : S) (j : {k : S // k ≠ i}) (hl : 0 < l) (hL : 1 + 6 * l ≤ b.side.val)
    (hChart : ∀ x ∈ annularScatteringCutCube l, ∀ y ∈ annularScatteringCutCube l,
      positionDisplacementNorm (x - y) < b.side.val / 2) (g : ConfigurationL2 b) :
    (∫ Y in annularCutTorusBathSet l i, ‖annularCutTorusPairOperator i hl j g Y‖ ^ 2
        ∂annularCutCoordinateBathMeasure (volume : Measure (Torus b.side)) i.val) =
      ‖annularCutCartesianJointPairOperator i hl j (annularCutCartesianJointWave i hL g)‖ ^ 2 := by
  let h := measurePreserving_annularCutBathJoin i hl hL
  let f := fun Y ↦ ‖annularCutTorusPairOperator i hl j g Y‖ ^ 2
  have hf : Measurable f := (Lp.stronglyMeasurable _).measurable.norm.pow_const _
  rw [← integral_lp_norm_sq]
  change ∫ Y, f Y ∂_ = _
  rw [← h.map_eq, integral_map h.measurable.aemeasurable hf.aestronglyMeasurable]
  exact integral_congr_ae ((annularCutTorusPairOperator_ae_cartesianJoint i hl j hL hChart g).mono
    (fun _ he ↦ congrArg (fun v : ℂ ↦ ‖v‖ ^ (2 : ℕ)) he))

private def annularCutBathLabels (r : Fin b.particles)
    (Y : {k : Fin b.particles // k ≠ r} → Torus b.side) : Finset (Fin b.particles) :=
  insert r ((Finset.univ.filter (fun k : {k : Fin b.particles // k ≠ r} ↦
    localTorusPositionLift b.side (Y k) ∈ annularScatteringCutCube l)).image Subtype.val)

private theorem root_mem_annularCutBathLabels (r : Fin b.particles)
    (Y : {k : Fin b.particles // k ≠ r} → Torus b.side) : r ∈ annularCutBathLabels (l := l) r Y := by
  simp [annularCutBathLabels]

private theorem mem_annularCutBathLabels_iff (r : Fin b.particles)
    (Y : {k : Fin b.particles // k ≠ r} → Torus b.side) (k : {k : Fin b.particles // k ≠ r}) :
    k.val ∈ annularCutBathLabels (l := l) r Y ↔
      localTorusPositionLift b.side (Y k) ∈ annularScatteringCutCube l := by
  rw [annularCutBathLabels, Finset.mem_insert, or_iff_right k.property, Finset.mem_image]
  constructor
  · rintro ⟨u, hu, hEq⟩
    have he : u = k := Subtype.ext hEq
    subst u
    exact (Finset.mem_filter.mp hu).2
  · intro hk
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩, rfl⟩

private theorem mem_annularCutTorusBathSet_iff_labels (r : Fin b.particles)
    (Y : {k : Fin b.particles // k ≠ r} → Torus b.side) (h : r ∈ S) :
    Y ∈ annularCutTorusBathSet l ⟨r, h⟩ ↔ S = annularCutBathLabels (l := l) r Y := by
  constructor
  · intro hY
    ext k
    by_cases hk : k = r
    · subst k
      exact iff_of_true h (root_mem_annularCutBathLabels r Y)
    · exact (hY ⟨k, hk⟩).symm.trans (mem_annularCutBathLabels_iff r Y ⟨k, hk⟩).symm
  · intro he
    exact fun k ↦ (mem_annularCutBathLabels_iff r Y k).symm.trans
      (congrArg (fun T : Finset (Fin b.particles) ↦ k.val ∈ T) he).symm.to_iff

/-- The labelled bath events over all cuts containing the root partition the torus bath. -/
theorem sum_setIntegral_annularCutTorusBathSet (r : Fin b.particles)
    {f : ({k : Fin b.particles // k ≠ r} → Torus b.side) → ℝ}
    (hf : Integrable f (annularCutCoordinateBathMeasure (volume : Measure (Torus b.side)) r)) :
    (∑ S : Finset (Fin b.particles), if hr : r ∈ S then
      ∫ Y in annularCutTorusBathSet l (⟨r, hr⟩ : S), f Y
        ∂annularCutCoordinateBathMeasure (volume : Measure (Torus b.side)) r else 0) =
      ∫ Y, f Y ∂annularCutCoordinateBathMeasure (volume : Measure (Torus b.side)) r := by
  let η := annularCutCoordinateBathMeasure (volume : Measure (Torus b.side)) r
  let F (S : Finset (Fin b.particles)) : ({k : Fin b.particles // k ≠ r} → Torus b.side) → ℝ :=
    if hr : r ∈ S then (annularCutTorusBathSet l (⟨r, hr⟩ : S)).indicator f else 0
  have hInt (S : Finset (Fin b.particles)) : Integrable (F S) η := by
    by_cases hr : r ∈ S
    · dsimp only [F]
      rw [dite_eq_left hr]
      exact hf.indicator (measurableSet_annularCutTorusBathSet ⟨r, hr⟩)
    · dsimp only [F]
      rw [dite_eq_right hr]
      exact integrable_zero _ _ _
  calc
    _ = ∑ S : Finset (Fin b.particles), ∫ Y, F S Y ∂η := by
      apply Finset.sum_congr rfl
      intro S _
      by_cases hr : r ∈ S
      · dsimp only [F]
        rw [dite_eq_left hr, dite_eq_left hr, integral_indicator (measurableSet_annularCutTorusBathSet ⟨r, hr⟩)]
      · simp [F, hr]
    _ = ∫ Y, ∑ S : Finset (Fin b.particles), F S Y ∂η :=
      (integral_finsetSum _ (fun S _ ↦ hInt S)).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with Y
      rw [Finset.sum_eq_single (annularCutBathLabels (l := l) r Y)]
      · dsimp only [F]
        rw [dite_eq_left (root_mem_annularCutBathLabels r Y), indicator_of_mem
          ((mem_annularCutTorusBathSet_iff_labels r Y (root_mem_annularCutBathLabels r Y)).mpr rfl)]
      · intro S _ hne
        by_cases hr : r ∈ S
        · dsimp only [F]
          rw [dite_eq_left hr, indicator_of_notMem
            (fun hY ↦ hne ((mem_annularCutTorusBathSet_iff_labels r Y hr).mp hY))]
        · simp [F, hr]
      · simp

private theorem annularScatteringPartnerCube_subset_cut (hl : 0 < l) :
    annularScatteringPartnerCube l ⊆ annularScatteringCutCube l := by
  intro x hx k hk
  have h := hx k hk
  change 3 * l ≤ x k ∧ x k < 3 * l + 1 at h
  simpa only [mem_Ico, Pi.zero_apply, zero_add] using
    (show 0 ≤ x k ∧ x k < 1 + 6 * l from ⟨by linarith [h.1], by linarith [h.2]⟩)

private theorem annularTorusPairOperator_ae_zero_of_partner_exterior
    (hl : 0 < l) (r : Fin b.particles) (s : {k : Fin b.particles // k ≠ r})
    (hr : r ∈ S) (hs : s.val ∉ S) (g : ConfigurationL2 b) :
    annularTorusPairOperator hl r s g
      =ᵐ[(annularCutCoordinateBathMeasure (volume : Measure (Torus b.side)) r).restrict
        (annularCutTorusBathSet l (⟨r, hr⟩ : S))] 0 := by
  let Q := localTorusPositionLift b.side ⁻¹' annularScatteringPartnerCube l
  let K := torusScatteringShellKernel b.side (sharpScatteringAnnulusDensity l)
  let D := torusScatteringExclusion b.side l
  let B := (sharpScatteringAnnulus_data hl).2.2.2.choose
  have hQ : MeasurableSet Q := (measurePreserving_localTorusPositionLift b.side).measurable
    (measurableSet_localHalfOpenCube _ _)
  have hK : Measurable K := measurable_torusScatteringShellKernel b.side (measurable_sharpScatteringAnnulusDensity l)
  have hOp := isolatedShellPairOperator_ae volume K Q D hK hQ
    (measurableSet_torusScatteringExclusion b.side l) B
    (torusScatteringShellKernel_bound b.side (measurable_sharpScatteringAnnulusDensity l)
      (sharpScatteringAnnulus_data hl).2.2.2.choose_spec) s g
  filter_upwards [ae_restrict_of_ae hOp, ae_restrict_mem (measurableSet_annularCutTorusBathSet (l := l)
    (⟨r, hr⟩ : S))] with Y hY hYmem
  have hOut : Y s ∉ Q := fun hNear ↦ hs ((hYmem s).mp (annularScatteringPartnerCube_subset_cut hl hNear))
  have hIso : Y ∉ isolatedShellConfigurations Q D s := fun he ↦ hOut he.1
  calc
    annularTorusPairOperator hl r s g Y =
        shellFibreAmplitude (μ := volume) (isolatedShellRow K Q D s)
          (fun p ↦ g ((splitShellConfiguration r).symm p)) Y := hY
    _ = 0 := by
      simp only [shellFibreAmplitude, isolatedShellRow, ite_eq_right hIso, map_zero, zero_mul, integral_zero]

/-- A physical torus pair norm splits exactly over cuts containing both distinguished labels. -/
theorem annularTorusPairOperator_norm_sq_eq_sum_cut
    (hl : 0 < l) (hL : 1 + 6 * l ≤ b.side.val)
    (hChart : ∀ x ∈ annularScatteringCutCube l, ∀ y ∈ annularScatteringCutCube l,
      positionDisplacementNorm (x - y) < b.side.val / 2)
    (r : Fin b.particles) (s : {k : Fin b.particles // k ≠ r}) (g : ConfigurationL2 b) :
    ‖annularTorusPairOperator hl r s g‖ ^ 2 =
      ∑ S : Finset (Fin b.particles), if hr : r ∈ S then if hs : s.val ∈ S then
        ‖annularCutCartesianJointPairOperator (⟨r, hr⟩ : S) hl
          ⟨⟨s.val, hs⟩, fun he ↦ s.property (congrArg Subtype.val he)⟩
          (annularCutCartesianJointWave (⟨r, hr⟩ : S) hL g)‖ ^ 2 else 0 else 0 := by
  let A := annularTorusPairOperator hl r s g
  let η := annularCutCoordinateBathMeasure (volume : Measure (Torus b.side)) r
  have hInt : Integrable (fun Y ↦ ‖A Y‖ ^ 2) η :=
    (Lp.memLp A).integrable_norm_pow (by norm_num)
  change ‖A‖ ^ 2 = _
  rw [← integral_lp_norm_sq, ← sum_setIntegral_annularCutTorusBathSet (l := l) r hInt]
  apply Finset.sum_congr rfl
  intro S _
  by_cases hr : r ∈ S
  · rw [dite_eq_left hr, dite_eq_left hr]
    by_cases hs : s.val ∈ S
    · rw [dite_eq_left hs]
      let j : {k : S // k ≠ (⟨r, hr⟩ : S)} :=
        ⟨⟨s.val, hs⟩, fun he ↦ s.property (congrArg Subtype.val he)⟩
      have hLabel : annularCutBathLabel (⟨r, hr⟩ : S) j = s := Subtype.ext rfl
      simpa only [annularCutTorusPairOperator, hLabel, A, j] using
        annularCutTorusPairOperator_setIntegral_norm_sq (⟨r, hr⟩ : S) j hl hL hChart g
    · rw [dite_eq_right hs]
      calc
        _ = ∫ _Y, (0 : ℝ) ∂η.restrict (annularCutTorusBathSet l (⟨r, hr⟩ : S)) := by
          apply integral_congr_ae
          filter_upwards [annularTorusPairOperator_ae_zero_of_partner_exterior hl r s hr hs g] with Y hY
          change A Y = 0 at hY
          rw [hY, norm_zero]
          norm_num
        _ = _ := integral_zero _ _
  · rw [dite_eq_right hr, dite_eq_right hr]

end Partition

section SectorSum

variable {l : ℝ} (hl : 0 < l) (hL : 1 + 6 * l ≤ b.side.val) (g : ConfigurationL2 b)

private theorem sum_annularCutCartesianJointPairOperator_bath (r : S) :
    (∑ s : {k : Fin b.particles // k ≠ r.val}, if hs : s.val ∈ S then
      ‖annularCutCartesianJointPairOperator r hl
          ⟨⟨s.val, hs⟩, fun he ↦ s.property (congrArg Subtype.val he)⟩
          (annularCutCartesianJointWave r hL g)‖ ^ 2 else 0) =
      ∑ j : {k : S // k ≠ r},
        ‖annularCutCartesianJointPairOperator r hl j (annularCutCartesianJointWave r hL g)‖ ^ 2 := by
  let A : Finset {k : Fin b.particles // k ≠ r.val} := Finset.univ.filter (fun k ↦ k.val ∈ S)
  let e : A ≃ {k : S // k ≠ r} :=
    { toFun := fun s ↦
        ⟨⟨s.val.val, (Finset.mem_filter.mp s.property).2⟩,
          fun he ↦ s.val.property (congrArg Subtype.val he)⟩
      invFun := fun j ↦ ⟨annularCutBathLabel r j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.val.property⟩⟩
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl) }
  let F (j : {k : S // k ≠ r}) :=
    ‖annularCutCartesianJointPairOperator r hl j (annularCutCartesianJointWave r hL g)‖ ^ 2
  calc
    _ = ∑ s : A, F (e s) := by
      rw [Finset.univ_eq_attach, Finset.sum_attach_eq_sum_dite]
      apply Finset.sum_congr rfl
      intro s _
      by_cases hs : s.val ∈ S
      · have hA : s ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩
        rw [dite_eq_left hs, dite_eq_left hA]
        rfl
      · have hA : s ∉ A := fun h ↦ hs (Finset.mem_filter.mp h).2
        rw [dite_eq_right hs, dite_eq_right hA]
    _ = _ := Fintype.sum_equiv e _ _ (fun _ ↦ rfl)

private theorem sum_annularCutCartesianJointPairOperator_labels :
    (∑ r : Fin b.particles, ∑ s : {k : Fin b.particles // k ≠ r},
      if hr : r ∈ S then if hs : s.val ∈ S then
        ‖annularCutCartesianJointPairOperator (⟨r, hr⟩ : S) hl
          ⟨⟨s.val, hs⟩, fun he ↦ s.property (congrArg Subtype.val he)⟩
          (annularCutCartesianJointWave (⟨r, hr⟩ : S) hL g)‖ ^ 2 else 0 else 0) =
      ∑ i : S, ∑ j : {k : S // k ≠ i},
        ‖annularCutCartesianJointPairOperator i hl j (annularCutCartesianJointWave i hL g)‖ ^ 2 := by
  rw [Finset.univ_eq_attach, Finset.sum_attach_eq_sum_dite]
  apply Finset.sum_congr rfl
  intro r _
  by_cases hr : r ∈ S
  · simp only [dite_eq_left hr]
    exact sum_annularCutCartesianJointPairOperator_bath hl hL g (⟨r, hr⟩ : S)
  · simp only [dite_eq_right hr, Finset.sum_const_zero]

/-- The sum of physical torus pair norms is exactly the sum of all local labelled pair norms. -/
theorem sum_annularTorusPairOperator_norm_sq_eq_sum_cut
    (hChart : ∀ x ∈ annularScatteringCutCube l, ∀ y ∈ annularScatteringCutCube l,
      positionDisplacementNorm (x - y) < b.side.val / 2) :
    (∑ r : Fin b.particles, ∑ s : {k : Fin b.particles // k ≠ r}, ‖annularTorusPairOperator hl r s g‖ ^ 2) =
      ∑ S : Finset (Fin b.particles), ∑ i : S, ∑ j : {k : S // k ≠ i},
        ‖annularCutCartesianJointPairOperator i hl j (annularCutCartesianJointWave i hL g)‖ ^ 2 := by
  let F (r : Fin b.particles) (s : {k : Fin b.particles // k ≠ r})
      (S : Finset (Fin b.particles)) : ℝ :=
    if hr : r ∈ S then if hs : s.val ∈ S then
      ‖annularCutCartesianJointPairOperator (⟨r, hr⟩ : S) hl
        ⟨⟨s.val, hs⟩, fun he ↦ s.property (congrArg Subtype.val he)⟩
        (annularCutCartesianJointWave (⟨r, hr⟩ : S) hL g)‖ ^ 2 else 0 else 0
  calc
    _ = ∑ r : Fin b.particles, ∑ s : {k : Fin b.particles // k ≠ r}, ∑ S, F r s S := by
      refine Finset.sum_congr rfl (fun r _ ↦ Finset.sum_congr rfl (fun s _ ↦ ?_))
      exact annularTorusPairOperator_norm_sq_eq_sum_cut hl hL hChart r s g
    _ = ∑ r : Fin b.particles, ∑ S, ∑ s : {k : Fin b.particles // k ≠ r}, F r s S :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ S, ∑ r : Fin b.particles, ∑ s : {k : Fin b.particles // k ≠ r}, F r s S := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun _ _ ↦ sum_annularCutCartesianJointPairOperator_labels hl hL g

end SectorSum

end
end BoseEinstein
