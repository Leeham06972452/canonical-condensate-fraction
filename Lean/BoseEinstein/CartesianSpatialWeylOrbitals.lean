import BoseEinstein.CartesianHalfOpenWeyl
import BoseEinstein.LocalEquilibriumPhysicalProbeCharacteristic
import BoseEinstein.PhysicalPeriodicWeylProbe

/-! # The supported periodic orbital and its spatial restrictions -/

namespace BoseEinstein

open Filter Function MeasureTheory Set
open scoped ENNReal InnerProductSpace
open private cartesianCutVolume from BoseEinstein.CanonicalTerminalCoherentProjection
open private physicalCartesianProbeFun memLp_physicalCartesianProbeFun from BoseEinstein.PhysicalPeriodicWeylProbe
open private centralCoordinate from BoseEinstein.TorusShellVolume
open private terminalProbe_zero_off_terminalCube from BoseEinstein.LocalEquilibriumPhysicalProbeCharacteristic

noncomputable section

private theorem memLp_cartesianOrbitalRestrict {Q R : Set (Fin 3 → ℝ)} (h : R ⊆ Q)
    (u : CartesianCutOrbital Q) : MemLp (u : (Fin 3 → ℝ) → ℂ) 2 (cartesianCutVolume R) :=
  (Lp.memLp u).mono_measure (Measure.restrict_mono h le_rfl)

/-- Restrict a Cartesian orbital to a spatial subset with its restricted
Lebesgue measure. -/
def cartesianOrbitalRestrict {Q R : Set (Fin 3 → ℝ)} (h : R ⊆ Q) :
    CartesianCutOrbital Q →ₗ[ℂ] CartesianCutOrbital R where
  toFun u := (memLp_cartesianOrbitalRestrict h u).toLp u
  map_add' u v := by
    apply Lp.ext
    have hs := (Measure.restrict_mono h (le_rfl : (volume : Measure (Fin 3 → ℝ)) ≤ volume))
    filter_upwards [(memLp_cartesianOrbitalRestrict h (u + v)).coeFn_toLp,
      (memLp_cartesianOrbitalRestrict h u).coeFn_toLp, (memLp_cartesianOrbitalRestrict h v).coeFn_toLp,
      (Lp.coeFn_add u v).filter_mono (Measure.ae_le_iff_absolutelyContinuous.mpr hs.absolutelyContinuous),
      Lp.coeFn_add ((memLp_cartesianOrbitalRestrict h u).toLp u)
        ((memLp_cartesianOrbitalRestrict h v).toLp v)] with a ha hu hv huv hp
    simp only [Pi.add_apply] at huv hp
    rw [hu, hv] at hp
    exact ha.trans (huv.trans hp.symm)
  map_smul' c u := by
    apply Lp.ext
    have hs := (Measure.restrict_mono h (le_rfl : (volume : Measure (Fin 3 → ℝ)) ≤ volume))
    filter_upwards [(memLp_cartesianOrbitalRestrict h (c • u)).coeFn_toLp,
      (memLp_cartesianOrbitalRestrict h u).coeFn_toLp,
      (Lp.coeFn_smul c u).filter_mono (Measure.ae_le_iff_absolutelyContinuous.mpr hs.absolutelyContinuous),
      Lp.coeFn_smul c ((memLp_cartesianOrbitalRestrict h u).toLp u)] with a ha hu hcu hp
    simp only [Pi.smul_apply] at hcu hp
    rw [hu] at hp
    exact ha.trans (hcu.trans hp.symm)

theorem cartesianOrbitalRestrict_ae {Q R : Set (Fin 3 → ℝ)} (h : R ⊆ Q) (u : CartesianCutOrbital Q) :
    cartesianOrbitalRestrict h u =ᵐ[cartesianCutVolume R] u :=
  (memLp_cartesianOrbitalRestrict h u).coeFn_toLp

private theorem inner_cartesianOrbitalRestrict {Q R : Set (Fin 3 → ℝ)} (h : R ⊆ Q)
    (u v : CartesianCutOrbital Q) :
    ⟪cartesianOrbitalRestrict h u, cartesianOrbitalRestrict h v⟫_ℂ =
      ∫ x in R, ⟪u x, v x⟫_ℂ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [cartesianOrbitalRestrict_ae h u, cartesianOrbitalRestrict_ae h v] with x hx hy
  rw [hx, hy]

/-- The local and exterior orbital restrictions split the physical inner
product exactly. -/
theorem inner_cartesianOrbitalRestrict_add {Q R : Set (Fin 3 → ℝ)}
    (hR : MeasurableSet R) (h : R ⊆ Q) (u v : CartesianCutOrbital Q) :
    ⟪u, v⟫_ℂ =
      ⟪cartesianOrbitalRestrict h u, cartesianOrbitalRestrict h v⟫_ℂ +
      ⟪cartesianOrbitalRestrict sdiff_subset u, cartesianOrbitalRestrict (show Q \ R ⊆ Q from sdiff_subset) v⟫_ℂ := by
  rw [L2.inner_def, inner_cartesianOrbitalRestrict, inner_cartesianOrbitalRestrict]
  let μ := cartesianCutVolume Q
  have hI : Integrable (fun x ↦ ⟪u x, v x⟫_ℂ) μ :=
    L2.integrable_inner u v
  have hSplit := (integral_add_measure (hI.mono_measure Measure.restrict_le_self)
    (hI.mono_measure Measure.restrict_le_self) :
    (∫ x, ⟪u x, v x⟫_ℂ ∂(μ.restrict R + μ.restrict Rᶜ)) = _)
  rw [Measure.restrict_add_restrict_compl hR, Measure.restrict_restrict_of_subset h,
    Measure.restrict_restrict hR.compl, ← sdiff_eq_compl_inter] at hSplit
  exact hSplit

theorem cartesianTerminalCube_subset_of_le {s t : ℝ} (h : s ≤ t) :
    cartesianTerminalCube s ⊆ cartesianTerminalCube t := by
  intro x hx
  exact mem_univ_pi.mpr fun j ↦ ⟨(mem_univ_pi.mp hx j).1, (mem_univ_pi.mp hx j).2.trans h⟩

private theorem centeredProbeFun_eq_on_terminalCube (L A : SideLength) (hAL : A.val < L.val / 2)
    {f : (Fin 3 → ℝ) → ℂ} (hLoc : Function.support f ⊆ terminalCubeInterior A)
    {x : Fin 3 → ℝ} (hx : x ∈ cartesianTerminalCube L.val) :
    physicalCartesianProbeFun L (terminalProbeSpatial f) x = f x := by
  let y := WithLp.ofLp (centeredPosition L (localTorusPositionProject L x))
  change f y = f x
  have hProj (j : Fin 3) : (y j : AddCircle L.val) = (x j : AddCircle L.val) :=
    centralCoordinate_projects L (localTorusPositionProject L x j)
  have hxSmall : f x ≠ 0 → y = x := by
    intro hfx
    funext j
    have hxj := mem_univ_pi.mp (hLoc hfx) j
    let e := AddCircle.equivIoc L.val (-L.val / 2)
    have hj : x j ∈ Ioc (-L.val / 2) (-L.val / 2 + L.val) := by
      exact ⟨by linarith [hxj.1, L.property], by linarith [hxj.2]⟩
    exact congrArg Subtype.val (e.apply_symm_apply ⟨x j, hj⟩)
  have hySmall : f y ≠ 0 → y = x := by
    intro hfy
    funext j
    have hyj := mem_univ_pi.mp (hLoc hfy) j
    let e := AddCircle.equivIoc L.val 0
    have hy' : y j ∈ Ioc 0 (0 + L.val) := by
      exact ⟨hyj.1, by linarith [hyj.2, L.property]⟩
    have hx' : x j ∈ Ioc 0 (0 + L.val) := by simpa using mem_univ_pi.mp hx j
    have h : (⟨y j, hy'⟩ : Ioc 0 (0 + L.val)) = ⟨x j, hx'⟩ := e.symm.injective (hProj j)
    exact congrArg Subtype.val h
  by_cases hfx : f x = 0
  · by_cases hfy : f y = 0
    · rw [hfx, hfy]
    · rw [hySmall hfy]
  · rw [hxSmall hfx]

/-- The actual physical periodic probe has the prescribed Cartesian
representative on the fundamental cube. -/
theorem physicalCartesianWeylProbe_ae_of_terminalInterior (L A : SideLength)
    (hAL : A.val < L.val / 2) {f : (Fin 3 → ℝ) → ℂ}
    (hLoc : Function.support f ⊆ terminalCubeInterior A)
    (hf : Measurable (terminalProbeSpatial f))
    (hf₂ : Integrable (fun x ↦ ‖terminalProbeSpatial f x‖ ^ 2)) :
    physicalCartesianWeylProbe L hf hf₂ =ᵐ[cartesianCutVolume (cartesianTerminalCube L.val)] f := by
  filter_upwards [(memLp_physicalCartesianProbeFun L hf hf₂).coeFn_toLp,
    ae_restrict_mem (measurableSet_cartesianTerminalCube L.val)] with x h1 h2
  exact h1.trans (centeredProbeFun_eq_on_terminalCube L A hAL hLoc h2)

/-- The periodic probe restricts to the original local orbital and
vanishes in the exterior orbital. -/
theorem physicalCartesianWeylProbe_spatialSplit (L A : SideLength)
    (hAL : A.val < L.val / 2) (u : CartesianCutOrbital (cartesianTerminalCube A.val))
    {f : (Fin 3 → ℝ) → ℂ}
    (hRep : (u : (Fin 3 → ℝ) → ℂ) =ᵐ[cartesianCutVolume (cartesianTerminalCube A.val)] f)
    (hLoc : Function.support f ⊆ terminalCubeInterior A)
    (hf : Measurable (terminalProbeSpatial f))
    (hf₂ : Integrable (fun x ↦ ‖terminalProbeSpatial f x‖ ^ 2)) :
    let h := cartesianTerminalCube_subset_of_le (show A.val ≤ L.val by linarith [L.property])
    let w := physicalCartesianWeylProbe L hf hf₂
    cartesianOrbitalRestrict h w = u ∧
      cartesianOrbitalRestrict (show cartesianTerminalCube L.val \ cartesianTerminalCube A.val ⊆
        cartesianTerminalCube L.val from sdiff_subset) w = 0 := by
  intro h w
  have hW := physicalCartesianWeylProbe_ae_of_terminalInterior L A hAL hLoc hf hf₂
  refine ⟨Lp.ext ((cartesianOrbitalRestrict_ae h w).trans ((hW.filter_mono
    (Measure.restrict_mono h le_rfl).absolutelyContinuous.ae_le).trans hRep.symm)), Lp.ext ?_⟩
  have h0 (a : Fin 3 → ℝ) (ha : a ∉ cartesianTerminalCube A.val) : f a = 0 :=
    terminalProbe_zero_off_terminalCube A hLoc ha
  filter_upwards [cartesianOrbitalRestrict_ae (show cartesianTerminalCube L.val \ cartesianTerminalCube A.val ⊆
      cartesianTerminalCube L.val from sdiff_subset) w,
    hW.filter_mono (Measure.restrict_mono sdiff_subset le_rfl).absolutelyContinuous.ae_le,
    ae_restrict_mem ((measurableSet_cartesianTerminalCube L.val).diff (measurableSet_cartesianTerminalCube A.val)),
    Lp.coeFn_zero ℂ 2 (cartesianCutVolume (cartesianTerminalCube L.val \ cartesianTerminalCube A.val))]
    with x hx hw hX hZ
  exact hx.trans (hw.trans ((h0 x hX.2).trans hZ.symm))

end
end BoseEinstein
