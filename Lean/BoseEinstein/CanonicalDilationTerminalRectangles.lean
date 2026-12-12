import BoseEinstein.CanonicalDilationOpenKernel
import BoseEinstein.BelowCriticalTerminalKernel
import BoseEinstein.TrialUpperDensityDilation

/-! # Transport of terminal rectangles to the original physical torus -/

namespace BoseEinstein

open MeasureTheory Set
open scoped ENNReal Classical

open private terminalMeshCoordinate terminalBoundary torusTerminalInterval
  from BoseEinstein.CanonicalDeletionTerminalCube

noncomputable section

private theorem injective_canonicalDilationTorus (L s : SideLength) :
    Function.Injective (canonicalDilationTorus L s) := by
  intro x y h
  funext i
  have hi := congrFun h i
  have hDist := dist_canonicalDilationCircle L s (x i) (y i)
  change canonicalDilationCircle L s (x i) = canonicalDilationCircle L s (y i) at hi
  rw [hi, dist_self] at hDist
  exact dist_eq_zero.mp ((mul_eq_zero.mp hDist.symm).resolve_left s.property.ne')

theorem measurableEmbedding_canonicalDilationTorus (L s : SideLength) :
    MeasurableEmbedding (canonicalDilationTorus L s) :=
  (continuous_pi fun i ↦ (continuous_canonicalDilationCircle L s).comp (continuous_apply i)).measurableEmbedding
    (injective_canonicalDilationTorus L s)

private theorem terminalMeshCoordinate_canonicalDilationCircle (L s : SideLength) (x : AddCircle L.val) :
    terminalMeshCoordinate (canonicalDilationSide L s) (canonicalDilationCircle L s x) =
      s.val * terminalMeshCoordinate L x := by
  let L' := canonicalDilationSide L s
  let a := (AddCircle.equivIoc L.val 0) x
  let b : Ioc 0 (0 + L'.val) :=
    ⟨s.val * a.val, ⟨mul_pos s.property a.property.1,
      by simpa only [zero_add, L', canonicalDilationSide] using mul_le_mul_of_nonneg_left a.property.2 s.property.le⟩⟩
  have h : (AddCircle.equivIoc L'.val 0) (canonicalDilationCircle L s x) = b := by
    apply (AddCircle.equivIoc L'.val 0).symm.injective
    rw [Equiv.symm_apply_apply]
    change canonicalDilationCircle L s x = (s.val * a.val : ℝ)
    have hx : (a.val : AddCircle L.val) = x := (AddCircle.equivIoc L.val 0).symm_apply_apply x
    rw [← hx, canonicalDilationCircle_coe]
  exact congrArg Subtype.val h

private theorem terminalBoundary_canonicalDilationSide (L s : SideLength) {m : ℕ} (i : Fin m)
    (n : ℕ) (w : ℝ) (k : ℕ) :
    terminalBoundary (canonicalDilationSide L s) i n w k = s.val * terminalBoundary L i n w k := by
  unfold terminalBoundary torusTerminalCubeWidth torusMeshWidth canonicalDilationSide
  dsimp only
  ring

/-- The same site and subdivision indices specify the inverse image of
each terminal cube after physical dilation. -/
theorem preimage_torusTerminalCube_canonicalDilation (L s : SideLength) {m n : ℕ}
    (site : Fin 3 → Fin m) (w : ℝ) (sub : Fin 3 → Fin n) :
    canonicalDilationTorus L s ⁻¹' torusTerminalCube (canonicalDilationSide L s) site w sub =
      torusTerminalCube L site w sub := by
  ext x
  simp only [mem_preimage, torusTerminalCube, mem_univ_pi]
  refine forall_congr' fun i ↦ ?_
  change terminalMeshCoordinate (canonicalDilationSide L s) (canonicalDilationCircle L s (x i)) ∈
      Ioc (terminalBoundary (canonicalDilationSide L s) (site i) n w (sub i).val)
        (terminalBoundary (canonicalDilationSide L s) (site i) n w ((sub i).val + 1)) ↔
    terminalMeshCoordinate L (x i) ∈ Ioc (terminalBoundary L (site i) n w (sub i).val)
      (terminalBoundary L (site i) n w ((sub i).val + 1))
  simp only [terminalMeshCoordinate_canonicalDilationCircle, terminalBoundary_canonicalDilationSide, mem_Ioc,
    mul_lt_mul_iff_of_pos_left s.property, mul_le_mul_iff_of_pos_left s.property]

/-- The endpoint law integrates the dilated kernel over any measurable
rectangle with the same density factor as in the pointwise kernel identity. -/
theorem canonicalOpenCycleKernel_rectangle_canonicalDilation (b : Box) (v : Interaction)
    (T : Temperature) (s : SideLength) {U V : Set (Torus (canonicalDilationSide b.side s))}
    (hU : MeasurableSet U) (hV : MeasurableSet V) :
    let A := canonicalKineticDilationAmplitude s
    let T' : Temperature := ⟨A.val * T.val, mul_pos A.property T.property⟩
    let f := canonicalDilationTorus b.side s
    let μ := uniformInsertedRoot b.side
    let μ' := uniformInsertedRoot (canonicalDilationSide b.side s)
    (∫⁻ z in U ×ˢ V, canonicalOpenCycleKernel (canonicalDilationBox b s)
        (v.canonicalDilation s A) T' z.1 z.2 ∂μ'.prod μ') =
      (ENNReal.ofReal s.val⁻¹) ^ 3 *
        ∫⁻ z in (f ⁻¹' U) ×ˢ (f ⁻¹' V), canonicalOpenCycleKernel b v T z.1 z.2 ∂μ.prod μ := by
  intro A T' f μ μ'
  have hf : MeasurableEmbedding f := measurableEmbedding_canonicalDilationTorus b.side s
  have hμ : μ.map f = μ' := map_uniformInsertedRoot_canonicalDilation b.side s
  have hProd : (μ.prod μ).map (Prod.map f f) = μ'.prod μ' := by
    rw [← Measure.map_prod_map μ μ hf.measurable hf.measurable, hμ]
  rw [← hProd, Measure.restrict_map (hf.prodMap hf).measurable (hU.prod hV),
    Set.preimage_prod_map_prod, (hf.prodMap hf).lintegral_map]
  simp_rw [show ∀ z : Torus b.side × Torus b.side,
      canonicalOpenCycleKernel (canonicalDilationBox b s) (v.canonicalDilation s A) T'
        (Prod.map f f z).1 (Prod.map f f z).2 =
        (ENNReal.ofReal s.val⁻¹) ^ 3 * canonicalOpenCycleKernel b v T z.1 z.2 from
    fun z ↦ canonicalOpenCycleKernel_canonicalDilation b v T s z.1 z.2]
  exact lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)

/-- A terminal-cube bound at dilated density gives the corresponding
original physical rectangle bound, with the same mesh indices and trim. -/
theorem TerminalCubeKernelLowerBound.of_canonicalDilation {b : Box} {v : Interaction}
    {T : Temperature} (s : SideLength) {m n : ℕ} {w c : ℝ} :
    let A := canonicalKineticDilationAmplitude s
    let T' : Temperature := ⟨A.val * T.val, mul_pos A.property T.property⟩
    TerminalCubeKernelLowerBound (canonicalDilationBox b s) (v.canonicalDilation s A) T' m n w c →
      TerminalCubeKernelLowerBound b v T m n w (s.val ^ 3 * c) := by
  intro A T' h i j hij k l
  have hU := measurableSet_torusTerminalCube (canonicalDilationSide b.side s) i w k
  have hV := measurableSet_torusTerminalCube (canonicalDilationSide b.side s) j w l
  have hRect := canonicalOpenCycleKernel_rectangle_canonicalDilation b v T s hU hV
  have hRoot (i : Fin 3 → Fin m) (k : Fin 3 → Fin n) :
      uniformInsertedRoot (canonicalDilationSide b.side s)
          (torusTerminalCube (canonicalDilationSide b.side s) i w k) =
        uniformInsertedRoot b.side (torusTerminalCube b.side i w k) := by
    rw [← map_uniformInsertedRoot_canonicalDilation,
      Measure.map_apply (measurable_canonicalDilationTorus b.side s)
        (measurableSet_torusTerminalCube _ _ _ _), preimage_torusTerminalCube_canonicalDilation]
  dsimp only at hRect
  rw [preimage_torusTerminalCube_canonicalDilation, preimage_torusTerminalCube_canonicalDilation] at hRect
  have hc := h i j hij k l
  dsimp only [canonicalDilationBox] at hc
  rw [hRect, hRoot, hRoot] at hc
  have hScale₀ : (ENNReal.ofReal s.val⁻¹) ^ 3 ≠ 0 :=
    pow_ne_zero _ (ENNReal.ofReal_ne_zero_iff.mpr (inv_pos.2 s.property))
  have hScaleTop : (ENNReal.ofReal s.val⁻¹) ^ 3 ≠ ∞ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hScale : (ENNReal.ofReal s.val⁻¹) ^ 3 * ENNReal.ofReal (s.val ^ 3) = 1 := by
    rw [ENNReal.ofReal_pow s.property.le, ENNReal.ofReal_inv_of_pos s.property,
      ← ENNReal.inv_pow, ENNReal.inv_mul_cancel
      (pow_ne_zero _ (ENNReal.ofReal_ne_zero_iff.mpr s.property))
      (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
  apply (ENNReal.mul_le_mul_iff_right hScale₀ hScaleTop).mp
  rw [ENNReal.ofReal_mul (pow_nonneg s.property.le _), ← mul_assoc,
    ← mul_assoc ((ENNReal.ofReal s.val⁻¹) ^ 3) (ENNReal.ofReal (s.val ^ 3)), hScale, one_mul]
  exact hc

/-- Density-one terminal rectangle coefficients become physical density
coefficients after multiplication by the prescribed thermodynamic density. -/
theorem TerminalCubeKernelLowerBound.of_densityDilation {b : Box} {v : Interaction}
    {T : Temperature} {ρ : ℝ} (hρ : 0 < ρ) {m n : ℕ} {w c : ℝ}
    (h : TerminalCubeKernelLowerBound (scaledBox hρ b) (v.densityDilation hρ)
      (densityDilationTemperature hρ T) m n w c) :
    TerminalCubeKernelLowerBound b v T m n w (ρ * c) := by
  have hT : densityDilationTemperature hρ T =
      ⟨(canonicalKineticDilationAmplitude (densityDilationScale hρ)).val * T.val,
        mul_pos (canonicalKineticDilationAmplitude (densityDilationScale hρ)).property T.property⟩ :=
    Subtype.ext (densityDilationTemperature_val hρ T)
  rw [← canonicalDilationBox_density b hρ, hT] at h
  have hPhysical := TerminalCubeKernelLowerBound.of_canonicalDilation (densityDilationScale hρ) h
  have hScale : (densityDilationScale hρ).val ^ 3 = ρ := by
    change (densityLength ρ)⁻¹ ^ 3 = ρ
    rw [inv_pow, densityLength_cube hρ, inv_inv]
  rwa [hScale] at hPhysical

end
end BoseEinstein
