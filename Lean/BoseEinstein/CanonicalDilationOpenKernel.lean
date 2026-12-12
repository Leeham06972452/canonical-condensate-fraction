import BoseEinstein.CanonicalDilationPartition
import BoseEinstein.ZeroModeSpatialKernel
import BoseEinstein.UniformRootContact

/-! # The physical open kernel under spatial dilation -/

namespace BoseEinstein

open MeasureTheory Set
open scoped ENNReal Classical

open private map_volume_canonicalDilationCircle map_volume_canonicalDilationConfiguration
  interactionKernel_canonicalDilation from BoseEinstein.CanonicalDilationPartition

noncomputable section

private theorem map_pi_eq_smul_pi {I X Y : Type*} [Fintype I] [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {f : X → Y} (hf : Measurable f) {c : ℝ≥0∞} (hc : c ≠ ∞) (hMap : μ.map f = c • ν) :
    (Measure.pi fun _ : I ↦ μ).map (fun u i ↦ f (u i)) = c ^ Fintype.card I • (Measure.pi fun _ : I ↦ ν) := by
  rw [Measure.pi_map_pi (fun _ ↦ hf.aemeasurable)]
  simp_rw [hMap]
  let _ : ∀ _ : I, IsFiniteMeasure (c • ν) :=
    fun _ ↦ ⟨ENNReal.mul_lt_top hc.lt_top (measure_lt_top ν univ)⟩
  apply Measure.pi_eq
  intro A hA
  rw [Measure.smul_apply, smul_eq_mul, Measure.pi_pi]
  simp only [Measure.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]

theorem measurable_canonicalDilationTorus (L s : SideLength) : Measurable (canonicalDilationTorus L s) :=
  measurable_pi_iff.mpr fun i ↦ (continuous_canonicalDilationCircle L s).measurable.comp (measurable_pi_apply i)

theorem map_volume_canonicalDilationTorus (L s : SideLength) :
    (volume : Measure (Torus L)).map (canonicalDilationTorus L s) =
      (ENNReal.ofReal s.val⁻¹) ^ 3 • (volume : Measure (Torus (canonicalDilationSide L s))) := by
  change (Measure.pi fun _ : Fin 3 ↦ (volume : Measure (AddCircle L.val))).map
    (fun u i ↦ canonicalDilationCircle L s (u i)) =
    (ENNReal.ofReal s.val⁻¹) ^ 3 • (Measure.pi fun _ : Fin 3 ↦
      (volume : Measure (AddCircle (canonicalDilationSide L s).val)))
  simpa only [Fintype.card_fin] using map_pi_eq_smul_pi (I := Fin 3) volume volume
    (continuous_canonicalDilationCircle L s).measurable ENNReal.ofReal_ne_top (map_volume_canonicalDilationCircle L s)

/-- Dilation of the unobserved bath positions while holding out one root. -/
def canonicalDilationBath (b : Box) (s : SideLength) (i : Fin b.particles) (z : BathConfiguration b i) :
    BathConfiguration (canonicalDilationBox b s) i := fun j ↦ canonicalDilationTorus b.side s (z j)

theorem measurable_canonicalDilationBath (b : Box) (s : SideLength) (i : Fin b.particles) :
    Measurable (canonicalDilationBath b s i) :=
  measurable_pi_iff.mpr fun j ↦ (measurable_canonicalDilationTorus b.side s).comp (measurable_pi_apply j)

theorem map_volume_canonicalDilationBath (b : Box) (s : SideLength) (i : Fin b.particles) :
    (volume : Measure (BathConfiguration b i)).map (canonicalDilationBath b s i) =
      ((ENNReal.ofReal s.val⁻¹) ^ 3) ^ (b.particles - 1) •
        (volume : Measure (BathConfiguration (canonicalDilationBox b s) i)) := by
  have hCard : Fintype.card {j : Fin b.particles // j ≠ i} = b.particles - 1 := by
    rw [Fintype.card_subtype_compl (fun j : Fin b.particles ↦ j = i), Fintype.card_fin]
    congr 1
  change (Measure.pi fun _ : {j : Fin b.particles // j ≠ i} ↦ (volume : Measure (Torus b.side))).map _ =
    ((ENNReal.ofReal s.val⁻¹) ^ 3) ^ (b.particles - 1) •
      (Measure.pi fun _ : {j : Fin b.particles // j ≠ i} ↦
        (volume : Measure (Torus (canonicalDilationSide b.side s))))
  rw [← hCard]
  exact map_pi_eq_smul_pi volume volume (measurable_canonicalDilationTorus b.side s)
    (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) (map_volume_canonicalDilationTorus b.side s)

private theorem canonicalDilation_mergeRoot (b : Box) (s : SideLength) (i : Fin b.particles)
    (x : Torus b.side) (z : BathConfiguration b i) :
    canonicalDilationConfiguration b s ((splitRootConfiguration b i).symm (x, z)) =
      (splitRootConfiguration (canonicalDilationBox b s) i).symm
        (canonicalDilationTorus b.side s x, canonicalDilationBath b s i z) := by
  funext j
  by_cases h : j = i
  · subst j
    simp only [canonicalDilationConfiguration, mergeRootConfiguration_root]
  · let k := (⟨j, h⟩ : {j : Fin b.particles // j ≠ i})
    change canonicalDilationTorus b.side s ((splitRootConfiguration b i).symm (x, z) k.val) =
      (splitRootConfiguration (canonicalDilationBox b s) i).symm
        (canonicalDilationTorus b.side s x, canonicalDilationBath b s i z) k.val
    rw [mergeRootConfiguration_bath, mergeRootConfiguration_bath]
    rfl

private theorem openRootPair_canonicalDilation (b : Box) (v : Interaction) (s : SideLength)
    {t : ℝ} (ht : 0 < t) (i : Fin b.particles) (σ : Equiv.Perm (Fin b.particles))
    (Z : Configuration b) (z : BathConfiguration b i) (x y : Torus b.side) :
    openRootPair (canonicalDilationBox b s) (v.canonicalDilation s (canonicalKineticDilationAmplitude s))
      (s.val ^ 2 * t) i σ (canonicalDilationConfiguration b s Z) (canonicalDilationBath b s i z)
      (canonicalDilationTorus b.side s x) (canonicalDilationTorus b.side s y) =
        (s.val⁻¹ ^ Fintype.card (Direction b)) ^ 2 * openRootPair b v t i σ Z z x y := by
  unfold openRootPair
  rw [← canonicalDilation_mergeRoot b s i, ← canonicalDilation_mergeRoot b s i]
  have hRelabel (z : Configuration b) :
      relabelConfiguration (canonicalDilationBox b s) σ (canonicalDilationConfiguration b s z) =
        canonicalDilationConfiguration b s (relabelConfiguration b σ z) := by
    funext j
    simp only [relabelConfiguration_apply, canonicalDilationConfiguration]
  rw [hRelabel]
  change interactionKernel _ _ _ (canonicalDilationEndpoints b s (Z, (splitRootConfiguration b i).symm (x, z))) *
    interactionKernel _ _ _ (canonicalDilationEndpoints b s
      (Z, relabelConfiguration b σ ((splitRootConfiguration b i).symm (y, z)))) = _
  rw [interactionKernel_canonicalDilation b v s ht, interactionKernel_canonicalDilation b v s ht]
  ring

set_option maxHeartbeats 900000 in
/-- A physical open-root density contributes exactly one inverse-volume
factor after dilation. The other volume factors cancel against the heat
kernels on the midpoint and all bath positions. -/
theorem openRootDensity_canonicalDilation (b : Box) (v : Interaction) (s : SideLength)
    {t : ℝ} (ht : 0 < t) (i : Fin b.particles) (σ : Equiv.Perm (Fin b.particles)) (x y : Torus b.side) :
    openRootDensity (canonicalDilationBox b s) (v.canonicalDilation s (canonicalKineticDilationAmplitude s))
      (s.val ^ 2 * t) i σ (canonicalDilationTorus b.side s x) (canonicalDilationTorus b.side s y) =
      (ENNReal.ofReal s.val⁻¹) ^ 3 * openRootDensity b v t i σ x y := by
  let B := canonicalDilationBox b s
  let v' := v.canonicalDilation s (canonicalKineticDilationAmplitude s)
  let κ := (ENNReal.ofReal s.val⁻¹) ^ 3
  let A := κ ^ b.particles
  let C := κ ^ (b.particles - 1)
  let W (p : Configuration B × BathConfiguration B i) := ENNReal.ofReal
    (openRootPair B v' (s.val ^ 2 * t) i σ p.1 p.2 (canonicalDilationTorus b.side s x) (canonicalDilationTorus b.side s y))
  let W₀ (p : Configuration b × BathConfiguration b i) := ENNReal.ofReal (openRootPair b v t i σ p.1 p.2 x y)
  let F := Prod.map (canonicalDilationConfiguration b s) (canonicalDilationBath b s i)
  let μ : Measure (Configuration b × BathConfiguration b i) := volume.prod volume
  let ν : Measure (Configuration B × BathConfiguration B i) := volume.prod volume
  have hW : Measurable W := ((measurable_openRootPair_endpointData B v' _ i σ).comp
    (measurable_id.prodMk (measurable_const : Measurable (fun _ : Configuration B × BathConfiguration B i ↦
      (canonicalDilationTorus b.side s x, canonicalDilationTorus b.side s y))))).ennreal_ofReal
  have hW₀ : Measurable W₀ := ((measurable_openRootPair_endpointData b v t i σ).comp
    (measurable_id.prodMk (measurable_const : Measurable (fun _ : Configuration b × BathConfiguration b i ↦
      (x, y))))).ennreal_ofReal
  have hCfg := (continuous_canonicalDilationConfiguration b s).measurable
  have hBath := measurable_canonicalDilationBath b s i
  have hDim : Fintype.card (Direction b) = 3 * b.particles := by simp [Direction, Nat.mul_comm]
  have hA : ENNReal.ofReal s.val⁻¹ ^ Fintype.card (Direction b) = A := by rw [hDim, pow_mul]
  have hMap : μ.map F = (A * C) • ν := by
    unfold μ ν F
    rw [← Measure.map_prod_map _ _ hCfg hBath, map_volume_canonicalDilationConfiguration,
      map_volume_canonicalDilationBath, hA, Measure.prod_smul_left, Measure.prod_smul_right, smul_smul]
  have hPoint (p : Configuration b × BathConfiguration b i) : W (F p) = A ^ 2 * W₀ p := by
    change ENNReal.ofReal (openRootPair B v' (s.val ^ 2 * t) i σ (canonicalDilationConfiguration b s p.1)
        (canonicalDilationBath b s i p.2) (canonicalDilationTorus b.side s x) (canonicalDilationTorus b.side s y)) = _
    rw [openRootPair_canonicalDilation b v s ht, ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow
      (pow_nonneg (inv_nonneg.mpr s.property.le) _), ENNReal.ofReal_pow (inv_nonneg.mpr s.property.le), hA]
  have hIntegral : (A * C) * (∫⁻ p, W p ∂ν) = A ^ 2 * ∫⁻ p, W₀ p ∂μ := by
    have hF : Measurable F := hCfg.prodMap hBath
    have h : (∫⁻ p, W p ∂μ.map F) = ∫⁻ p, W (F p) ∂μ := lintegral_map hW hF
    rw [hMap, lintegral_smul_measure, smul_eq_mul] at h
    simp_rw [hPoint] at h
    rw [lintegral_const_mul _ hW₀] at h
    exact h
  have hPower : C * κ = A := by
    have hN : b.particles - 1 + 1 = b.particles := by have hi := i.isLt; omega
    show κ ^ (b.particles - 1) * κ = κ ^ b.particles
    rw [← pow_succ, hN]
  have hκ : κ ≠ 0 := pow_ne_zero _ (ENNReal.ofReal_ne_zero_iff.mpr (inv_pos.2 s.property))
  have hκTop : κ ≠ ∞ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hFactor : A * C ≠ 0 := mul_ne_zero (pow_ne_zero _ hκ) (pow_ne_zero _ hκ)
  have hTop : A * C ≠ ∞ := ENNReal.mul_ne_top (ENNReal.pow_ne_top hκTop) (ENNReal.pow_ne_top hκTop)
  change (∫⁻ X : Configuration B, ∫⁻ Y : BathConfiguration B i, W (X, Y)) =
    κ * (∫⁻ X : Configuration b, ∫⁻ Y : BathConfiguration b i, W₀ (X, Y))
  rw [← lintegral_prod _ hW.aemeasurable, ← lintegral_prod _ hW₀.aemeasurable]
  apply (ENNReal.mul_right_inj hFactor hTop).mp
  change (A * C) * (∫⁻ p, W p ∂ν) = (A * C) * (κ * ∫⁻ p, W₀ p ∂μ)
  rw [hIntegral, pow_two, ← mul_assoc (A * C), mul_assoc A C, hPower]

/-- The normalized physical open kernel transforms as a one-particle
spatial density. -/
theorem canonicalOpenCycleKernel_canonicalDilation (b : Box) (v : Interaction) (T : Temperature)
    (s : SideLength) (x y : Torus b.side) :
    let A := canonicalKineticDilationAmplitude s
    let T' : Temperature := ⟨A.val * T.val, mul_pos A.property T.property⟩
    canonicalOpenCycleKernel (canonicalDilationBox b s) (v.canonicalDilation s A) T'
      (canonicalDilationTorus b.side s x) (canonicalDilationTorus b.side s y) =
      (ENNReal.ofReal s.val⁻¹) ^ 3 * canonicalOpenCycleKernel b v T x y := by
  intro A T'
  have ht : T'.val⁻¹ / 2 = s.val ^ 2 * (T.val⁻¹ / 2) := by
    unfold T' A canonicalKineticDilationAmplitude
    simp only [mul_inv, inv_inv]
    ring
  have h' : 0 < T.val⁻¹ / 2 := half_pos (inv_pos.2 T.property)
  have hZ : interactionPartitionFunction (canonicalDilationBox b s) (v.canonicalDilation s A) T' =
      interactionPartitionFunction b v T := interactionPartitionFunction_canonicalDilation b v T s
  have hD (i : Fin b.particles) (σ : Equiv.Perm (Fin b.particles)) :
      openRootDensity (canonicalDilationBox b s) (v.canonicalDilation s A) (s.val ^ 2 * (T.val⁻¹ / 2)) i σ
        (canonicalDilationTorus b.side s x) (canonicalDilationTorus b.side s y) =
        (ENNReal.ofReal s.val⁻¹) ^ 3 * openRootDensity b v (T.val⁻¹ / 2) i σ x y :=
    openRootDensity_canonicalDilation b v s h' i σ x y
  unfold canonicalOpenCycleKernel
  rw [hZ, ht]
  simp_rw [hD]
  simp_rw [← Finset.mul_sum]
  ac_rfl

/-- The volume-normalized inserted-root law is invariant under dilation. -/
theorem map_uniformInsertedRoot_canonicalDilation (L s : SideLength) :
    (uniformInsertedRoot L).map (canonicalDilationTorus L s) = uniformInsertedRoot (canonicalDilationSide L s) := by
  unfold uniformInsertedRoot
  rw [Measure.map_smul _ (measurable_canonicalDilationTorus L s).aemeasurable,
    map_volume_canonicalDilationTorus, smul_smul]
  congr 1
  rw [show (canonicalDilationSide L s).val ^ 3 = L.val ^ 3 * s.val ^ 3 by
      simp only [canonicalDilationSide]; ring,
    ENNReal.ofReal_mul (pow_nonneg L.property.le _),
    ENNReal.mul_inv (Or.inl (ENNReal.ofReal_ne_zero_iff.mpr (pow_pos L.property _))) (Or.inl ENNReal.ofReal_ne_top),
    ENNReal.ofReal_pow s.property.le, ENNReal.ofReal_inv_of_pos s.property, ENNReal.inv_pow]

end
end BoseEinstein
