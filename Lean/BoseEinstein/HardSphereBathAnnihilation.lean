import BoseEinstein.SingletonBathCoordinates

/-!
# Annihilation into the smaller hard-sphere sector

Removing one coordinate preserves the bosonic symmetry and hard-core
support of the remaining coordinates.
-/

namespace BoseEinstein

open MeasureTheory Filter Set
open scoped ComplexConjugate

noncomputable section

instance hardSphereNormedSpace (b : Box) (a : ℝ) : NormedSpace ℂ (HardSphereL2 b a) :=
  Submodule.normedSpace (hardSphereSubmodule b a)

private theorem ae_ae_mergeSingletonBath_of_ae (b : Box) (m : ℕ) (root : Fin (m + 1))
    {P : Configuration (b.withParticles (m + 1)) → Prop}
    (hP : ∀ᵐ X ∂(volume : Measure (Configuration (b.withParticles (m + 1)))), P X) :
    ∀ᵐ Y ∂(volume : Measure (Configuration (b.withParticles m))),
      ∀ᵐ x ∂(volume : Measure (Torus b.side)), P (mergeSingletonBath b m root (x, Y)) := by
  let μ := (volume : Measure (Torus b.side))
  let ν := (volume : Measure (Configuration (b.withParticles m)))
  have h := (measurePreserving_mergeSingletonBath b m root).quasiMeasurePreserving.ae hP
  have hSwap : MeasurePreserving Prod.swap (ν.prod μ) (μ.prod ν) := Measure.measurePreserving_swap
  exact Measure.ae_ae_of_ae_prod (hSwap.quasiMeasurePreserving.ae h)

private def rawBathAnnihilation (b : Box) (m : ℕ) (root : Fin (m + 1)) (a : ℝ)
    (f : Lp ℂ 2 (volume : Measure (Torus b.side))) {Q : Set (Torus b.side)} (hQ : MeasurableSet Q) :
    HardSphereL2 (b.withParticles (m + 1)) a →L[ℂ] ConfigurationL2 (b.withParticles m) :=
  let e := singletonBathConfiguration b m root
  let hE := measurePreserving_singletonBathConfiguration b m root
  let C := Lp.compMeasurePreservingₗᵢ ℂ e hE
  C.toContinuousLinearMap.comp (hardSphereCellAnnihilation (b.withParticles (m + 1)) root a f hQ)

private theorem rawBathAnnihilation_ae (b : Box) (m : ℕ) (root : Fin (m + 1)) {a : ℝ}
    (f : Lp ℂ 2 (volume : Measure (Torus b.side))) {Q : Set (Torus b.side)} (hQ : MeasurableSet Q)
    (ψ : HardSphereL2 (b.withParticles (m + 1)) a) :
    rawBathAnnihilation b m root a f hQ ψ =ᵐ[volume] fun Y : Configuration (b.withParticles m) ↦
      (Real.sqrt ((m + 1 : ℕ) : ℝ) : ℂ) * ∫ x in Q, conj (f x) * ψ.val.val (mergeSingletonBath b m root (x, Y)) := by
  let B := b.withParticles (m + 1)
  have hE := measurePreserving_singletonBathConfiguration b m root
  let u := hardSphereCellAnnihilation B root a f hQ ψ
  have h := Lp.coeFn_compMeasurePreserving u hE
  exact h.trans (hE.quasiMeasurePreserving.ae (hardSphereCellAnnihilation_ae B root f hQ ψ))

private theorem rawBathAnnihilation_mem_bosonicSubmodule (b : Box) (m : ℕ) (root : Fin (m + 1))
    {a : ℝ} (f : Lp ℂ 2 (volume : Measure (Torus b.side))) {Q : Set (Torus b.side)} (hQ : MeasurableSet Q)
    (ψ : HardSphereL2 (b.withParticles (m + 1)) a) :
    rawBathAnnihilation b m root a f hQ ψ ∈ bosonicSubmodule (b.withParticles m) := by
  let A := b.withParticles m
  let B := b.withParticles (m + 1)
  let u := rawBathAnnihilation b m root a f hQ ψ
  let M := mergeSingletonBath b m root
  have hU := rawBathAnnihilation_ae b m root f hQ ψ
  apply (mem_bosonicSubmodule A u).mpr
  intro τ
  let σ := adjoinSingletonPermutation root τ
  have hSym := (mem_bosonicSubmodule B ψ.val.val).mp ψ.val.property σ
  have hBoth := ae_ae_mergeSingletonBath_of_ae b m root hSym
  have hR := (measurePreserving_relabelConfiguration A τ).quasiMeasurePreserving.ae hU
  filter_upwards [hU, hR, hBoth] with Y hY hRY hXY
  have hRelabel : (fun i ↦ Y (τ i)) = relabelConfiguration A τ Y := by
    funext i
    exact (relabelConfiguration_apply A τ Y i).symm
  change u (fun i ↦ Y (τ i)) = u Y
  rw [hRelabel]
  change u (relabelConfiguration A τ Y) =
    (Real.sqrt ((m + 1 : ℕ) : ℝ) : ℂ) *
      ∫ x in Q, conj (f x) * ψ.val.val (M (x, relabelConfiguration A τ Y)) at hRY
  rw [hRY, hY]
  apply congrArg ((Real.sqrt ((m + 1 : ℕ) : ℝ) : ℂ) * ·)
  apply integral_congr_ae
  have hSame : ∀ᵐ x ∂(volume : Measure (Torus b.side)), ψ.val.val (M (x, relabelConfiguration A τ Y)) =
      ψ.val.val (M (x, Y)) := by
    filter_upwards [hXY] with x hx
    rw [show M (x, relabelConfiguration A τ Y) =
        relabelConfiguration B σ (M (x, Y)) from mergeSingletonBath_relabel b m root τ x Y]
    rw [show relabelConfiguration B σ (M (x, Y)) = (fun i ↦ M (x, Y) (σ i)) from
      funext (relabelConfiguration_apply B σ (M (x, Y)))]
    exact hx
  exact (ae_restrict_of_ae hSame).mono (fun x hx ↦ congrArg (conj (f x) * ·) hx)

private def bosonicBathAnnihilation (b : Box) (m : ℕ) (root : Fin (m + 1)) (a : ℝ)
    (f : Lp ℂ 2 (volume : Measure (Torus b.side))) {Q : Set (Torus b.side)} (hQ : MeasurableSet Q) :
    HardSphereL2 (b.withParticles (m + 1)) a →L[ℂ] BosonicL2 (b.withParticles m) :=
  (rawBathAnnihilation b m root a f hQ).codRestrict (bosonicSubmodule (b.withParticles m))
    (rawBathAnnihilation_mem_bosonicSubmodule b m root f hQ)

private theorem bosonicBathAnnihilation_mem_hardSphereSubmodule (b : Box) (m : ℕ) (root : Fin (m + 1))
    {a : ℝ} (f : Lp ℂ 2 (volume : Measure (Torus b.side))) {Q : Set (Torus b.side)} (hQ : MeasurableSet Q)
    (ψ : HardSphereL2 (b.withParticles (m + 1)) a) :
    bosonicBathAnnihilation b m root a f hQ ψ ∈ hardSphereSubmodule (b.withParticles m) a := by
  let A := b.withParticles m
  let B := b.withParticles (m + 1)
  let u := rawBathAnnihilation b m root a f hQ ψ
  let M := mergeSingletonBath b m root
  apply (mem_hardSphereSubmodule A a _).mpr
  have hU := rawBathAnnihilation_ae b m root f hQ ψ
  have hSupport := (mem_hardSphereSubmodule B a ψ.val).mp ψ.property
  have hBoth := ae_ae_mergeSingletonBath_of_ae b m root hSupport
  filter_upwards [hU, hBoth] with Y hY hXY hOut
  change u Y = 0
  rw [hY]
  have hInt : (∫ x in Q, conj (f x) * ψ.val.val (M (x, Y))) = 0 := by
    calc
      _ = ∫ x in Q, (0 : ℂ) := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_of_ae hXY] with x hx
        have hOutFull : M (x, Y) ∉ hardSphereDomain B a :=
          fun h ↦ hOut (mem_hardSphereDomain_bath_of_merge b m root h)
        rw [hx hOutFull, mul_zero]
      _ = 0 := integral_zero _ _
  rw [hInt, mul_zero]

/-- The smeared annihilator takes the full hard-sphere space to the
hard-sphere space of the remaining particles. -/
def hardSphereBathAnnihilation (b : Box) (m : ℕ) (root : Fin (m + 1)) (a : ℝ)
    (f : Lp ℂ 2 (volume : Measure (Torus b.side))) {Q : Set (Torus b.side)} (hQ : MeasurableSet Q) :
    HardSphereL2 (b.withParticles (m + 1)) a →L[ℂ] HardSphereL2 (b.withParticles m) a :=
  (bosonicBathAnnihilation b m root a f hQ).codRestrict (hardSphereSubmodule (b.withParticles m) a)
    (bosonicBathAnnihilation_mem_hardSphereSubmodule b m root f hQ)

theorem hardSphereBathAnnihilation_ae (b : Box) (m : ℕ) (root : Fin (m + 1)) {a : ℝ}
    (f : Lp ℂ 2 (volume : Measure (Torus b.side))) {Q : Set (Torus b.side)} (hQ : MeasurableSet Q)
    (ψ : HardSphereL2 (b.withParticles (m + 1)) a) :
    (hardSphereBathAnnihilation b m root a f hQ ψ).val.val =ᵐ[volume]
      fun Y : Configuration (b.withParticles m) ↦
        (Real.sqrt ((m + 1 : ℕ) : ℝ) : ℂ) * ∫ x in Q, conj (f x) *
          ψ.val.val (mergeSingletonBath b m root (x, Y)) :=
  rawBathAnnihilation_ae b m root f hQ ψ

set_option maxHeartbeats 800000 in
/-- A cell smear remains bounded by its one-particle norm after removal
and relabelling of the distinguished particle. -/
theorem norm_hardSphereBathAnnihilation_apply_le (b : Box) (m : ℕ) (root : Fin (m + 1)) {a : ℝ}
    (f : Lp ℂ 2 (volume : Measure (Torus b.side))) {Q : Set (Torus b.side)} (hQ : MeasurableSet Q)
    (hDiam : ∀ x ∈ Q, ∀ y ∈ Q, torusDistance b.side x y ≤ a)
    (ψ : HardSphereL2 (b.withParticles (m + 1)) a) :
    ‖hardSphereBathAnnihilation b m root a f hQ ψ‖ ≤ ‖cellTestWave (b.withParticles (m + 1)) f hQ‖ * ‖ψ‖ := by
  let B := b.withParticles (m + 1)
  let u := hardSphereCellAnnihilation B root a f hQ
  let e := singletonBathConfiguration b m root
  let C := Lp.compMeasurePreservingₗᵢ (p := 2) (E := ℂ) ℂ e (measurePreserving_singletonBathConfiguration b m root)
  change ‖C (u ψ)‖ ≤ _
  rw [C.norm_map]
  exact norm_hardSphereCellAnnihilation_apply_le B root f hQ hDiam ψ

end
end BoseEinstein
