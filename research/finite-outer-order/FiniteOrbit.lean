import CyclicLinearity
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Data.ZMod.Basic

open scoped Matrix
open Matrix

namespace CyclicLinearity

variable {N : Type} [Group N] {K : Type} [Field K] {d : ℕ}
variable {ι : Type} [Fintype ι] [DecidableEq ι]

private def blockUnits : (ι → GL (Fin d) K) →* GL (Fin d × ι) K := by
  let mats : (ι → GL (Fin d) K) →* (ι → Matrix (Fin d) (Fin d) K) :=
    MonoidHom.pi fun i => (Units.coeHom _).comp (Pi.evalMonoidHom _ i)
  exact {
    toFun := fun x => ⟨blockDiagonal (mats x),
      blockDiagonal (mats x⁻¹),
      by rw [← blockDiagonal_mul, ← Pi.mul_def, ← map_mul, mul_inv_cancel, map_one, blockDiagonal_one],
      by rw [← blockDiagonal_mul, ← Pi.mul_def, ← map_mul, inv_mul_cancel, map_one, blockDiagonal_one]⟩
    map_one' := by apply Units.ext; change blockDiagonal (mats 1) = 1; simp
    map_mul' := fun x y => by
      apply Units.ext
      change blockDiagonal (mats (x*y)) = blockDiagonal (mats x) * blockDiagonal (mats y)
      rw [map_mul]
      exact blockDiagonal_mul _ _ }

private def orbitMonoidHom (ρ : ι → N →* GL (Fin d) K) :
    N →* GL (Fin d × ι) K :=
  blockUnits.comp (MonoidHom.pi ρ)

private theorem orbitMonoidHom_injective (ρ : ι → N →* GL (Fin d) K)
    (i₀ : ι) (faithful : Function.Injective (ρ i₀)) :
    Function.Injective (orbitMonoidHom ρ) := by
  intro x y eq
  apply faithful
  apply Units.ext
  ext i j
  have h := congrArg (fun M : GL (Fin d × ι) K => M.val (i,i₀) (j,i₀)) eq
  simpa [orbitMonoidHom, blockUnits] using h

private def permutationUnit (σ : Equiv.Perm ι) : GL (Fin d × ι) K :=
  let p : Equiv.Perm (Fin d × ι) := Equiv.prodCongr (.refl _) σ
  Units.map (Matrix.permMatrixHom (R := K)) (toUnits (p⁻¹))

private theorem permute_blocks (ρ : ι → N →* GL (Fin d) K)
    (σ : Equiv.Perm ι) (x : N) :
    orbitMonoidHom (fun i => ρ (σ i)) x = MulAut.conj (permutationUnit σ) (orbitMonoidHom ρ x) := by
  apply mul_right_cancel (b := permutationUnit σ)
  rw [MulAut.conj_apply, mul_assoc, inv_mul_cancel, mul_one]
  apply Units.ext
  let p : Equiv.Perm (Fin d × ι) := Equiv.prodCongr (.refl _) σ
  change blockDiagonal (fun i => (ρ (σ i) x).val) * p.permMatrix K =
    p.permMatrix K * blockDiagonal (fun i => (ρ i x).val)
  rw [PEquiv.mul_toMatrix_toPEquiv, PEquiv.toMatrix_toPEquiv_mul]
  ext ⟨i,a⟩ ⟨j,b⟩
  change (if a = σ.symm b then (ρ (σ a) x).val i j else 0) =
    if σ a = b then (ρ (σ a) x).val i j else 0
  simp only [σ.eq_symm_apply]

theorem linearity_of_finite_orbit_up_to_conjugacy
    (φ : Multiplicative ℤ →* MulAut N)
    (ρ : ι → N →* GL (Fin d) K) (i₀ : ι) (faithful : Function.Injective (ρ i₀))
    (σ : Equiv.Perm ι) (correction : ι → GL (Fin d) K)
    (shift : ∀ i x, ρ i (φ (Multiplicative.ofAdd 1) x) = MulAut.conj (correction i) (ρ (σ i) x)) :
    ∃ R : N ⋊[φ] Multiplicative ℤ →* GL (Fin (d * Fintype.card ι + 1)) (RatFunc K),
      Function.Injective R := by
  let reindex : (Fin d × ι) ≃ Fin (d * Fintype.card ι) :=
    (Fintype.equivFin _).trans (finCongr (by rw [Fintype.card_prod, Fintype.card_fin]))
  let T := (Units.mapEquiv (Matrix.reindexRingEquiv K reindex).toMulEquiv).toMonoidHom
  refine single_generator_over_extension φ (T.comp (orbitMonoidHom ρ))
    ((Units.mapEquiv (Matrix.reindexRingEquiv K reindex).toMulEquiv).injective.comp
      (orbitMonoidHom_injective ρ i₀ faithful)) (T (blockUnits correction * permutationUnit σ)) ?_
  intro x
  have pointwise : (fun i => ρ i (φ (Multiplicative.ofAdd 1) x)) =
      MulAut.conj correction (fun i => ρ (σ i) x) := by
    funext i
    exact shift i x
  have blocks : orbitMonoidHom ρ (φ (Multiplicative.ofAdd 1) x) =
      MulAut.conj (blockUnits correction * permutationUnit σ) (orbitMonoidHom ρ x) := by
    change blockUnits (fun i => ρ i (φ (Multiplicative.ofAdd 1) x)) = _
    rw [pointwise]
    simp only [MulAut.conj_apply, map_mul, map_inv]
    have inner := permute_blocks ρ σ x
    change blockUnits (fun i => ρ (σ i) x) =
      MulAut.conj (permutationUnit σ) (orbitMonoidHom ρ x) at inner
    rw [inner]
    simp only [MulAut.mul_apply, MulAut.conj_apply, mul_assoc]
  rw [MulAut.conj_apply] at blocks ⊢
  simpa only [MonoidHom.comp_apply, map_mul, map_inv] using congrArg T blocks

theorem linearity_of_finite_orbit (φ : Multiplicative ℤ →* MulAut N)
    (ρ : ι → N →* GL (Fin d) K) (i₀ : ι) (faithful : Function.Injective (ρ i₀))
    (σ : Equiv.Perm ι)
    (shift : ∀ i x, ρ i (φ (Multiplicative.ofAdd 1) x) = ρ (σ i) x) :
    ∃ R : N ⋊[φ] Multiplicative ℤ →* GL (Fin (d * Fintype.card ι + 1)) (RatFunc K),
      Function.Injective R := by
  apply linearity_of_finite_orbit_up_to_conjugacy φ ρ i₀ faithful σ (fun _ => 1)
  simpa [MulAut.conj_apply] using shift

end CyclicLinearity

#print axioms CyclicLinearity.linearity_of_finite_orbit
