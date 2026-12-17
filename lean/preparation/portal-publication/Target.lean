import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

def wishpool_target_prop : Prop :=
  ∀ (n : ℕ) (φ : Multiplicative ℤ →* MulAut (FreeGroup (Fin n))),
    ∃ (K : Type) (_ : Field K) (d : ℕ), 0 < d ∧
      ∃ ρ : SemidirectProduct (FreeGroup (Fin n)) (Multiplicative ℤ) φ →*
        Matrix.GeneralLinearGroup (Fin d) K, Function.Injective ρ