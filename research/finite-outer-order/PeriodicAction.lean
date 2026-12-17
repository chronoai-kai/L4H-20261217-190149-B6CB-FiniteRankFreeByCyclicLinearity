import FiniteOrbit

open scoped Matrix

namespace CyclicLinearity

theorem linearity_of_periodic_generator
    {N : Type} [Group N] {K : Type} [Field K] {d : ℕ}
    (φ : Multiplicative ℤ →* MulAut N)
    (ρ : N →* GL (Fin d) K) (faithful : Function.Injective ρ)
    {m : ℕ} (positive : 0 < m)
    (periodic : φ (Multiplicative.ofAdd 1) ^ m = 1) :
    ∃ R : N ⋊[φ] Multiplicative ℤ →* GL (Fin (d * m + 1)) (RatFunc K),
      Function.Injective R := by
  have : NeZero m := ⟨positive.ne'⟩
  let α := φ (Multiplicative.ofAdd 1)
  let orbit (i : ZMod m) : N →* GL (Fin d) K := ρ.comp (α ^ i.val).toMonoidHom
  have faith0 : Function.Injective (orbit 0) := by
    simpa [orbit, ZMod.val_zero] using faithful
  have step (i : ZMod m) (x : N) :
      orbit i (φ (Multiplicative.ofAdd 1) x) = orbit (Equiv.addRight (1 : ZMod m) i) x := by
    have same : α ^ i.val * α = α ^ (i + 1).val := by
      calc
        _ = α ^ (i.val + 1) := (pow_succ _ _).symm
        _ = α ^ ((i.val + 1) % m) := pow_eq_pow_mod _ periodic
        _ = _ := by rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod]
    change ρ ((α ^ i.val) (α x)) = ρ ((α ^ (i + 1).val) x)
    simpa only [MulAut.mul_apply] using (congrArg (fun u : MulAut N => ρ (u x)) same)
  have card : Fintype.card (ZMod m) = m := ZMod.card m
  rw [← card]
  exact linearity_of_finite_orbit φ orbit 0 faith0 (Equiv.addRight 1) step

end CyclicLinearity

#print axioms CyclicLinearity.linearity_of_periodic_generator
