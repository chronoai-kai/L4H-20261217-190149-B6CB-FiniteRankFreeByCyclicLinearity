import ParabolicMatrices

open scoped Matrix

namespace CyclicLinearity

theorem linearity_of_generator_with_inner_power
    {N : Type} [Group N] {K : Type} [Field K] {d : ℕ}
    (φ : Multiplicative ℤ →* MulAut N)
    (ρ : N →* GL (Fin d) K) (faithful : Function.Injective ρ)
    {m : ℕ} (positive : 0 < m) (g : N)
    (periodic : φ (Multiplicative.ofAdd 1) ^ m = MulAut.conj g) :
    ∃ R : N ⋊[φ] Multiplicative ℤ →* GL (Fin (d * m + 1)) (RatFunc K),
      Function.Injective R := by
  have : NeZero m := ⟨positive.ne'⟩
  let α := φ (Multiplicative.ofAdd 1)
  let orbit (i : ZMod m) : N →* GL (Fin d) K := ρ.comp (α ^ i.val).toMonoidHom
  let correction (i : ZMod m) : GL (Fin d) K :=
    if i.val + 1 < m then 1 else ρ g
  have faith0 : Function.Injective (orbit 0) := by
    simpa [orbit, ZMod.val_zero] using faithful
  have step (i : ZMod m) (x : N) :
      orbit i (φ (Multiplicative.ofAdd 1) x) =
        MulAut.conj (correction i) (orbit (Equiv.addRight (1 : ZMod m) i) x) := by
    change ρ ((α ^ i.val) (α x)) = MulAut.conj (correction i) (ρ ((α ^ (i + 1).val) x))
    have next : (i + 1).val = (i.val + 1) % m := by
      rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod]
    rw [← MulAut.mul_apply, ← pow_succ, next]
    by_cases lt : i.val + 1 < m
    · simp [correction, lt, Nat.mod_eq_of_lt lt]
    · have wrap : i.val + 1 = m := by have := ZMod.val_lt i; omega
      have outer : α ^ m = MulAut.conj g := periodic
      rw [wrap, Nat.mod_self, pow_zero, outer]
      simp [correction, lt, MulAut.conj_apply]
  have card : Fintype.card (ZMod m) = m := ZMod.card m
  rw [← card]
  exact linearity_of_finite_orbit_up_to_conjugacy φ orbit 0 faith0 (Equiv.addRight 1) correction step

theorem free_by_cyclic_linearity_of_generator_with_inner_power
    {n m : ℕ} [Nontrivial (Fin n)] (positive : 0 < m)
    (φ : Multiplicative ℤ →* MulAut (FreeGroup (Fin n)))
    (g : FreeGroup (Fin n)) (periodic : φ (Multiplicative.ofAdd 1) ^ m = MulAut.conj g) :
    ∃ R : FreeGroup (Fin n) ⋊[φ] Multiplicative ℤ →* GL (Fin (2 * m + 1)) (RatFunc ℚ),
      Function.Injective R := by
  obtain ⟨ρ, faith⟩ := finite_rank_free_group_faithful_rational_representation n
  exact linearity_of_generator_with_inner_power φ ρ faith positive g periodic

end CyclicLinearity

#print axioms CyclicLinearity.free_by_cyclic_linearity_of_generator_with_inner_power

theorem free_by_cyclic_linearity_for_finite_outer_order (n : ℕ)
    (φ : Multiplicative ℤ →* MulAut (FreeGroup (Fin n)))
    (finiteOrder : ∃ m : ℕ, 0 < m ∧ ∃ g, φ (Multiplicative.ofAdd 1) ^ m = MulAut.conj g) :
    ∃ (K : Type) (_ : Field K) (d : ℕ), 0 < d ∧
      ∃ R : FreeGroup (Fin n) ⋊[φ] Multiplicative ℤ →* GL (Fin d) K, Function.Injective R := by
  obtain ⟨m, positive, g, periodic⟩ := finiteOrder
  cases n with
  | zero =>
    obtain ⟨R, hR⟩ := CyclicLinearity.rank_zero φ
    exact ⟨ℚ, inferInstance, 1, by decide, R, hR⟩
  | succ n =>
    cases n with
    | zero =>
      obtain ⟨R, hR⟩ := CyclicLinearity.rank_one φ
      exact ⟨ℚ, inferInstance, 3, by decide, R, hR⟩
    | succ n =>
      obtain ⟨R, hR⟩ := CyclicLinearity.free_by_cyclic_linearity_of_generator_with_inner_power
        positive φ g periodic
      exact ⟨RatFunc ℚ, inferInstance, 2 * m + 1, by omega, R, hR⟩

#print axioms free_by_cyclic_linearity_for_finite_outer_order
