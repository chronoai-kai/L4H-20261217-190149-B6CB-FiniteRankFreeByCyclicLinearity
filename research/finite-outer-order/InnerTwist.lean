import CyclicLinearity

open scoped Matrix

namespace CyclicLinearity

/-- Replacing the cyclic generator by its product with an element of the
kernel realizes an inner twist of the generating automorphism. -/
noncomputable def innerTwistEquiv
    {N : Type*} [Group N] (φ ψ : Multiplicative ℤ →* MulAut N) (c : N)
    (twist : φ (Multiplicative.ofAdd 1) = MulAut.conj c * ψ (Multiplicative.ofAdd 1)) :
    (N ⋊[φ] Multiplicative ℤ) ≃* (N ⋊[ψ] Multiplicative ℤ) := by
  let gen := Multiplicative.ofAdd (1 : ℤ)
  let i : N →* N ⋊[ψ] Multiplicative ℤ := SemidirectProduct.inl
  let t : N ⋊[ψ] Multiplicative ℤ := i c * SemidirectProduct.inr gen
  have intertwines (x : N) : i (φ gen x) = MulAut.conj t (i x) := by
    change i (φ (Multiplicative.ofAdd 1) x) = _
    rw [twist, MulAut.mul_apply]
    change SemidirectProduct.inl (MulAut.conj c (ψ gen x)) = _
    rw [MulAut.conj_apply, map_mul, map_mul, map_inv]
    simp [t, i, MulAut.conj_apply, ← mul_assoc, SemidirectProduct.inl_aut]
  let F : N ⋊[φ] Multiplicative ℤ →* N ⋊[ψ] Multiplicative ℤ :=
    SemidirectProduct.lift i (intToUnits t) (all_intertwining φ i t intertwines)
  have Fkernel : F.comp SemidirectProduct.inl = i :=
    SemidirectProduct.lift_comp_inl _ _ _
  have Fright (z : Multiplicative ℤ) : (intToUnits t z).right = z := by
    change SemidirectProduct.rightHom (t ^ z.toAdd) = z
    rw [map_zpow, show SemidirectProduct.rightHom t = gen by simp [t, i]]
    exact generator_zpow z
  have preserves (x : N ⋊[φ] Multiplicative ℤ) : (F x).right = x.right := by
    rw [← SemidirectProduct.inl_left_mul_inr_right x, map_mul]
    simp [F, i, SemidirectProduct.mul_right, Fright]
  refine MulEquiv.ofBijective F ⟨?_, ?_⟩
  · intro x y equal
    have right : x.right = y.right := by
      rw [← preserves x, ← preserves y, equal]
    apply join_injective φ F _
    · exact Prod.ext equal right
    · rw [Fkernel]
      exact SemidirectProduct.inl_injective
  · intro y
    let z := intToUnits t y.right
    let x : N ⋊[φ] Multiplicative ℤ :=
      SemidirectProduct.inl (y.left * z.left⁻¹) * SemidirectProduct.inr y.right
    refine ⟨x, ?_⟩
    rw [show F x = i (y.left * z.left⁻¹) * z by
      change F (SemidirectProduct.inl _ * SemidirectProduct.inr _) = _
      simp [F, z]]
    apply SemidirectProduct.ext
    · simp [i, SemidirectProduct.mul_left, mul_assoc]
    · simpa [i, z, SemidirectProduct.mul_right] using Fright y.right

theorem inner_twist_preserves_faithful_dimension
    {N K : Type*} [Group N] [Field K] (φ ψ : Multiplicative ℤ →* MulAut N)
    (c : N) (twist : φ (Multiplicative.ofAdd 1) = MulAut.conj c * ψ (Multiplicative.ofAdd 1))
    (d : ℕ) :
    (∃ ρ : N ⋊[φ] Multiplicative ℤ →* GL (Fin d) K, Function.Injective ρ) ↔
    (∃ ρ : N ⋊[ψ] Multiplicative ℤ →* GL (Fin d) K, Function.Injective ρ) := by
  let E := innerTwistEquiv φ ψ c twist
  constructor
  · rintro ⟨ρ, faithful⟩
    exact ⟨ρ.comp E.symm.toMonoidHom, faithful.comp E.symm.injective⟩
  · rintro ⟨ρ, faithful⟩
    exact ⟨ρ.comp E.toMonoidHom, faithful.comp E.injective⟩

end CyclicLinearity

#print axioms CyclicLinearity.innerTwistEquiv
#print axioms CyclicLinearity.inner_twist_preserves_faithful_dimension
