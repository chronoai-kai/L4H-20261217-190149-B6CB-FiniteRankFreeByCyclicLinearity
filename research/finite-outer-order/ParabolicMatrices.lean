import PeriodicAction
import Mathlib.GroupTheory.CoprodI
import Mathlib.Tactic

open Matrix
open scoped Matrix Pointwise Function

namespace CyclicLinearity

private def shear (a k : ℚ) : Matrix (Fin 2) (Fin 2) ℚ :=
  !![1 + a*k, -a*a*k; k, 1 - a*k]

private theorem shear_zero (a : ℚ) : shear a 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [shear]

private theorem shear_mul (a k l : ℚ) : shear a k * shear a l = shear a (k+l) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [shear, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private def shearUnit (a k : ℚ) : GL (Fin 2) ℚ :=
  ⟨shear a k, shear a (-k), by rw [shear_mul, add_neg_cancel, shear_zero],
    by rw [shear_mul, neg_add_cancel, shear_zero]⟩

private def integralShear (a : ℚ) : Multiplicative ℤ →* GL (Fin 2) ℚ where
  toFun k := shearUnit a (2 * (k.toAdd : ℚ))
  map_one' := by
    apply Units.ext
    change shear a (2 * (0 : ℚ)) = 1
    rw [mul_zero, shear_zero]
  map_mul' k l := by
    apply Units.ext
    change shear a (2 * ((k.toAdd + l.toAdd : ℤ) : ℚ)) =
      shear a (2 * (k.toAdd : ℚ)) * shear a (2 * (l.toAdd : ℚ))
    rw [shear_mul, Int.cast_add, mul_add]

private def center {n : ℕ} (i : Fin n) : ℚ := 3 * i.val

private def vertical (x : Matrix (Fin 2) (Fin 1) ℚ) : ℚ := x 1 0

private def displacement (a : ℚ) (x : Matrix (Fin 2) (Fin 1) ℚ) : ℚ :=
  x 0 0 - a * vertical x

private def interval {n : ℕ} (i : Fin n) : Set (Matrix (Fin 2) (Fin 1) ℚ) :=
  {v | |displacement (center i) v| < |vertical v|}

private theorem vertical_shear (a k : ℚ) (v : Matrix (Fin 2) (Fin 1) ℚ) :
    vertical (shearUnit a k • v) = vertical v + k * displacement a v := by
  change (shear a k * v) 1 0 = _
  simp [vertical, displacement, shear, Matrix.mul_apply, Fin.sum_univ_two]
  ring

private theorem displacement_shear (a k : ℚ) (v : Matrix (Fin 2) (Fin 1) ℚ) :
    displacement a (shearUnit a k • v) = displacement a v := by
  change (shear a k * v) 0 0 - a * (shear a k * v) 1 0 = _
  simp [vertical, displacement, shear, Matrix.mul_apply, Fin.sum_univ_two]
  ring

private theorem interval_nonempty {n : ℕ} (i : Fin n) : (interval i).Nonempty := by
  refine ⟨!![center i; 1], ?_⟩
  simp [interval, displacement, vertical]

private theorem spaces_apart {n : ℕ} {i j : Fin n} (ne : i ≠ j) :
    (3 : ℚ) ≤ |center i - center j| := by
  have diff : i.val ≠ j.val := fun h => ne (Fin.ext h)
  rcases lt_or_gt_of_ne diff with less | more
  · have gap : (i.val : ℚ) + 1 ≤ j.val := by exact_mod_cast less
    have sign : center i - center j ≤ 0 := by unfold center; linarith
    rw [abs_of_nonpos sign]
    unfold center
    linarith
  · have gap : (j.val : ℚ) + 1 ≤ i.val := by exact_mod_cast more
    have sign : 0 ≤ center i - center j := by unfold center; linarith
    rw [abs_of_nonneg sign]
    unfold center
    linarith

private theorem outside_other_interval {n : ℕ} {i j : Fin n} (ne : i ≠ j)
    {x : Matrix (Fin 2) (Fin 1) ℚ} (hx : x ∈ interval j) :
    |vertical x| < |displacement (center i) x| := by
  change |displacement (center j) x| < |vertical x| at hx
  have relation : (center i - center j) * vertical x =
      displacement (center j) x - displacement (center i) x := by
    unfold displacement
    ring
  have bound : 3 * |vertical x| ≤
      |displacement (center j) x| + |displacement (center i) x| := by
    calc
      _ ≤ |center i - center j| * |vertical x| :=
        mul_le_mul_of_nonneg_right (spaces_apart ne) (abs_nonneg _)
      _ = |displacement (center j) x - displacement (center i) x| := by rw [← abs_mul, relation]
      _ ≤ _ := by simpa using abs_sub_le (displacement (center j) x) (0 : ℚ) (displacement (center i) x)
  linarith [abs_nonneg (vertical x)]

private theorem shear_moves_between_intervals {n : ℕ} {i j : Fin n} (ne : i ≠ j)
    {k : Multiplicative ℤ} (hk : k ≠ 1)
    {x : Matrix (Fin 2) (Fin 1) ℚ} (hx : x ∈ interval j) :
    integralShear (center i) k • x ∈ interval i := by
  have k0 : k.toAdd ≠ 0 := fun h => hk (Multiplicative.toAdd.injective h)
  have intBound : 1 ≤ |k.toAdd| := by
    have h := abs_pos.mpr k0
    omega
  have ratBound : (1 : ℚ) ≤ |(k.toAdd : ℚ)| := by exact_mod_cast intBound
  have slope : (2 : ℚ) ≤ |2 * (k.toAdd : ℚ)| := by rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 2)]; linarith
  have outside := outside_other_interval ne hx
  change |displacement (center i) (shearUnit (center i) (2 * (k.toAdd : ℚ)) • x)| <
    |vertical (shearUnit (center i) (2 * (k.toAdd : ℚ)) • x)|
  rw [displacement_shear, vertical_shear]
  set v := vertical x
  set w := displacement (center i) x
  have eq : v + 2 * (k.toAdd : ℚ) * w - v = 2 * (k.toAdd : ℚ) * w := by ring
  have bound : 2 * |w| ≤ |v + 2 * (k.toAdd : ℚ) * w| + |v| := by
    calc
      _ ≤ |2 * (k.toAdd : ℚ)| * |w| := mul_le_mul_of_nonneg_right slope (abs_nonneg _)
      _ = |v + 2 * (k.toAdd : ℚ) * w - v| := by rw [eq, abs_mul (2 * (k.toAdd : ℚ)) w]
      _ ≤ _ := by simpa [abs_neg] using abs_sub_le (v + 2 * (k.toAdd : ℚ) * w) (0 : ℚ) v
  linarith

end CyclicLinearity

namespace CyclicLinearity

open Cardinal

theorem finite_rank_free_group_faithful_rational_representation
    (n : ℕ) [Nontrivial (Fin n)] :
    ∃ ρ : FreeGroup (Fin n) →* GL (Fin 2) ℚ, Function.Injective ρ := by
  classical
  let maps (i : Fin n) : FreeGroup Unit →* GL (Fin 2) ℚ :=
    FreeGroup.lift fun _ => integralShear (center i) (Multiplicative.ofAdd 1)
  let R := (Monoid.CoprodI.lift maps).comp freeGroupEquivCoprodI.toMonoidHom
  have three : (3 : Cardinal) ≤ Cardinal.mk (FreeGroup Unit) := by
    rw [Cardinal.mk_congr FreeGroup.freeGroupUnitEquivInt, Cardinal.mk_int]
    exact Cardinal.natCast_le_aleph0
  have size : (3 : Cardinal) ≤ Cardinal.mk (Fin n) ∨
      ∃ _ : Fin n, (3 : Cardinal) ≤ Cardinal.mk (FreeGroup Unit) :=
    Or.inr ⟨Classical.choice inferInstance, three⟩
  have disj : Pairwise (Disjoint on (interval : Fin n → Set _)) := by
    intro i j ne
    refine Set.disjoint_left.mpr fun x hi hj => ?_
    exact (not_lt_of_ge (outside_other_interval ne hj).le) hi
  have step : Pairwise fun i j : Fin n => ∀ g : FreeGroup Unit, g ≠ 1 →
      maps i g • interval j ⊆ interval i := by
    intro i j ne g hg
    obtain ⟨k, hk⟩ := FreeGroup.freeGroupUnitEquivInt.symm.surjective g
    have hp : FreeGroup.of () ^ k = g := hk
    have kNonzero : k ≠ 0 := by
      intro eq
      apply hg
      simpa [eq] using hp.symm
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Set.mem_smul_set.mp hy
    have pow : maps i g = integralShear (center i) (Multiplicative.ofAdd k) := by
      rw [← hp, map_zpow]
      change (FreeGroup.lift (fun _ : Unit => integralShear (center i) (Multiplicative.ofAdd 1)) (FreeGroup.of ())) ^ k = _
      rw [FreeGroup.lift_apply_of, ← map_zpow]
      exact congrArg (integralShear (center i)) (generator_zpow (Multiplicative.ofAdd k))
    rw [pow]
    exact shear_moves_between_intervals ne (fun h => kNonzero (congrArg Multiplicative.toAdd h)) hx
  exact ⟨R, (Monoid.CoprodI.lift_injective_of_ping_pong maps size interval interval_nonempty disj step).comp
    freeGroupEquivCoprodI.injective⟩

theorem free_by_cyclic_linearity_for_periodic_generators
    {n m : ℕ} [Nontrivial (Fin n)] (positive : 0 < m)
    (φ : Multiplicative ℤ →* MulAut (FreeGroup (Fin n)))
    (periodic : φ (Multiplicative.ofAdd 1) ^ m = 1) :
    ∃ R : FreeGroup (Fin n) ⋊[φ] Multiplicative ℤ →* GL (Fin (2 * m + 1)) (RatFunc ℚ),
      Function.Injective R := by
  obtain ⟨ρ, faith⟩ := finite_rank_free_group_faithful_rational_representation n
  exact linearity_of_periodic_generator φ ρ faith positive periodic

end CyclicLinearity

#print axioms CyclicLinearity.finite_rank_free_group_faithful_rational_representation
#print axioms CyclicLinearity.free_by_cyclic_linearity_for_periodic_generators
