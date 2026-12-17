import Target
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Rat.Defs
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.FieldTheory.RatFunc.Valuation
import Mathlib.Tactic

open scoped Matrix

namespace CyclicLinearity

variable {N : Type*} [Group N] (φ : Multiplicative ℤ →* MulAut N)

def intToUnits {H : Type*} [Group H] (t : H) : Multiplicative ℤ →* H where
  toFun z := t ^ z.toAdd
  map_one' := zpow_zero t
  map_mul' _ _ := zpow_add _ _ _

def twoUnit : ℚˣ := Units.mk0 2 (by norm_num)

theorem twoUnit_injective : Function.Injective (intToUnits twoUnit) := by
  intro x y h
  apply Multiplicative.toAdd.injective
  have hq := congrArg (fun a : ℚˣ => (a : ℚ)) h
  apply (zpow_right_strictMono₀ (show (1 : ℚ) < 2 by norm_num)).injective
  simpa only [intToUnits, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_zpow_eq_zpow_val, twoUnit, Units.val_mk0] using hq

noncomputable def blockMatrices {K : Type*} [Field K] (d : ℕ) :
    (Matrix (Fin d) (Fin d) K × Matrix (Fin 1) (Fin 1) K) →*
      Matrix (Fin d ⊕ Fin 1) (Fin d ⊕ Fin 1) K where
  toFun M := Matrix.fromBlocks M.1 0 0 M.2
  map_one' := Matrix.fromBlocks_one
  map_mul' A B := by simp [Matrix.fromBlocks_multiply]

noncomputable def appendScalar {K : Type*} [Field K] (d : ℕ) :
    (GL (Fin d) K × Kˣ) →* GL (Fin (d + 1)) K :=
  (Units.mapEquiv (Matrix.reindexRingEquiv K finSumFinEquiv).toMulEquiv).toMonoidHom.comp
    ((Units.map (blockMatrices d)).comp
      ((MulEquiv.prodUnits).symm.toMonoidHom.comp
        ((MonoidHom.id _).prodMap (Matrix.GeneralLinearGroup.scalar (Fin 1)))))

theorem appendScalar_injective {K : Type*} [Field K] (d : ℕ) :
    Function.Injective (appendScalar (K := K) d) := by
  intro x y h
  have h' := (Units.mapEquiv (Matrix.reindexRingEquiv K finSumFinEquiv).toMulEquiv).injective h
  have hmat := congrArg (fun a : GL (Fin d ⊕ Fin 1) K => a.val) h'
  change Matrix.fromBlocks (x.1 : Matrix (Fin d) (Fin d) K) 0 0
    (Matrix.scalar (Fin 1) (x.2 : K)) =
    Matrix.fromBlocks (y.1 : Matrix (Fin d) (Fin d) K) 0 0
    (Matrix.scalar (Fin 1) (y.2 : K)) at hmat
  apply Prod.ext
  · apply Units.ext
    simpa using congrArg Matrix.toBlocks₁₁ hmat
  · apply Units.ext
    simpa using congrFun (congrFun (congrArg Matrix.toBlocks₂₂ hmat) 0) 0

theorem join_injective {H : Type*} [Group H] (ρ : N ⋊[φ] Multiplicative ℤ →* H)
    (hn : Function.Injective (ρ.comp SemidirectProduct.inl)) :
    Function.Injective (ρ.prod SemidirectProduct.rightHom) := by
  intro x y h
  have hr : x.right = y.right := congrArg Prod.snd h
  have hm : ρ x = ρ y := congrArg Prod.fst h
  apply SemidirectProduct.ext
  · apply hn
    change ρ (SemidirectProduct.inl x.left) = ρ (SemidirectProduct.inl y.left)
    apply mul_right_cancel (b := ρ (SemidirectProduct.inr x.right))
    rw [← map_mul, ← map_mul, SemidirectProduct.inl_left_mul_inr_right, hr]
    simpa using hm
  · exact hr

theorem criterion_forward {K : Type*} [Field K] {d : ℕ}
    (ρ : N →* GL (Fin d) K) (hn : Function.Injective ρ)
    (t : GL (Fin d) K)
    (h : ∀ z, ρ.comp (φ z).toMonoidHom =
      (MulAut.conj (intToUnits t z)).toMonoidHom.comp ρ)
    (c : Multiplicative ℤ →* Kˣ) (hc : Function.Injective c) :
    ∃ R : N ⋊[φ] Multiplicative ℤ →* GL (Fin (d + 1)) K, Function.Injective R := by
  let R : N ⋊[φ] Multiplicative ℤ →* GL (Fin d) K :=
    SemidirectProduct.lift ρ (intToUnits t) h
  have hf : Function.Injective (R.comp SemidirectProduct.inl) := by
    simpa [R] using hn
  refine ⟨(appendScalar d).comp (R.prod (c.comp SemidirectProduct.rightHom)), ?_⟩
  intro x y hxy
  have hp := appendScalar_injective d hxy
  apply join_injective φ R hf
  change (R x, x.right) = (R y, y.right)
  have hm : R x = R y := congrArg (fun p : GL (Fin d) K × Kˣ => p.1) hp
  have hq : c x.right = c y.right := congrArg (fun p : GL (Fin d) K × Kˣ => p.2) hp
  exact Prod.ext hm (hc hq)

theorem criterion_reverse {K : Type*} [Field K] {d : ℕ}
    (R : N ⋊[φ] Multiplicative ℤ →* GL (Fin d) K)
    (hr : Function.Injective R) :
    ∃ (ρ : N →* GL (Fin d) K) (t : GL (Fin d) K),
      Function.Injective ρ ∧ ∀ z, ρ.comp (φ z).toMonoidHom =
        (MulAut.conj (intToUnits t z)).toMonoidHom.comp ρ := by
  let gen : Multiplicative ℤ := Multiplicative.ofAdd 1
  refine ⟨R.comp SemidirectProduct.inl, R (SemidirectProduct.inr gen),
    hr.comp SemidirectProduct.inl_injective, ?_⟩
  intro z
  have hz : gen ^ z.toAdd = z := by
    apply Multiplicative.toAdd.injective
    change z.toAdd • (1 : ℤ) = z.toAdd
    simp
  have ht : intToUnits (R (SemidirectProduct.inr gen)) z = R (SemidirectProduct.inr z) := by
    dsimp [intToUnits]
    rw [← map_zpow, ← map_zpow, hz]
  ext n
  simp [ht, MulAut.conj_apply, SemidirectProduct.inl_aut]

theorem generator_zpow (z : Multiplicative ℤ) :
    (Multiplicative.ofAdd (1 : ℤ)) ^ z.toAdd = z := by
  apply Multiplicative.toAdd.injective
  change z.toAdd • (1 : ℤ) = z.toAdd
  simp

theorem all_intertwining {H : Type*} [Group H] (ρ : N →* H) (t : H)
    (ht : ∀ n, ρ (φ (Multiplicative.ofAdd 1) n) = MulAut.conj t (ρ n)) :
    ∀ z, ρ.comp (φ z).toMonoidHom = (MulAut.conj (intToUnits t z)).toMonoidHom.comp ρ := by
  let gen : Multiplicative ℤ := Multiplicative.ofAdd 1
  let β : Multiplicative ℤ →* MulAut H := MulAut.conj.comp (intToUnits t)
  have hβ : β gen = MulAut.conj t := by simp [β, gen, intToUnits]
  intro z
  ext n
  let P (w : Multiplicative ℤ) : Prop := ∀ x, ρ (φ w x) = β w (ρ x)
  have hgen : P gen := by
    intro x
    rw [hβ]
    exact ht x
  have hprod (a b : Multiplicative ℤ) (ha : P a) (hb : P b) : P (a * b) := by
    intro x
    rw [map_mul, map_mul, MulAut.mul_apply, MulAut.mul_apply, ha, hb]
  have hinv : P gen⁻¹ := by
    intro x
    rw [map_inv, map_inv, ← (β gen).injective.eq_iff, MulAut.apply_inv_self]
    simpa [MulAut.apply_inv_self] using (hgen ((φ gen)⁻¹ x)).symm
  have hall : P (gen ^ z.toAdd) := zpow_induction_left (g := gen) (P := P)
    (by intro x; simp) (fun a ha => hprod gen a hgen ha)
    (fun a ha => hprod gen⁻¹ a hinv ha) z.toAdd
  rw [generator_zpow z] at hall
  exact hall n

noncomputable def variableUnit (K : Type*) [Field K] : (RatFunc K)ˣ :=
  Units.mk0 RatFunc.X RatFunc.X_ne_zero

theorem variableUnit_injective {K : Type*} [Field K] :
    Function.Injective (intToUnits (variableUnit K)) := by
  classical
  intro x y h
  apply Multiplicative.toAdd.injective
  have hval := congrArg (fun a : (RatFunc K)ˣ => a.val) h
  have hp : (RatFunc.X : RatFunc K) ^ x.toAdd = RatFunc.X ^ y.toAdd := by
    simpa only [intToUnits, MonoidHom.coe_mk, OneHom.coe_mk,
      Units.val_zpow_eq_zpow_val, variableUnit, Units.val_mk0] using hval
  have hvaluation := congrArg (RatFunc.inftyValuation K) hp
  rw [RatFunc.inftyValuation.X_zpow, RatFunc.inftyValuation.X_zpow] at hvaluation
  exact WithZero.exp_injective hvaluation

theorem single_generator_over_extension {K : Type*} [Field K] {d : ℕ}
    (ρ : N →* GL (Fin d) K) (hn : Function.Injective ρ)
    (t : GL (Fin d) K)
    (ht : ∀ n, ρ (φ (Multiplicative.ofAdd 1) n) = MulAut.conj t (ρ n)) :
    ∃ R : N ⋊[φ] Multiplicative ℤ →* GL (Fin (d + 1)) (RatFunc K),
      Function.Injective R := by
  let f : Matrix (Fin d) (Fin d) K →+* Matrix (Fin d) (Fin d) (RatFunc K) :=
    (algebraMap K (RatFunc K)).mapMatrix
  have hfinj : Function.Injective f := by
    intro A B hab
    ext i j
    exact (algebraMap K (RatFunc K)).injective
      (congrArg (fun M : Matrix (Fin d) (Fin d) (RatFunc K) => M i j) hab)
  let T := Units.map f.toMonoidHom
  refine criterion_forward φ (T.comp ρ) ((Units.map_injective hfinj).comp hn)
    (T t) (all_intertwining φ (T.comp ρ) (T t) ?_)
    (intToUnits (variableUnit K)) variableUnit_injective
  intro n
  simpa only [MonoidHom.comp_apply, MulAut.conj_apply, map_mul, map_inv]
    using congrArg T (ht n)

theorem target_iff_generator :
    wishpool_target_prop ↔
      ∀ (n : ℕ) (φ : Multiplicative ℤ →* MulAut (FreeGroup (Fin n))),
        ∃ (K : Type) (_ : Field K) (d : ℕ)
          (ρ : FreeGroup (Fin n) →* GL (Fin d) K) (t : GL (Fin d) K),
          Function.Injective ρ ∧
            ∀ x, ρ (φ (Multiplicative.ofAdd 1) x) = MulAut.conj t (ρ x) := by
  constructor
  · intro h n φ
    obtain ⟨K, field, d, _, R, hR⟩ := h n φ
    obtain ⟨ρ, t, hρ, ht⟩ := criterion_reverse φ R hR
    refine ⟨K, field, d, ρ, t, hρ, fun x => ?_⟩
    have hx := DFunLike.congr_fun (ht (Multiplicative.ofAdd 1)) x
    simpa [intToUnits] using hx
  · intro h n φ
    obtain ⟨K, field, d, ρ, t, hρ, ht⟩ := h n φ
    obtain ⟨R, hR⟩ := single_generator_over_extension φ ρ hρ t ht
    exact ⟨RatFunc K, inferInstance, d + 1, Nat.succ_pos _, R, hR⟩

noncomputable def affineMatrix (a b : ℚ) : Matrix (Fin 2) (Fin 2) ℚ :=
  !![a, b; 0, 1]

@[simp] theorem affine_mul (a b c e : ℚ) :
    affineMatrix a b * affineMatrix c e = affineMatrix (a * c) (b + a * e) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [affineMatrix, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

@[simp] theorem affine_one : affineMatrix 1 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [affineMatrix]

noncomputable def affineUnit (a b : ℚ) (ha : a ≠ 0) : GL (Fin 2) ℚ :=
  ⟨affineMatrix a b, affineMatrix a⁻¹ (-(a⁻¹ * b)), by
    rw [affine_mul]
    have h : a * (-(a⁻¹ * b)) = -b := by field_simp
    rw [mul_inv_cancel₀ ha, h, add_neg_cancel, affine_one], by
    rw [affine_mul, inv_mul_cancel₀ ha, neg_add_cancel, affine_one]⟩

noncomputable def translations : Multiplicative ℤ →* GL (Fin 2) ℚ where
  toFun x := affineUnit 1 (x.toAdd : ℚ) one_ne_zero
  map_one' := Units.ext (by exact affine_one)
  map_mul' x y := Units.ext (by
    change affineMatrix 1 ((x.toAdd + y.toAdd : ℤ) : ℚ) =
      affineMatrix 1 (x.toAdd : ℚ) * affineMatrix 1 (y.toAdd : ℚ)
    rw [affine_mul, mul_one, one_mul, Int.cast_add])

theorem translations_injective : Function.Injective translations := by
  intro x y h
  apply Multiplicative.toAdd.injective
  have hh := congrArg (fun M : GL (Fin 2) ℚ => M 0 1) h
  change (x.toAdd : ℚ) = (y.toAdd : ℚ) at hh
  exact_mod_cast hh

theorem rank_one (φ : Multiplicative ℤ →* MulAut (FreeGroup (Fin 1))) :
    ∃ R : FreeGroup (Fin 1) ⋊[φ] Multiplicative ℤ →* GL (Fin 3) ℚ,
      Function.Injective R := by
  let enc : FreeGroup (Fin 1) ≃* Multiplicative ℤ := FreeGroup.mulEquivIntOfUnique
  let gen : Multiplicative ℤ := Multiplicative.ofAdd 1
  let v := (enc (φ gen (enc.symm gen))).toAdd
  have hv : (v : ℚ) ≠ 0 := by
    intro hz
    have hz' : v = 0 := by exact_mod_cast hz
    have hh : enc (φ gen (enc.symm gen)) = 1 := by
      apply Multiplicative.toAdd.injective
      exact hz'
    have hh' : enc.symm gen = 1 :=
      (φ gen).injective (enc.injective (by simpa using hh))
    have hc := congrArg enc hh'
    simp [gen] at hc
  have hmul (x : FreeGroup (Fin 1)) :
      (enc (φ gen x)).toAdd = (enc x).toAdd * v := by
    have hx : (enc.symm gen) ^ (enc x).toAdd = x := by
      apply enc.injective
      rw [map_zpow, MulEquiv.apply_symm_apply, generator_zpow]
    conv_lhs => rw [← hx]
    rw [map_zpow, map_zpow]
    change (enc x).toAdd • v = _
    exact zsmul_eq_mul _ _
  let ρ := translations.comp enc.toMonoidHom
  let t := affineUnit (v : ℚ) 0 hv
  refine criterion_forward φ ρ (translations_injective.comp enc.injective) t ?_
    (intToUnits twoUnit) twoUnit_injective
  apply all_intertwining
  intro x
  change ρ (φ gen x) = t * ρ x * t⁻¹
  rw [eq_mul_inv_iff_mul_eq]
  apply Units.ext
  change affineMatrix 1 ((enc (φ gen x)).toAdd : ℚ) * affineMatrix (v : ℚ) 0 =
    affineMatrix (v : ℚ) 0 * affineMatrix 1 ((enc x).toAdd : ℚ)
  simp [hmul, mul_comm]

theorem rank_zero (φ : Multiplicative ℤ →* MulAut (FreeGroup (Fin 0))) :
    ∃ R : FreeGroup (Fin 0) ⋊[φ] Multiplicative ℤ →* GL (Fin 1) ℚ, Function.Injective R := by
  refine ⟨(Matrix.GeneralLinearGroup.scalar (Fin 1)).comp
    ((intToUnits twoUnit).comp SemidirectProduct.rightHom), ?_⟩
  intro x y h
  apply SemidirectProduct.ext
  · exact Subsingleton.elim _ _
  · apply twoUnit_injective
    apply Units.ext
    have h' := congrArg (fun a : GL (Fin 1) ℚ => a 0 0) h
    simpa using h'

end CyclicLinearity

#print axioms CyclicLinearity.criterion_forward
#print axioms CyclicLinearity.criterion_reverse
#print axioms CyclicLinearity.rank_zero
#print axioms CyclicLinearity.rank_one
#print axioms CyclicLinearity.all_intertwining
#print axioms CyclicLinearity.single_generator_over_extension
#print axioms CyclicLinearity.target_iff_generator
