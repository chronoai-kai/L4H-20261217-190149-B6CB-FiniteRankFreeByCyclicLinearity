import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace FiniteWordCutoff

open Module

variable {K V I : Type*} [Field K] [AddCommGroup V] [Module K V]

def wordValue (step : I → V →ₗ[K] V) (seed : V) (word : List I) : V :=
  word.foldr (fun i v => step i v) seed

def wordsAtMost (step : I → V →ₗ[K] V) (seed : V) (n : ℕ) : Set V :=
  {v | ∃ word : List I, word.length ≤ n ∧ wordValue step seed word = v}

def wordSpan (step : I → V →ₗ[K] V) (seed : V) (n : ℕ) : Submodule K V :=
  Submodule.span K (wordsAtMost step seed n)

theorem wordSpan_mono (step : I → V →ₗ[K] V) (seed : V) :
    Monotone (wordSpan step seed) := by
  intro a b hab
  apply Submodule.span_mono
  rintro _ ⟨word, hword, rfl⟩
  exact ⟨word, hword.trans hab, rfl⟩

private theorem wordSpan_zero (step : I → V →ₗ[K] V) (seed : V) :
    wordSpan step seed 0 = K ∙ seed := by
  have same : wordsAtMost step seed 0 = {seed} := by
    ext v
    constructor
    · rintro ⟨word, hword, rfl⟩
      have eq : word = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hword)
      subst word
      simp [wordValue]
    · intro hv
      rw [Set.mem_singleton_iff] at hv
      exact ⟨[], Nat.le_refl 0, hv.symm⟩
  exact congrArg (Submodule.span K) same

private theorem step_mem_wordSpan_succ (step : I → V →ₗ[K] V) (seed : V) (n : ℕ)
    (i : I) {v : V} (hv : v ∈ wordSpan step seed n) :
    step i v ∈ wordSpan step seed (n + 1) := by
  have h : v ∈ Submodule.span K (wordsAtMost step seed n) := hv
  refine Submodule.span_induction (p := fun x _ => step i x ∈ wordSpan step seed (n + 1))
    ?_ ?_ ?_ ?_ h
  · rintro _ ⟨word, bound, rfl⟩
    apply Submodule.subset_span
    exact ⟨i :: word, Nat.succ_le_succ bound, rfl⟩
  · simp
  · intro x y _ _ hx hy
    simpa only [map_add] using add_mem hx hy
  · intro r x _ hx
    simpa only [map_smul] using Submodule.smul_mem (wordSpan step seed (n + 1)) r hx

private theorem all_words_mem_of_stable (step : I → V →ₗ[K] V) (seed : V) (n : ℕ)
    (stable : wordSpan step seed n = wordSpan step seed (n + 1)) :
    ∀ word, wordValue step seed word ∈ wordSpan step seed n := by
  intro word
  induction word with
  | nil => exact Submodule.subset_span ⟨[], Nat.zero_le n, rfl⟩
  | cons i word ih =>
    rw [stable]
    exact step_mem_wordSpan_succ step seed n i ih

private theorem stable_below_finrank [FiniteDimensional K V]
    (step : I → V →ₗ[K] V) {seed : V} (nonzero : seed ≠ 0) :
    ∃ n < finrank K V, wordSpan step seed n = wordSpan step seed (n + 1) := by
  by_contra! noStable
  have rankLower (n : ℕ) (bound : n ≤ finrank K V) :
      n + 1 ≤ finrank K (wordSpan step seed n) := by
    induction n with
    | zero =>
      rw [wordSpan_zero, finrank_span_singleton nonzero]
    | succ n ih =>
      have lt : n < finrank K V := by omega
      have strict : wordSpan step seed n < wordSpan step seed (n + 1) :=
        lt_of_le_of_ne (wordSpan_mono step seed (Nat.le_succ n)) (noStable n lt)
      have increase := Submodule.finrank_lt_finrank_of_lt strict
      have prev := ih (by omega)
      omega
  have lower := rankLower (finrank K V) le_rfl
  have upper := (wordSpan step seed (finrank K V)).finrank_le
  omega

/-- Words through dimension minus one span all vectors reached from a nonzero seed. -/
theorem wordValue_mem_cutoff [FiniteDimensional K V]
    (step : I → V →ₗ[K] V) {seed : V} (nonzero : seed ≠ 0) (word : List I) :
    wordValue step seed word ∈ wordSpan step seed (finrank K V - 1) := by
  obtain ⟨n, hn, stable⟩ := stable_below_finrank step nonzero
  exact wordSpan_mono step seed (by omega) (all_words_mem_of_stable step seed n stable word)

/-- To check a linear functional on every word, it suffices to check words
through dimension minus one. -/
theorem vanishes_on_words_of_cutoff [FiniteDimensional K V]
    (step : I → V →ₗ[K] V) {seed : V} (nonzero : seed ≠ 0) (observe : V →ₗ[K] K)
    (tested : ∀ word, word.length ≤ finrank K V - 1 → observe (wordValue step seed word) = 0)
    (word : List I) : observe (wordValue step seed word) = 0 := by
  have intoKer : wordSpan step seed (finrank K V - 1) ≤ LinearMap.ker observe :=
    Submodule.span_le.mpr (by rintro _ ⟨w, h, rfl⟩; exact tested w h)
  exact intoKer (wordValue_mem_cutoff step nonzero word)

end FiniteWordCutoff

#print axioms FiniteWordCutoff.wordValue_mem_cutoff
#print axioms FiniteWordCutoff.vanishes_on_words_of_cutoff
