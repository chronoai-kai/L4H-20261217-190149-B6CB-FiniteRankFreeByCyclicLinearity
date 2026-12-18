import FiniteWordCutoff
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional

namespace FiniteWordCutoff

open Module

variable {K I : Type*} [Field K] {d : ℕ}

abbrev Mat (K : Type*) (d : ℕ) := Matrix (Fin d) (Fin d) K

private def pairStep (a b : I → Mat K d) (i : I) :
    Mat K d × Mat K d →ₗ[K] Mat K d × Mat K d :=
  (LinearMap.mulLeft K (a i)).prodMap (LinearMap.mulLeft K (b i))

private def traceDifference (K : Type*) [Field K] (d : ℕ) :
    Mat K d × Mat K d →ₗ[K] K :=
  ((Matrix.traceLinearMap (Fin d) K K).comp (LinearMap.fst K _ _)) -
    ((Matrix.traceLinearMap (Fin d) K K).comp (LinearMap.snd K _ _))

private theorem pairWord (a b : I → Mat K d) (word : List I) :
    wordValue (pairStep a b) (1, 1) word = ((word.map a).prod, (word.map b).prod) := by
  induction word with
  | nil => rfl
  | cons i word ih =>
    change pairStep a b i (wordValue (pairStep a b) (1, 1) word) =
      ((a i :: word.map a).prod, (b i :: word.map b).prod)
    rw [ih]
    rfl

/-- To compare traces of two matrix word representations of dimension d,
it suffices to compare words of length at most 2d² − 1. -/
theorem matrix_trace_eq_of_cutoff (positive : 0 < d) (a b : I → Mat K d)
    (tested : ∀ word : List I, word.length ≤ 2 * (d*d) - 1 →
      Matrix.trace (word.map a).prod = Matrix.trace (word.map b).prod)
    (word : List I) :
    Matrix.trace (word.map a).prod = Matrix.trace (word.map b).prod := by
  have seed_nonzero : ((1, 1) : Mat K d × Mat K d) ≠ 0 := by
    intro h
    let i : Fin d := ⟨0, positive⟩
    have atEntry := congrArg (fun pair : Mat K d × Mat K d => pair.1 i i) h
    simp at atEntry
  have dimension : finrank K (Mat K d × Mat K d) = 2 * (d*d) := by
    simp [Module.finrank_prod, Module.finrank_matrix, Mat, two_mul]
  have allWords := vanishes_on_words_of_cutoff (pairStep a b) seed_nonzero
    (traceDifference K d) ?_ word
  · rw [pairWord] at allWords
    exact sub_eq_zero.mp allWords
  · intro w hw
    rw [dimension] at hw
    rw [pairWord]
    exact sub_eq_zero.mpr (tested w hw)

/-- The same cutoff applies to two group representations when every element
is a word in the chosen generators. A symmetric generating set suffices. -/
theorem group_trace_eq_of_cutoff {G : Type*} [Group G] (positive : 0 < d)
    (generators : I → G) (words : ∀ g : G, ∃ word : List I, (word.map generators).prod = g)
    (ρ σ : G →* Mat K d)
    (tested : ∀ word : List I, word.length ≤ 2 * (d*d) - 1 →
      Matrix.trace (ρ (word.map generators).prod) = Matrix.trace (σ (word.map generators).prod))
    (g : G) : Matrix.trace (ρ g) = Matrix.trace (σ g) := by
  obtain ⟨word, rfl⟩ := words g
  simp_rw [map_list_prod, List.map_map]
  exact matrix_trace_eq_of_cutoff positive (ρ ∘ generators) (σ ∘ generators)
    (fun w hw => by simpa only [map_list_prod, List.map_map] using tested w hw) word

end FiniteWordCutoff

#print axioms FiniteWordCutoff.matrix_trace_eq_of_cutoff
#print axioms FiniteWordCutoff.group_trace_eq_of_cutoff
