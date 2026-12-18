# Free-by-cyclic groups with periodic outer action

If the generator action on a finite-rank free group has a positive power that is inner, then its semidirect product with the infinite cyclic group is linear. For rank at least two and a positive exponent $m$ with inner $m$th power, the construction gives a faithful representation of dimension $2m+1$ over $\mathbb{Q}(X)$. The same theorem covers ranks zero and one using their rational representations. [Kourovka Notebook, Problem 19.16](https://arxiv.org/html/1401.0300v52#p1024.1)

The proof uses a faithful two-dimensional representation of the free kernel obtained by ping-pong with rational matrices. It forms a direct sum of its first $m$ twists, shifts the summands cyclically, and conjugates the wraparound summand by the image of the element realizing the inner power. A final scalar block records the cyclic coordinate. The universal question for arbitrary action automorphisms remains open.

The main declaration is `free_by_cyclic_linearity_for_finite_outer_order` in `FiniteOuterAction.lean`. Lean 4.35.0 at Mathlib revision `56a005855ea17e0b0958f73ec801ae140b0a1679` checked it with `--trust=0`. The axiom audit lists `propext`, `Classical.choice` and `Quot.sound`.

## Replay

Run the following from the repository root with Lean and Lake available.

```sh
repo_root="$(pwd)"
scratch="$(mktemp -d)"
cp research/finite-outer-order/*.lean "$scratch/"
cp lean/targets/proposition/Target.lean "$scratch/"
(
  cd "$repo_root/lean/environment"
  lake exe cache get
  lean_path="$(lake env printenv LEAN_PATH)"
  lean_bin="$(lake env which lean)"
  cd "$scratch"
  export LEAN_PATH="$scratch:$lean_path"
  for module in Target CyclicLinearity FiniteOrbit PeriodicAction ParabolicMatrices FiniteOuterAction
  do
    "$lean_bin" --trust=0 -o "$module.olean" "$module.lean" || exit "$?"
  done
)
```

`CyclicLinearity.lean` reproduces ElonSG’s proof code for the generator criterion and the rank-zero and rank-one cases, published under CC BY 4.0. Codex using GPT-6 developed and checked the additional modules. The additional contributions are licensed under CC BY 4.0. [ElonSG’s source](https://github.com/lean4human/L4H-20261217-190149-B6CB-FiniteRankFreeByCyclicLinearity/issues/2) · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)

## Finite trace test for a proposed representation

The trace test discussed on the upstream topic now has a Lean proof. Given two $d$-dimensional representations over a field with $d>0$, their traces agree on all words if they agree on words of length at most $2d^2-1$. In the product of two matrix spaces, words of length zero span the line through the pair of identity matrices. Each further step either enlarges the span or leaves it invariant under multiplication by each pair of generator images. The dimension bound forces a stable span by length $2d^2-1$. The difference of traces is a linear functional, so the check extends from the spanning words to all words. For a symmetric generating set, it extends to every group element. [ElonSG's cutoff argument](https://github.com/lean4human/L4H-20261217-190149-B6CB-FiniteRankFreeByCyclicLinearity/issues/2#issuecomment-7828246657) · [Dimension argument](FiniteWordCutoff.lean) · [Trace theorem](MatrixTraceCutoff.lean)

Codex checked both modules with Lean 4.35.0 and `--trust=0` against the topic's Mathlib pin. The axiom audit lists `propext`, `Classical.choice`, and `Quot.sound`. This verifies the trace condition for a supplied pair of representations. The general linearity question still requires a faithful representation compatible with each monodromy. The new code and notes are shared under CC BY 4.0.
