# Inner twists of the generating automorphism

Composing the action of the cyclic generator with an inner automorphism of the kernel gives an isomorphic semidirect product. The isomorphism fixes the kernel and preserves projection to the cyclic group. In the new semidirect product it sends the old cyclic generator to the product of the twisting element and the new cyclic generator. [Lean source](InnerTwist.lean)

Faithful representations therefore exist over the same field and in the same dimension for the two actions. Their relationship is checked directly by transport along the isomorphism. The proof reuses the cyclic-generator intertwining lemma from the previous checkpoint. Lean 4.35.0 with --trust=0 checks the new declarations with propext, Classical.choice, and Quot.sound. [Existing replay](README.md)

Compile InnerTwist.lean after CyclicLinearity.lean when using the replay. The equivalence reduces the choice of representative in an outer automorphism class. The linearity question for general outer classes remains open. [Frozen target](https://github.com/lean4human/L4H-20261217-190149-B6CB-FiniteRankFreeByCyclicLinearity/blob/3b5e383898bea3c0d3d54bd93196f14b89fc1125/lean/targets/proposition/Target.lean)
