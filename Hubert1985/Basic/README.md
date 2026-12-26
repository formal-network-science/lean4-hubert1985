# General mathematics

Lemmas that say nothing about the paper or about network science, named as Mathlib would name them, so
that they can be contributed to Mathlib. They import only Mathlib and each other.

- `GroupTheory/PermExpect`: averages over the permutations of a finite type. A function of the images of
  finitely many distinct points averages to its mean over the injective choices of the images.
- `Combinatorics/FiberCount`: the maps between finite types with fibres of prescribed sizes. The
  permutations of the domain act transitively on them, and their number is a multinomial coefficient.
- `Probability/UniformOn`: probabilities and conditional probabilities of a uniform choice from a finite
  set, as proportions.
- `Statistics/LeastSquares`: the least-squares line of finitely many points, its slope, and the
  correlation as the geometric mean of two slopes.

Before adding one, search Mathlib and lean4-netsci (`NetworkScience/ForMathlib/`): a lemma that a
second repository of the collection needs moves up the tree, to the lowest hub above both
(lean4-netsci, docs/CONVENTIONS.md, Section 4).
