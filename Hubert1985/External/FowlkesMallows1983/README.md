# Fowlkes, Mallows: the moments of the matching matrix

## Source

E. B. Fowlkes, C. L. Mallows, *A method for comparing two hierarchical clusterings*, Journal of the
American Statistical Association 78 (1983), 553-569, <https://doi.org/10.1080/01621459.1983.10478008>,
Appendix (p. 568).

## Statement

Two clusterings of `n` objects are independent, with the cluster sizes fixed at `a_i` and `b_j`, and
`m_{ij}` is the number of objects common to the `i`-th cluster of one and the `j`-th cluster of the
other. In `Moments.lean`, with `x^{(p)} = x (x - 1) ⋯ (x - p + 1)`:

- `hypergeometric_law`: the matrix `[m_{ij}]` has the generalized hypergeometric distribution; a matrix
  `t` with the row sums `a_i` and the column sums `b_j` has the probability
  `∏ a_i! ∏ b_j! / (n! ∏ t_{ij}!)`. The source cites Lancaster (1969) for it.
- `factorial_moment`: `E(m_{ij}^{(p)}) = a_i^{(p)} b_j^{(p)} / n^{(p)}`.
- `mean_T`: `E(∑ m_{ij}^{(2)}) = ∑ a_i^{(2)} ∑ b_j^{(2)} / n^{(2)}`.

## Proof

The source states the law and the factorial moments without a proof, and derives the mean from them,
as here. The proofs of the first two are the formalization's own. A random clustering with given cluster
sizes is a fixed one composed with a random permutation of the objects (`expect_eq_expect_perm`). For
the law, the clusterings with a given matrix are counted cluster by cluster. For the moments,
`m_{ij}^{(p)}` counts the `p`-tuples of distinct objects in the two clusters, and a random permutation
takes a given tuple to each tuple of distinct objects with the same probability.

## Use in the paper

The paper cites this source for Eq. (2) (p. 197), beside Hubert (1977) and Klastorin (1985), and for the
law of the table that a random permutation induces (pp. 210-211). The expected number of objects, and of
object pairs, in a cell are the cases `p = 1` and `p = 2` of the factorial moments.
