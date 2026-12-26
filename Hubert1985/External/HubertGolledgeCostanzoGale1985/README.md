# Hubert, Golledge, Costanzo, Gale: the expectation of the triple cross product

## Source

L. J. Hubert, R. G. Golledge, C. M. Costanzo, N. Gale, *Order-dependent measures of correspondence for
comparing proximity matrices and related structures*, in *Measuring the Unmeasurable*, eds. P. Nijkamp
and H. Leitner, Martinus Nijhoff, The Hague (1985), as Hubert and Arabie cite it. The chapter was not
read: the statement is the one that the paper uses, over triples of distinct objects, a condition that
the paper omits on p. 215, and for all matrices.

## Statement

`expect_tripleProduct`, in `Expectation.lean`: for all square matrices `P` and `Q` on the objects and a
random permutation `ψ`, the sum over the triples of distinct objects of
`sign(p_{rs} - p_{rt}) sign(q_{ψ(r)ψ(s)} - q_{ψ(r)ψ(t)})` has the expectation 0.

## Proof

The formalization's own: exchanging the last two objects of a triple changes the sign of its order
information, and a random permutation takes the triple and the exchanged one to the same law.

## Use in the paper

Section 4.1 (p. 215): `Con - Dis` is already corrected for chance (`Hubert1985.expect_con_sub_dis`).
