# Hibbard 1962 in Lean

A Lean 4 formalization of

> Thomas N. Hibbard, *Some Combinatorial Properties of Certain Trees With
> Applications to Searching and Sorting*, Journal of the ACM 9(1), 1962, 13-28.
> [doi:10.1145/321105.321108](https://doi.org/10.1145/321105.321108)

The paper introduced binary search trees under random insertion and deletion,
and the algorithm now called Hibbard deletion.

## What is proved

- **Theorem 1.** In the tree of a random sequence of `n` terms, the mean length of
  an unsuccessful search is `2(1/2 + 1/3 + ... + 1/(n+1))`, with the matching
  formula for successful searches.
- **Theorem 2.** Deleting a random element from the tree of a random sequence
  leaves a random tree: every shape keeps the probability it has for `n - 1` terms.
  As was found later, this does not extend to insertions made after the deletion.
- The logarithmic bounds (3), the deletion path length (4), the comparison count
  (7) of the sorting algorithm, and its `log2 n` storage bound.

The statements are in `Challenge.lean`, the proofs in `Solution.lean` and
`Hibbard1962/`. See `formalization.yaml` for scope and differences from the paper.

## How it was made

Statements and proofs were written by Claude Opus 5.6 (Anthropic), directed by
Thomas Nathaniel Hibbard, the author's son.

In memory of Thomas N. Hibbard (1929-2016).
