# Hibbard 1962 in Lean

A Lean 4 formalization of

> Thomas N. Hibbard, *Some Combinatorial Properties of Certain Trees With
> Applications to Searching and Sorting*, Journal of the ACM 9(1), 1962, 13-28.
> [doi:10.1145/321105.321108](https://doi.org/10.1145/321105.321108)

The paper analyses binary search trees under random insertion and deletion, and
gives the algorithm now called Hibbard deletion. Trees of this kind were studied
independently around the same time, for example by Windley (1960), whom the paper
credits with an expression equivalent to its equation (7).

## What is proved

- **Theorem 1**, equations (1) and (2) (`theorem1_open`, `theorem1_internal`). In
  the tree of a random sequence of `n` terms, the mean length of an unsuccessful
  search is `2(1/2 + 1/3 + ... + 1/(n+1))`, with the matching formula for
  successful searches.
- **Theorem 2**, equations (5) and (6) (`theorem2_open`, `theorem2_internal`).
  After deleting a random element, the mean search lengths are those for `n - 1`
  terms.
- **A random deletion leaves a random tree** (`theorem2_shape`). Every tree shape
  keeps the probability it has for `n - 1` terms. The paper does not state this
  separately; it is implicit in its proof of Theorem 2.
- **The two facts behind that proof.** Deleting in the tree matches a rule on
  sequences (`delete_seqTree`), and each resulting order arises in exactly `n^2`
  ways (`card_deleteSeq_eq`).
- **Equation (3)** (`meanOpen_bounds`): bounds by natural logarithms.
- **Equation (4)** (`meanDeletionPath_eq`): the mean length of the path inspected
  by a deletion.
- **The sorting algorithm of Section 2.2**: the mean number of comparisons,
  equation (7) (`mean_comparisons`); the worst case `n(n-1)/2`, reached by ascending
  and descending sequences (`comparisons_le`, `comparisons_of_sorted`); and the
  `log2 n` bound on auxiliary storage (`tableSize_le_log`).

## What is not proved

Section 2.1.3 of the paper also asserts that the formulas persist under random
insertions and deletions in any order. For keys in random relative order this is
false, as Knott (1975) and Jonassen and Knuth (1978) showed: after three
insertions, one deletion and one insertion, the balanced three-node tree has
probability 25/72 instead of 1/3. Theorem 2 is about a single deletion and is
unaffected.

The ALGOL 60 programs are not formalized. The sorting algorithm is modelled by its
recursion on subsequences. `formalization.yaml` lists every known difference from
the paper, including degenerate cases.

The statements are in `Challenge.lean`, the proofs in `Solution.lean` and
`Hibbard1962/`. `scripts/brute_force.py` checks
the paper's formulas for small `n` without Lean, and runs its sorting program.

## Earlier formalizations

In Isabelle/HOL, Eberl's
[Random_BSTs](https://isa-afp.org/entries/Random_BSTs.html) and
[Quick_Sort_Cost](https://isa-afp.org/entries/Quick_Sort_Cost.html) overlap
Theorem 1 and equation (7), and
[Randomised_BSTs](https://isa-afp.org/entries/Randomised_BSTs.html) treats a
different, randomised deletion algorithm.

## How it was made

Statements and proofs were written by Claude Opus 5.6 (Anthropic), directed by
Thomas Nathaniel Hibbard, the author's son.

In memory of Thomas N. Hibbard (1929-2016).
