# Chapter 18 — Dynamic Programming

*Functional Algorithms, Verified!* · Part IV · Advanced Design and Analysis Techniques · Page 189

## Lean 4

[DynamicProgramming.lean](DynamicProgramming.lean) · [Knuth.lean](Knuth.lean)

The state-passing memoization proofs cover Fibonacci and the Bellman–Ford recurrence, including detection of negative cycles that can reach the sink. Edge weights use integers with a top value for missing edges. The optimal search tree results use inclusive integer intervals. The Knuth module proves the quadrangle inequality, monotonicity of the greatest minimizing root and a quadratic bound on the number of candidate roots. The proof counts candidates, independently of implementation overhead. The implementation minimizes weighted path length and takes the greatest root among minimizers. This resolves the inconsistent description of argmin in the draft.

[Build and verification](../../VERIFICATION.md)

[Previous chapter](../17%20-%20Binomial%20Heaps/) · [All chapters](../README.md) · [Next chapter](../19%20-%20Amortized%20Analysis/)
