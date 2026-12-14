# Chapter 8 — Red-Black Trees

*Functional Algorithms, Verified!* · Part II · Search Trees · Page 91

## Lean 4

[RedBlackSet.lean](RedBlackSet.lean) · [RedBlackTrees.lean](RedBlackTrees.lean)

The chapter covers color and black-height invariants, the logarithmic height bound, insertion, both deletion schemes, and Exercises 8.1–8.3. The update proofs establish balance.

**Figure 8.3.** `printed_join_counterexample` checks the failure of the printed black/black branch on two black singletons. The corrected branch uses a black right child before left repair. `join_ok` proves the resulting invariant.

The companion `RedBlackSet` module verifies the Chapter 6 set laws with both replacement-based deletion and deletion by joining.

[Build and verification](../../VERIFICATION.md)

[Previous chapter](../07%20-%202-3%20Trees/) · [All chapters](../README.md) · [Next chapter](../09%20-%20AVL%20Trees/)
