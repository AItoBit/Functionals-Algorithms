# Chapter 7 — 2-3 Trees

*Functional Algorithms, Verified!* · Part II · Search Trees · Page 81

## Lean 4

[TwoThreeSet.lean](TwoThreeSet.lean) · [TwoThreeTrees.lean](TwoThreeTrees.lean)

The update proofs establish completeness and adjusted heights for insertion, deletion and the five repair operations. The bottom-up conversion preserves inorder, produces a complete tree and costs at most `3n + 4`. Exercise 7.1 proves the maximal node count. The companion `TwoThreeSet` proves search and update semantics and shows that finite update histories agree with unbalanced search trees.

**Counting convention.** A 3-node stores two keys. `complete_size_ne_two` refutes the informal assertion on p. 82 when size means internal nodes. `exists_complete_with_keys` proves the statement for key counts. The conversion cost uses the step on p. 89 and unit base costs where Appendix B.3 repeats an equation.

[Build and verification](../../VERIFICATION.md)

[Previous chapter](../06%20-%20Abstract%20Data%20Types/) · [All chapters](../README.md) · [Next chapter](../08%20-%20Red-Black%20Trees/)
