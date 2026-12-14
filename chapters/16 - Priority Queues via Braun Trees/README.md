# Chapter 16 — Priority Queues via Braun Trees

*Functional Algorithms, Verified!* · Part III · Priority Queues · Page 173

## Lean 4

[BraunPriorityQueue.lean](BraunPriorityQueue.lean)

Insertion, root replacement and deletion of the minimum preserve the Braun shape and heap order. The proofs account for element multiplicity, the nonempty precondition for minimum queries, and the logarithmic update bounds. This module imports the array representation from Chapter 11.

[Build and verification](../../VERIFICATION.md)

[Previous chapter](../15%20-%20Leftist%20Heaps/) · [All chapters](../README.md) · [Next chapter](../17%20-%20Binomial%20Heaps/)
