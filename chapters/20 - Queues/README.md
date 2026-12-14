# Chapter 20 — Queues

*Functional Algorithms, Verified!* · Part IV · Advanced Design and Analysis Techniques · Page 213

## Lean 4

[Queues.lean](Queues.lean)

Both implementations refine a single FIFO specification. The first uses a pair of lists. The real-time version schedules incremental reversal, with an explicit invariant relating the pending work to the front and rear. The first-element observer returns an option on empty input. In the transition count, the final administrative step from `App 0` to `Done` is separate from the element moves.

[Build and verification](../../VERIFICATION.md)

[Previous chapter](../19%20-%20Amortized%20Analysis/) · [All chapters](../README.md) · [Next chapter](../21%20-%20Splay%20Trees/)
