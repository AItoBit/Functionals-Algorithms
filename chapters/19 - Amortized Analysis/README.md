# Chapter 19 — Amortized Analysis

*Functional Algorithms, Verified!* · Part IV · Advanced Design and Analysis Techniques · Page 209

## Lean 4

[AmortizedAnalysis.lean](AmortizedAnalysis.lean)

The amortized charge uses real subtraction. The telescoping proof handles a sequence of state updates, and the plan model handles operations consuming two inputs. The binary counter has exact charge two per increment and a linear total bound from the empty counter.

[Build and verification](../../VERIFICATION.md)

[Previous chapter](../18%20-%20Dynamic%20Programming/) · [All chapters](../README.md) · [Next chapter](../20%20-%20Queues/)
