# Chapter 13 — Huffman's Algorithm

*Functional Algorithms, Verified!* · Part II · Search Trees · Page 151

## Lean 4

[Huffman.lean](Huffman.lean) · [HuffmanSwaps.lean](HuffmanSwaps.lean)

Theorem 13.7 (`huffman_optimum`) proves optimality among consistent trees with the same alphabet and frequencies. Zero weights are allowed. The implementation uses cached weights and the specification uses the weights of leaves. The main proof uses a length exchange argument with the integer Kraft equality. The separate symbol-exchange proofs in `HuffmanSwaps` cover Lemmas 13.1 and 13.4. The remaining structural lemmas and the optimality argument are in `Huffman`.

[Build and verification](../../VERIFICATION.md)

[Previous chapter](../12%20-%20Tries/) · [All chapters](../README.md) · [Next chapter](../14%20-%20Priority%20Queues/)
