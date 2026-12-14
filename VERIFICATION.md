# Verifying the Lean chapters

The source is the April 4, 2021 draft of *Functional Algorithms, Verified!* by Tobias Nipkow and coauthors. The Lean files follow the book's chapter numbering. Each chapter README links to its source files and describes the results and any corrections to the draft.

## Build

Use Lean 4.24.0 and the Mathlib revision pinned in `lakefile.toml` and `lake-manifest.json`. From the repository root, run

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

For a single chapter, use its module name, for example `lake build Sorting`. Chapter 3 has separate modules for the main algorithm, exercises and time analysis.

## What the checks cover

The build checks definitions, termination and proofs. The audit imports the chapter modules and traverses the dependencies of all their theorem declarations using the same Lean traversal as `#print axioms`. It rejects new axioms and dependencies outside `propext`, `Classical.choice` and `Quot.sound`. The displayed counts include compiler-generated lemmas. They do not measure how many textbook results are covered.

Running times refer to explicit step or comparison counts in the draft. Numerical examples are separate from proofs quantified over all inputs. For operations with preconditions, such as selecting an element or taking the minimum, read the hypotheses of the theorem together with the definition.
