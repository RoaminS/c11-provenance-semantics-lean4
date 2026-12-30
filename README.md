# Byte moves with allocation identity

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25813928.svg)](https://doi.org/10.5281/zenodo.25813928)

What goes wrong if a five-byte move from offset 0 to offset 2 always runs forward?
Starting with `10 20 30 40 50 60 70 80`, the loop produces
`10 20 10 20 10 20 10 80`. A snapshot gives `10 20 10 20 30 40 50 80`.
`C11Provenance.loop_corruption` checks the difference.

## Reproduce the executable checks

From the repository root with Python 3.10+, Clang with ASan and UBSan, and Rust 2021 support, run

```sh
python3 -I -B deliverable/differential_check.py
```

The runner compiles the freestanding C11 primitives and hosted drivers, then a Rust reference.
It checks 12,529 valid same-buffer layouts of size 32 and 1,024 seeded random vectors
including 512 split-buffer cases. Three more rows check the concrete statements in
`NonVacuity.lean`, padding each three-byte block with 29 untouched zeros. Each row compares the signed sum result and both full buffers
against Python. Seed 20261230 fixes the byte data and operands. Four negative programs
must produce the expected overflow, corruption, use-after-free and bounds diagnostics.

## Read the proof

In a provisioned Lean 4.36.0 environment, run `lake build && lake comparator --config comparator.json`.
The comparator configuration selects the five declarations in `Solution.lean`.
Build the challenge and solution separately as Lake targets because their names coincide.
The challenge contains five intentional placeholders. Its definitions mirror the model.

* `Semantics.lean` proves determinism, checked addition, isolation and store commutation.
* `Proofs.lean` preserves unread bytes and moves the final store across a prefix.
  The result equals snapshot copy on the entire memory, including untouched blocks.
* `BugInjection.lean` distinguishes overlapping memcpy UB from a wrong forward loop.
* `NonVacuity.lean` supplies live ranges, successful stores and concrete results.

See [TRUST.md](TRUST.md) for the separation between proofs and tests and the links to
CompCert and Cerberus. The formalized language is a sequential allocation-tagged fragment.

## Toolchain & Comparator Verification

- **Lean toolchain:** `leanprover/lean4:v4.36.0`
- **Pinned Mathlib4 commit:** `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (`fc4f59e5` in `lake-manifest.json`)
- **Kernel check:** run `lake build && lake comparator --config comparator.json` from the repository root.
- **Specification surface:** `Challenge.lean` deliberately contains five `sorry` theorem stubs (zero `sorry` in definitions and zero `sorry` in `Solution.lean` or any proof module); permitted axioms are strictly `[propext, Classical.choice, Quot.sound]`.

## Related Formalizations & References

- [CompCert](https://compcert.org/) (Leroy, CACM 2009) — block-offset C memory model in Coq/Rocq.
- [Cerberus / PNVI-ae-udi](https://doi.org/10.1145/3290380) (Memarian et al., POPL 2019) — C pointer provenance semantics.
- [`rdevshp/c_operational_semantics_lean4`](https://github.com/rdevshp/c_operational_semantics_lean4) — Lean 4 port of CompCert C front-end semantics.
- [`google-deepmind/code-verification`](https://github.com/google-deepmind/code-verification) — `lake comparator` + `BugInjection` verification architecture.
- [Verina](https://arxiv.org/abs/2505.23135) — verified code generation benchmark in Lean 4.
