# Trust and scope

## Formal boundary
Lean 4.36.0 checks terms against the definitions in `C11Provenance/Model.lean`.
The separate challenge restates those definitions and specifies five targets.
The comparator checks their types. Only `propext`, `Classical.choice` and
`Quot.sound` are permitted. Challenge placeholders are outside the solution imports.
Trust the kernel, its build toolchain and execution host, the chosen definitions,
and the comparator and audit infrastructure for the reported correspondence.
The recorded comparator run fell back to unsandboxed execution because bubblewrap
was unavailable. Its result assumes trusted inputs and an uncompromised host.
Mathlib is pinned at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

## Kernel claims
Command results are functional. A successful byte store preserves other block lookups.
Checked addition on mathematical integers succeeds with an optional in-range sum.
For distinct IDs and live in-bounds slices, directional move returns the whole
snapshot-copy state without UB. The proof also covers symbolic and uninitialized cells.
Four fixed calls yield overflow, overlapping memcpy, freed write and bounds errors.
Additional examples cover corrupt forward copy, freed read and one-block overflow.
Concrete witnesses exercise both overlap directions and distinct allocations.

## Executable evidence
Clang, sanitizer runtimes, Rust, Python and the test host are trusted for test reports.
Three rows match Lean witness statements by text with zero padding.
The other 13,553 rows use a Python oracle independent of Lean execution. No compiler,
FFI, C source translation or binary refinement theorem connects the two.
Tests compare all output bytes and checked results on valid inputs with writable output.
C assumes integer pointer order within a contiguous object. Cross-object traversal
order can differ. The C null-output guard and unchanged output on failure are extra.
Ring buffer and TLV are driver smoke tests only. Sanitizer output is host dependent.
The faulty forward loop has defined byte operations and fails a value check.
It differs from the rejected overlapping memcpy operation in the sealed model.

## Limits and antecedents
This sequential block fragment omits pointer reconstruction, address exposure,
general C evaluation, concurrency, type aliasing, hardware and floating point.
A load can return an uninitialized cell. No global allocator invariant is assumed.
The model draws on [CompCert memory](https://compcert.org/doc/html/compcert.common.Memory.html)
and [Cerberus](https://www.cl.cam.ac.uk/techreports/UCAM-CL-TR-981.pdf).
It does not implement full PNVI-ae-udi, ISO/IEC TS 6010 or all of C11/C23.
