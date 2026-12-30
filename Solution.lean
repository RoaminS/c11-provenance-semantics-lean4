module
/- Copyright 2026 Romain Kocupyr.
SPDX-License-Identifier: Apache-2.0 -/
public import C11Provenance

@[expose] public section

namespace C11Provenance

/-- Theorem 1: Core C11-Prov execution is deterministic. -/
theorem step_deterministic (m : Mem) (c : Cmd) (r1 r2 : EvalRes Mem)
    (h1 : execCmd m c = r1) (h2 : execCmd m c = r2) : r1 = r2 := by
  exact deterministic m c r1 r2 h1 h2

/-- Theorem 2: Provenance isolation — storing via a pointer with provenance `p.prov`
never alters any distinct block `b2 ≠ p.prov`. -/
theorem provenance_isolation (m m' : Mem) (p : Ptr) (v : MemByte) (b2 : BlockId)
    (hne : b2 ≠ p.prov) (hstore : m.storeByte p v = EvalRes.ok m') :
    m'.findBlock b2 = m.findBlock b2 := by
  exact isolated b2 hne hstore

/-- Theorem 3: `checkedAddI32` is always UB-free and returns `some (a + b)` iff
`a + b` lies in `[I32_MIN, I32_MAX]`. -/
theorem checked_add_i32_sound_and_ub_free (a b : Int) :
    isOk (checkedAddI32 a b) ∧
    (checkedAddI32 a b = EvalRes.ok (some (a + b)) ↔ (I32_MIN ≤ a + b ∧ a + b ≤ I32_MAX)) := by
  exact addition a b

/-- Theorem 4: Overlap-safe `c11Memmove` refines the pure mathematical byte-slice copy
`specSliceCopy` whenever all block IDs in `m` are distinct and source/destination ranges
lie inside live blocks. -/
theorem memmove_refines_slice_copy (m : Mem) (dst src : Ptr) (n : Nat)
    (huniq : (m.blocks.map Block.id).Nodup)
    (hsrc : ∃ b, m.findBlock src.prov = some b ∧ b.live = true ∧ src.offset + n ≤ b.bytes.length)
    (hdst : ∃ b, m.findBlock dst.prov = some b ∧ b.live = true ∧ dst.offset + n ≤ b.bytes.length) :
    c11Memmove m dst src n = specSliceCopy m dst src n ∧ isOk (c11Memmove m dst src n) := by
  -- The stronger simulation below needs only first-match lookup.
  have _distinct := huniq
  exact move hsrc hdst

/-- Theorem 5 (BugInjection Disproofs): All 4 planted C11 UB mutants provably fail safety
in the formal semantics (`¬ isOk`), confirming non-vacuity and bug-catching power. -/
theorem bug_injection_all_four_disproved :
    ¬ isOk mutant1SignedOverflow ∧
    ¬ isOk mutant2MemcpyOverlap ∧
    ¬ isOk mutant3UseAfterFree ∧
    ¬ isOk mutant4CrossAllocOOB := by
  exact rejected

end C11Provenance
