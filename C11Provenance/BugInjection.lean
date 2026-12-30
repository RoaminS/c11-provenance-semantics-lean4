module
public import C11Provenance.Model

@[expose] public section

namespace C11Provenance

theorem overflow_reason : mutant1SignedOverflow = .ub .signedOverflow := by decide
theorem overlap_reason : mutant2MemcpyOverlap = .ub .memcpyOverlap := by decide
theorem freed_reason : mutant3UseAfterFree = .ub .useAfterFree := by decide
theorem bounds_reason : mutant4CrossAllocOOB = .ub .outOfBounds := by decide

theorem overflow_rejected : ¬ isOk mutant1SignedOverflow := by
  rw [overflow_reason]
  exact id
theorem overlap_rejected : ¬ isOk mutant2MemcpyOverlap := by
  rw [overlap_reason]
  exact id
theorem freed_rejected : ¬ isOk mutant3UseAfterFree := by
  rw [freed_reason]
  exact id
theorem bounds_rejected : ¬ isOk mutant4CrossAllocOOB := by
  rw [bounds_reason]
  exact id

theorem rejected :
    ¬ isOk mutant1SignedOverflow ∧ ¬ isOk mutant2MemcpyOverlap ∧
    ¬ isOk mutant3UseAfterFree ∧ ¬ isOk mutant4CrossAllocOOB :=
  ⟨overflow_rejected, overlap_rejected, freed_rejected, bounds_rejected⟩

/-- The C loop writes the wrong bytes without calling memcpy. -/
def fixture (xs : List UInt8) : Mem := ⟨1, [⟨0, true, xs.map MemByte.byte⟩]⟩

def initial : Mem := fixture [10,20,30,40,50,60,70,80]

theorem loop_corruption :
    copyForward 5 initial ⟨0,2⟩ ⟨0,0⟩ = .ok (fixture [10,20,10,20,10,20,10,80]) ∧
    specSliceCopy initial ⟨0,2⟩ ⟨0,0⟩ 5 = .ok (fixture [10,20,10,20,30,40,50,80]) ∧
    copyForward 5 initial ⟨0,2⟩ ⟨0,0⟩ ≠ specSliceCopy initial ⟨0,2⟩ ⟨0,0⟩ 5 := by
  decide

/-- Match the 16-byte allocation, pre-free store and post-free load in C. -/
def freedRead : EvalRes MemByte :=
  let (m,p) := memInit.alloc 16
  match m.storeByte p (.byte 77) with
  | .ub r => .ub r
  | .ok t =>
    match t.free p with
    | .ub r => .ub r
    | .ok u => u.loadByte p

theorem freed_read_reason : freedRead = .ub .useAfterFree := by decide

theorem one_block_bounds :
    (memInit.alloc 8).1.storeByte ⟨0,8⟩ (.byte 99) = .ub .outOfBounds := by decide

end C11Provenance
