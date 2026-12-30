module
public import C11Provenance.Proofs

@[expose] public section

namespace C11Provenance

def exampleMem : Mem :=
  ⟨2, [⟨0,true,[.byte 10,.byte 20,.byte 30]⟩, ⟨1,true,[.byte 40,.byte 50,.byte 60]⟩]⟩

theorem step_witness :
    ∃ m c r₁ r₂, execCmd m c = r₁ ∧ execCmd m c = r₂ := by
  exact ⟨exampleMem, .signedAddCmd I32_MAX 1, .ub .signedOverflow, .ub .signedOverflow,
    by decide, by decide⟩

theorem store_witness :
    ∃ (m t : Mem) (p : Ptr) (v : MemByte) (k : BlockId), k ≠ p.prov ∧ m.storeByte p v = .ok t ∧
      m.findBlock k ≠ none ∧ m ≠ t := by
  refine ⟨exampleMem, ⟨2, [⟨0,true,[.byte 99,.byte 20,.byte 30]⟩,
    ⟨1,true,[.byte 40,.byte 50,.byte 60]⟩]⟩, ⟨0,0⟩, .byte 99, 1, ?_⟩
  decide

theorem add_witness :
    checkedAddI32 I32_MAX 0 = .ok (some I32_MAX) ∧
    checkedAddI32 I32_MAX 1 = .ok none ∧ checkedAddI32 I32_MIN (-1) = .ok none := by
  decide

theorem live_ranges :
    (exampleMem.blocks.map Block.id).Nodup ∧
    Fits exampleMem ⟨0,0⟩ 2 ∧ Fits exampleMem ⟨0,1⟩ 2 ∧ Fits exampleMem ⟨1,0⟩ 2 := by
  refine ⟨by decide, ⟨⟨0,true,[.byte 10,.byte 20,.byte 30]⟩, ?_⟩,
    ⟨⟨0,true,[.byte 10,.byte 20,.byte 30]⟩, ?_⟩,
    ⟨⟨1,true,[.byte 40,.byte 50,.byte 60]⟩, ?_⟩⟩ <;> decide

theorem selected_moves :
    c11Memmove exampleMem ⟨0,1⟩ ⟨0,0⟩ 2 =
      .ok ⟨2,[⟨0,true,[.byte 10,.byte 10,.byte 20]⟩,⟨1,true,[.byte 40,.byte 50,.byte 60]⟩]⟩ ∧
    c11Memmove exampleMem ⟨0,0⟩ ⟨0,1⟩ 2 =
      .ok ⟨2,[⟨0,true,[.byte 20,.byte 30,.byte 30]⟩,⟨1,true,[.byte 40,.byte 50,.byte 60]⟩]⟩ ∧
    c11Memmove exampleMem ⟨1,0⟩ ⟨0,0⟩ 2 =
      .ok ⟨2,[⟨0,true,[.byte 10,.byte 20,.byte 30]⟩,⟨1,true,[.byte 10,.byte 20,.byte 60]⟩]⟩ ∧
    c11Memmove exampleMem ⟨0,3⟩ ⟨1,3⟩ 0 = .ok exampleMem := by decide

end C11Provenance
