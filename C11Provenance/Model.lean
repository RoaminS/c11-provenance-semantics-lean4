module
/- Copyright 2026 Romain Kocupyr.
SPDX-License-Identifier: Apache-2.0 -/
public import Mathlib

@[expose] public section

namespace C11Provenance

/-- Allocation identifier (unique provenance tag per live or freed object). -/
abbrev BlockId := Nat

/-- Byte-level memory cell in Core C11-Prov (`PNVI-ae-udi` / CompCert block model). -/
inductive MemByte where
  | uninit : MemByte
  | byte : UInt8 → MemByte
  | ptrByte : BlockId → Nat → Nat → MemByte
  deriving DecidableEq, Repr

/-- A pointer carries explicit provenance (`prov`), block offset, and optional validity flag. -/
structure Ptr where
  prov : BlockId
  offset : Nat
  deriving DecidableEq, Repr

/-- A single memory allocation block with explicit liveness and byte array. -/
structure Block where
  id : BlockId
  live : Bool
  bytes : List MemByte
  deriving DecidableEq, Repr

/-- Flat memory state: explicit block table + monotonic fresh block counter. -/
structure Mem where
  nextId : BlockId
  blocks : List Block
  deriving DecidableEq, Repr

/-- Explicit C11 Undefined Behavior classification. -/
inductive UBReason where
  | signedOverflow : UBReason
  | outOfBounds : UBReason
  | useAfterFree : UBReason
  | provenanceViolation : UBReason
  | memcpyOverlap : UBReason
  | uninitRead : UBReason
  deriving DecidableEq, Repr

/-- Evaluation outcome: either concrete result or explicit Undefined Behavior. -/
inductive EvalRes (α : Type) where
  | ok : α → EvalRes α
  | ub : UBReason → EvalRes α
  deriving DecidableEq, Repr

def I32_MIN : Int := -2147483648
def I32_MAX : Int := 2147483647

def Mem.findBlock (m : Mem) (bid : BlockId) : Option Block :=
  m.blocks.find? (fun b => b.id == bid)

def Mem.replaceBlock (m : Mem) (nb : Block) : Mem :=
  { m with blocks := m.blocks.map (fun b => if b.id == nb.id then nb else b) }

def Mem.alloc (m : Mem) (n : Nat) : Mem × Ptr :=
  let bid := m.nextId
  let blk : Block := { id := bid, live := true, bytes := List.replicate n MemByte.uninit }
  ({ nextId := bid + 1, blocks := m.blocks ++ [blk] }, { prov := bid, offset := 0 })

def Mem.free (m : Mem) (p : Ptr) : EvalRes Mem :=
  match m.findBlock p.prov with
  | none => EvalRes.ub UBReason.provenanceViolation
  | some blk =>
    if !blk.live then EvalRes.ub UBReason.useAfterFree
    else if p.offset != 0 then EvalRes.ub UBReason.provenanceViolation
    else EvalRes.ok (m.replaceBlock { blk with live := false })

def Mem.loadByte (m : Mem) (p : Ptr) : EvalRes MemByte :=
  match m.findBlock p.prov with
  | none => EvalRes.ub UBReason.provenanceViolation
  | some blk =>
    if !blk.live then EvalRes.ub UBReason.useAfterFree
    else
      match blk.bytes[p.offset]? with
      | none => EvalRes.ub UBReason.outOfBounds
      | some cell => EvalRes.ok cell

def Mem.storeByte (m : Mem) (p : Ptr) (v : MemByte) : EvalRes Mem :=
  match m.findBlock p.prov with
  | none => EvalRes.ub UBReason.provenanceViolation
  | some blk =>
    if !blk.live then EvalRes.ub UBReason.useAfterFree
    else if p.offset < blk.bytes.length then
      EvalRes.ok (m.replaceBlock { blk with bytes := blk.bytes.set p.offset v })
    else
      EvalRes.ub UBReason.outOfBounds

/-- PNVI-ae-udi pointer offset: never changes provenance, checks one-past-the-end bound. -/
def Mem.ptrAdd (m : Mem) (p : Ptr) (delta : Nat) : EvalRes Ptr :=
  match m.findBlock p.prov with
  | none => EvalRes.ub UBReason.provenanceViolation
  | some blk =>
    if !blk.live then EvalRes.ub UBReason.useAfterFree
    else if p.offset + delta ≤ blk.bytes.length then
      EvalRes.ok { prov := p.prov, offset := p.offset + delta }
    else
      EvalRes.ub UBReason.outOfBounds

/-- Raw C11 signed 32-bit addition: triggers UB on overflow. -/
def c11SignedAdd (a b : Int) : EvalRes Int :=
  let s := a + b
  if I32_MIN ≤ s ∧ s ≤ I32_MAX then EvalRes.ok s
  else EvalRes.ub UBReason.signedOverflow

/-- Verified checked_add_i32 model: computes in wide Int, never returns UB. -/
def checkedAddI32 (a b : Int) : EvalRes (Option Int) :=
  let s := a + b
  if I32_MIN ≤ s ∧ s ≤ I32_MAX then EvalRes.ok (some s)
  else EvalRes.ok none

/-- Check whether two ranges `[o1, o1+n)` and `[o2, o2+n)` in the same block overlap. -/
def rangesOverlap (p1 p2 : Ptr) (n : Nat) : Bool :=
  decide (p1.prov = p2.prov ∧ n > 0 ∧ p1.offset < p2.offset + n ∧ p2.offset < p1.offset + n)

/-- C11 `memcpy`: triggers UB if ranges overlap; otherwise copies byte-by-byte. -/
def copyForward : Nat → Mem → Ptr → Ptr → EvalRes Mem
  | 0, m, _, _ => EvalRes.ok m
  | k + 1, m, dst, src =>
    match m.loadByte src with
    | EvalRes.ub r => EvalRes.ub r
    | EvalRes.ok b =>
      match m.storeByte dst b with
      | EvalRes.ub r => EvalRes.ub r
      | EvalRes.ok m' =>
        copyForward k m' { dst with offset := dst.offset + 1 } { src with offset := src.offset + 1 }

def copyBackward : Nat → Mem → Ptr → Ptr → EvalRes Mem
  | 0, m, _, _ => EvalRes.ok m
  | k + 1, m, dst, src =>
    match m.loadByte { src with offset := src.offset + k } with
    | EvalRes.ub r => EvalRes.ub r
    | EvalRes.ok b =>
      match m.storeByte { dst with offset := dst.offset + k } b with
      | EvalRes.ub r => EvalRes.ub r
      | EvalRes.ok m' => copyBackward k m' dst src

def c11Memcpy (m : Mem) (dst src : Ptr) (n : Nat) : EvalRes Mem :=
  if rangesOverlap dst src n then EvalRes.ub UBReason.memcpyOverlap
  else copyForward n m dst src

/-- Overlap-safe `vc_safe_memmove` model. -/
def c11Memmove (m : Mem) (dst src : Ptr) (n : Nat) : EvalRes Mem :=
  if dst.prov = src.prov ∧ dst.offset > src.offset then
    copyBackward n m dst src
  else
    copyForward n m dst src

/-- Pure mathematical specification of byte-slice copy (snapshot then write). -/
def readSlice : Nat → Mem → Ptr → EvalRes (List MemByte)
  | 0, _, _ => EvalRes.ok []
  | k + 1, m, p =>
    match m.loadByte p with
    | EvalRes.ub r => EvalRes.ub r
    | EvalRes.ok b =>
      match readSlice k m { p with offset := p.offset + 1 } with
      | EvalRes.ub r => EvalRes.ub r
      | EvalRes.ok rest => EvalRes.ok (b :: rest)

def writeSlice : Mem → Ptr → List MemByte → EvalRes Mem
  | m, _, [] => EvalRes.ok m
  | m, p, b :: rest =>
    match m.storeByte p b with
    | EvalRes.ub r => EvalRes.ub r
    | EvalRes.ok m' => writeSlice m' { p with offset := p.offset + 1 } rest

def specSliceCopy (m : Mem) (dst src : Ptr) (n : Nat) : EvalRes Mem :=
  match readSlice n m src with
  | EvalRes.ub r => EvalRes.ub r
  | EvalRes.ok snap => writeSlice m dst snap

/-- Small-step command syntax for Core C11-Prov. -/
inductive Cmd where
  | nop : Cmd
  | writeByte : Ptr → UInt8 → Cmd
  | freePtr : Ptr → Cmd
  | memcpyCmd : Ptr → Ptr → Nat → Cmd
  | memmoveCmd : Ptr → Ptr → Nat → Cmd
  | signedAddCmd : Int → Int → Cmd
  deriving DecidableEq, Repr

def execCmd (m : Mem) : Cmd → EvalRes Mem
  | Cmd.nop => EvalRes.ok m
  | Cmd.writeByte p v => m.storeByte p (MemByte.byte v)
  | Cmd.freePtr p => m.free p
  | Cmd.memcpyCmd d s n => c11Memcpy m d s n
  | Cmd.memmoveCmd d s n => c11Memmove m d s n
  | Cmd.signedAddCmd a b =>
    match c11SignedAdd a b with
    | EvalRes.ok _ => EvalRes.ok m
    | EvalRes.ub r => EvalRes.ub r

def isOk {α : Type} : EvalRes α → Prop
  | EvalRes.ok _ => True
  | EvalRes.ub _ => False

def memInit : Mem := { nextId := 0, blocks := [] }

/-- BugInjection Mutant 1: C11 signed overflow INT32_MAX + 1. -/
def mutant1SignedOverflow : EvalRes Mem :=
  execCmd memInit (Cmd.signedAddCmd I32_MAX 1)

/-- BugInjection Mutant 2: Overlapping `memcpy` on dst = base + 2, src = base, n = 5. -/
def mutant2MemcpyOverlap : EvalRes Mem :=
  let (m1, p) := memInit.alloc 8
  execCmd m1 (Cmd.memcpyCmd { p with offset := 2 } p 5)

/-- BugInjection Mutant 3: Use-after-free write after `free`. -/
def mutant3UseAfterFree : EvalRes Mem :=
  let (m1, p) := memInit.alloc 8
  match execCmd m1 (Cmd.freePtr p) with
  | EvalRes.ub r => EvalRes.ub r
  | EvalRes.ok m2 => execCmd m2 (Cmd.writeByte p 77)

/-- BugInjection Mutant 4: Out-of-bounds provenance escape beyond block 0 into offset 8. -/
def mutant4CrossAllocOOB : EvalRes Mem :=
  let (m1, p0) := memInit.alloc 8
  let (m2, _) := m1.alloc 8
  execCmd m2 (Cmd.writeByte { p0 with offset := 8 } 99)

end C11Provenance
