module
public import C11Provenance.Model

@[expose] public section

namespace C11Provenance

theorem deterministic (m : Mem) (c : Cmd) (r₁ r₂ : EvalRes Mem)
    (h₁ : execCmd m c = r₁) (h₂ : execCmd m c = r₂) : r₁ = r₂ :=
  h₁.symm.trans h₂

theorem addition (a b : Int) :
    isOk (checkedAddI32 a b) ∧
    (checkedAddI32 a b = EvalRes.ok (some (a+b)) ↔ I32_MIN ≤ a+b ∧ a+b ≤ I32_MAX) := by
  by_cases h : I32_MIN ≤ a+b ∧ a+b ≤ I32_MAX <;> simp [checkedAddI32, h, isOk]

variable {m t : Mem} {p q : Ptr} {b : Block} {n i j : Nat} {v : MemByte}

theorem foundId {k : BlockId} (h : m.findBlock k = some b) : b.id = k := by
  unfold Mem.findBlock at h
  have hh := List.find?_some h
  exact eq_of_beq hh

theorem otherBlock (m : Mem) (b : Block) (k : BlockId) (h : k ≠ b.id) :
    (m.replaceBlock b).findBlock k = m.findBlock k := by
  simp only [Mem.findBlock, Mem.replaceBlock]
  induction m.blocks with
  | nil => rfl
  | cons a xs ih =>
    by_cases ha : a.id = b.id
    · have hbk : (b.id == k) = false := beq_eq_false_iff_ne.mpr h.symm
      simp only [List.map_cons, ha, beq_self_eq_true, ite_true, List.find?, hbk, ih]
    · have skip : (if a.id == b.id then b else a) = a := by simp [ha]
      rw [List.map_cons, skip]
      simp only [List.find?, ih]

theorem updatedBlock {k : BlockId} (h : m.findBlock k = some b)
    (c : Block) (hc : c.id = k) : (m.replaceBlock c).findBlock k = some c := by
  unfold Mem.findBlock at *
  simp only [Mem.replaceBlock]
  revert h
  induction m.blocks with
  | nil => simp
  | cons a xs ih =>
    intro h
    by_cases ha : a.id = k
    · simp only [List.map_cons, hc, ha, beq_self_eq_true, ite_true, List.find?]
    · have hak : (a.id == k) = false := beq_eq_false_iff_ne.mpr ha
      simp only [List.find?, hak] at h
      have skip : (if a.id == c.id then c else a) = a := by simp [hc, ha]
      rw [List.map_cons, skip]
      simp only [List.find?, hak]
      exact ih h

theorem overwrite (m : Mem) (a b : Block) (h : a.id = b.id) :
    (m.replaceBlock a).replaceBlock b = m.replaceBlock b := by
  unfold Mem.replaceBlock
  simp only [List.map_map]
  congr 2
  funext x
  by_cases hx : x.id = b.id <;> simp [h, hx]

def put (m : Mem) (b : Block) (i : Nat) (v : MemByte) : Mem :=
  m.replaceBlock { b with bytes := b.bytes.set i v }

theorem storeEq (hf : m.findBlock p.prov = some b) (hl : b.live = true)
    (hi : p.offset < b.bytes.length) (x : MemByte) :
    m.storeByte p x = .ok (put m b p.offset x) := by
  simp [Mem.storeByte, hf, hl, hi, put]

theorem stored (h : m.storeByte p v = .ok t) :
    ∃ a, m.findBlock p.prov = some a ∧ t = put m a p.offset v := by
  cases hf : m.findBlock p.prov with
  | none => simp [Mem.storeByte, hf] at h
  | some a =>
    refine ⟨a, rfl, ?_⟩
    cases hl : a.live <;> by_cases hi : p.offset < a.bytes.length <;>
      simp [Mem.storeByte, hf, hl, hi, put] at h ⊢
    exact h.symm

theorem isolated (k : BlockId) (hne : k ≠ p.prov) (h : m.storeByte p v = .ok t) :
    t.findBlock k = m.findBlock k := by
  obtain ⟨a, hf, rfl⟩ := stored h
  apply otherBlock
  change k ≠ a.id
  rwa [foundId hf]

theorem frame (h : m.storeByte p v = .ok t)
    (sep : q.prov ≠ p.prov ∨ p.offset ≠ q.offset) :
    t.loadByte q = m.loadByte q := by
  by_cases he : q.prov = p.prov
  · have hn := sep.resolve_left (not_not.mpr he)
    obtain ⟨a, hf, rfl⟩ := stored h
    have hu := updatedBlock hf { a with bytes := a.bytes.set p.offset v } (foundId (b := a) hf)
    simp only [Mem.loadByte, he, put, hu, hf, List.getElem?_set_ne hn]
  · simp only [Mem.loadByte, isolated _ he h]

def shift (p : Ptr) (i : Nat) : Ptr := ⟨p.prov, p.offset + i⟩

@[simp] theorem shift_zero (p : Ptr) : shift p 0 = p := rfl

theorem shift_step (p : Ptr) (i : Nat) : shift (shift p 1) i = shift p (i+1) := by
  simp [shift, Nat.add_assoc, Nat.add_comm 1]

def Fits (m : Mem) (p : Ptr) (n : Nat) : Prop :=
  ∃ a, m.findBlock p.prov = some a ∧ a.live = true ∧ p.offset + n ≤ a.bytes.length

theorem Fits.sub (h : Fits m p n) (i j : Nat) (hij : i+j ≤ n) :
    Fits m (shift p i) j := by
  obtain ⟨a, hf, hl, hb⟩ := h
  exact ⟨a, hf, hl, by simp only [shift]; omega⟩

theorem Fits.keep (h : Fits m q n) (hs : m.storeByte p v = .ok t) : Fits t q n := by
  obtain ⟨a, hf, hl, hb⟩ := h
  by_cases he : q.prov = p.prov
  · obtain ⟨c, hc, rfl⟩ := stored hs
    rw [he, hc] at hf
    have hca := Option.some.inj hf
    subst a
    refine ⟨{ c with bytes := c.bytes.set p.offset v }, ?_, hl, by simpa using hb⟩
    rw [he]
    exact updatedBlock hc _ (foundId (b := c) hc)
  · exact ⟨a, (isolated _ he hs).trans hf, hl, hb⟩

theorem Fits.read (h : Fits m p (n+1)) : ∃ x, m.loadByte p = .ok x := by
  obtain ⟨a, hf, hl, hb⟩ := h
  have hi : p.offset < a.bytes.length := by omega
  exact ⟨a.bytes[p.offset], by simp [Mem.loadByte, hf, hl, List.getElem?_eq_getElem hi]⟩

theorem Fits.write (h : Fits m p (n+1)) (x : MemByte) :
    ∃ u, m.storeByte p x = .ok u := by
  obtain ⟨a, hf, hl, hb⟩ := h
  exact ⟨_, storeEq hf hl (by omega) x⟩

/-- Two distinct updates to the destination commute as whole memory states. -/
theorem diamond (h : Fits m p (n+2)) (x y : MemByte) :
    ∃ u w z, m.storeByte p x = .ok u ∧ m.storeByte (shift p (n+1)) y = .ok w ∧
      u.storeByte (shift p (n+1)) y = .ok z ∧ w.storeByte p x = .ok z := by
  obtain ⟨a, hf, hl, hb⟩ := h
  let i := p.offset
  let j := p.offset + (n+1)
  have hi : i < a.bytes.length := by unfold i; omega
  have hj : j < a.bytes.length := by unfold j; omega
  have ne : i ≠ j := by unfold i j; omega
  let a₁ := { a with bytes := a.bytes.set i x }
  let a₂ := { a with bytes := a.bytes.set j y }
  have f₁ : (m.replaceBlock a₁).findBlock (shift p (n+1)).prov = some a₁ :=
    updatedBlock hf a₁ (foundId (b := a) hf)
  have f₂ := updatedBlock hf a₂ (foundId (b := a) hf)
  have g₁ := storeEq (p := shift p (n+1)) f₁ hl (by simpa [a₁, shift, j] using hj) y
  have g₂ : (m.replaceBlock a₂).storeByte p x = .ok (put (m.replaceBlock a₂) a₂ i x) :=
    storeEq f₂ hl (by simpa [a₂, i] using hi) x
  refine ⟨_, _, _, storeEq (p := p) hf hl hi x, storeEq (p := shift p (n+1)) hf hl hj y, g₁, ?_⟩
  change (m.replaceBlock a₂).storeByte p x = .ok (put (m.replaceBlock a₁) a₁ j y)
  rw [g₂]
  unfold put
  rw [overwrite m a₂ { a₂ with bytes := a₂.bytes.set i x } rfl,
      overwrite m a₁ { a₁ with bytes := a₁.bytes.set j y } rfl]
  simp only [a₁, a₂, List.set_comm x y ne]

end C11Provenance
