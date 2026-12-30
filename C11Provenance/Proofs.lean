module
public import C11Provenance.Semantics

@[expose] public section

namespace C11Provenance

variable {m t : Mem} {d s : Ptr} {n : Nat} {v : MemByte}

theorem snapshot (h : Fits m s n) :
    ∃ xs, readSlice n m s = .ok xs ∧ xs.length = n := by
  induction n generalizing s with
  | zero => exact ⟨[], rfl, rfl⟩
  | succ k ih =>
    obtain ⟨x, hx⟩ := h.read
    obtain ⟨xs, hr, hl⟩ := ih (h.sub 1 k (by omega))
    unfold shift at hr
    exact ⟨x :: xs, by simp [readSlice, hx, hr], by simp [hl]⟩

theorem readFrame (hs : m.storeByte d v = .ok t)
    (sep : ∀ i < n, s.prov ≠ d.prov ∨ d.offset ≠ s.offset + i) :
    readSlice n t s = readSlice n m s := by
  induction n generalizing s with
  | zero => rfl
  | succ k ih =>
    have e := frame (q := s) hs (sep 0 (by omega))
    have f := ih (s := shift s 1) (by
      intro i hi
      simpa only [shift, Nat.add_assoc, Nat.add_comm 1] using sep (i+1) (by omega))
    unfold shift at f
    simp only [readSlice, e, f]

theorem readLast {xs : List MemByte} (hr : readSlice n m s = .ok xs)
    (hl : m.loadByte (shift s n) = .ok v) :
    readSlice (n+1) m s = .ok (xs ++ [v]) := by
  induction n generalizing s xs with
  | zero =>
    simp [readSlice] at hr
    subst xs
    rw [shift_zero] at hl
    simp [readSlice, hl]
  | succ k ih =>
    cases he : m.loadByte s with
    | ub r => simp [readSlice, he] at hr
    | ok x =>
      cases ht : readSlice k m (shift s 1) with
      | ub r =>
        unfold shift at ht
        simp [readSlice, he, ht] at hr
      | ok ys =>
        have f := ih ht (by rw [shift_step]; exact hl)
        unfold shift at ht f
        simp [readSlice, he, ht] at hr
        subst xs
        rw [readSlice, he]
        simp only [f, List.cons_append]

/-- Bubble the last store past the entire prefix using the two-store diamond. -/
theorem writeLast (xs : List MemByte) (h : Fits m d (xs.length+1))
    (hs : m.storeByte (shift d xs.length) v = .ok t) :
    writeSlice m d (xs ++ [v]) = writeSlice t d xs := by
  induction xs generalizing m d t with
  | nil =>
    simp only [List.length_nil, shift_zero] at hs
    simp [writeSlice, hs]
  | cons x xs ih =>
    obtain ⟨u,w,z,hu,hw,hz,hz'⟩ := diamond (n := xs.length) h x v
    rw [List.length_cons, hw] at hs
    cases hs
    have e := ih (m := u) (d := shift d 1) (t := z)
      ((h.keep hu).sub 1 (xs.length+1) (by simp only [List.length_cons]; omega)) (by rw [shift_step]; exact hz)
    unfold shift at e
    simp only [List.cons_append, writeSlice, hu, hz', e]

theorem forward (src : Fits m s n) (dst : Fits m d n)
    (dir : ¬ (d.prov = s.prov ∧ d.offset > s.offset)) :
    ∃ t, copyForward n m d s = .ok t ∧ specSliceCopy m d s n = .ok t := by
  induction n generalizing m d s with
  | zero => exact ⟨m, rfl, rfl⟩
  | succ k ih =>
    obtain ⟨x, hx⟩ := src.read
    obtain ⟨u, hu⟩ := dst.write x
    have a := src.sub 1 k (by omega)
    have b := dst.sub 1 k (by omega)
    have rf := readFrame (s := shift s 1) (n := k) hu (by
      intro i _
      by_cases he : s.prov = d.prov
      · have ho : d.offset ≤ s.offset := le_of_not_gt fun h => dir ⟨he.symm, h⟩
        right
        simp only [shift]
        omega
      · exact Or.inl he)
    obtain ⟨t, hc, hw⟩ := ih (a.keep hu) (b.keep hu) (by
      simpa [shift] using dir)
    obtain ⟨xs, hr, _⟩ := snapshot a
    unfold specSliceCopy at hw
    rw [rf, hr] at hw
    unfold shift at hc hw hr
    refine ⟨t, ?_, ?_⟩
    · simp only [copyForward, hx, hu, hc]
    · simp only [specSliceCopy, readSlice, hx, hr, writeSlice, hu]
      exact hw

theorem backward (src : Fits m s n) (dst : Fits m d n) (dir : d.offset > s.offset) :
    ∃ t, copyBackward n m d s = .ok t ∧ specSliceCopy m d s n = .ok t := by
  induction n generalizing m with
  | zero => exact ⟨m, rfl, rfl⟩
  | succ k ih =>
    obtain ⟨x, hx⟩ := (src.sub k 1 (by omega)).read
    obtain ⟨u, hu⟩ := (dst.sub k 1 (by omega)).write x
    have a : Fits m s k := src.sub 0 k (by omega)
    have b : Fits m d k := dst.sub 0 k (by omega)
    obtain ⟨t, hc, hw⟩ := ih (a.keep hu) (b.keep hu)
    obtain ⟨xs, hr, len⟩ := snapshot a
    have rf := readFrame (s := s) (n := k) hu (by
      intro i hi
      right
      simp only [shift]
      omega)
    have last := readLast hr hx
    have wr := writeLast (m := m) (t := u) (d := d) (v := x) xs
      (by rw [len]; exact dst) (by rw [len]; exact hu)
    unfold specSliceCopy at hw
    rw [rf, hr] at hw
    refine ⟨t, ?_, ?_⟩
    · unfold shift at hx hu
      simp only [copyBackward, hx, hu, hc]
    · simp only [specSliceCopy, last, wr]
      exact hw

/-- Only the first matching block is read. The simulation also works on duplicate IDs. -/
theorem move (src : Fits m s n) (dst : Fits m d n) :
    c11Memmove m d s n = specSliceCopy m d s n ∧ isOk (c11Memmove m d s n) := by
  unfold c11Memmove
  split
  next h =>
      obtain ⟨t, hc, hw⟩ := backward src dst h.2
      rw [hc, hw]
      exact ⟨rfl, True.intro⟩
  next h =>
      obtain ⟨t, hc, hw⟩ := forward src dst h
      rw [hc, hw]
      exact ⟨rfl, True.intro⟩

end C11Provenance
