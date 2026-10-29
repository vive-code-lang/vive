import Vive.Values.CopyBytes
import Vive.Memory

/-! Composition of field stores over disjoint borrowed byte views. -/
namespace Vive.Values.CopyBytes
open Reference

private theorem set_size (b : ByteArray) (j : Nat) (x : UInt8) : (b.set! j x).size = b.size := by
  cases b with | mk a => simp [ByteArray.set!,ByteArray.size,Array.set!_eq_setIfInBounds]

private theorem set_other (b : ByteArray) {i j : Nat} (valid : i < b.size) (diff : i ≠ j) (x : UInt8) :
    (b.set! j x)[i]! = b[i]! := by
  rw [getElem!_pos _ _ (by simpa [set_size] using valid),getElem!_pos b i valid]
  cases b with | mk a =>
    have ok : i < a.size := valid
    change (a.set! j x)[i]'(by simpa [Array.set!_eq_setIfInBounds] using ok) = a[i]'ok
    simpa [Array.set!_eq_setIfInBounds] using Array.getElem_setIfInBounds_ne (xs := a) (a := x) ok diff.symm

private theorem write_size (b : ByteArray) (start n : Nat) (f : Nat → UInt8) :
    (writeBytes b start f n).size = b.size := by
  induction n <;> simp_all [writeBytes,set_size]

private theorem write_outside (b : ByteArray) (start n i : Nat) (f : Nat → UInt8)
    (valid : i < b.size) (away : i < start ∨ start+n ≤ i) :
    (writeBytes b start f n)[i]! = b[i]! := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [writeBytes,set_other _ (by simpa [write_size] using valid) (by omega)]
    exact ih (by omega)

private theorem write_congr (b : ByteArray) {f g : Nat → UInt8}
    (same : ∀ j < n, f j = g j) : writeBytes b start f n = writeBytes b start g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [writeBytes,writeBytes,ih (fun j h => same j (by omega)),same n (by omega)]

private theorem write_append (b : ByteArray) (f : Nat → UInt8) :
    writeBytes (writeBytes b start f n) (start+n) (fun j => f (n+j)) k =
      writeBytes b start f (n+k) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [writeBytes,ih,Nat.add_assoc]

/-- The reference host region contains the declared view. -/
structure Backed (m : Memory) (v : ByteView) : Prop where
  region : v.region < m.regions.size
  extent : v.start + v.length ≤ m.regions[v.region]!.size

def Separated (a b : ByteView) :=
  a.region ≠ b.region ∨ a.start + a.length ≤ b.start ∨ b.start + b.length ≤ a.start

/-- A successful nonempty bulk transfer uses two disjoint spans from its
    admitted loans. This is the separation premise of the snapshot equations. -/
theorem separated_of_disjoint {a b : ByteView} (ha : 0 < a.length) (hb : 0 < b.length)
    (apart : Vive.Memory.Span.disjoint ⟨a.region,a.start,a.length⟩ ⟨b.region,b.start,b.length⟩) :
    Separated a b := by
  change a.region ≠ b.region ∨ a.length = 0 ∨ b.length = 0 ∨
    a.start + a.length ≤ b.start ∨ b.start + b.length ≤ a.start at apart
  unfold Separated
  omega

private theorem region_same (regions : Array ByteArray) (valid : j < regions.size) (b : ByteArray) :
    (regions.set! j b)[j]! = b := by
  rw [Array.set!_eq_setIfInBounds,getElem!_pos _ _ (by simpa using valid)]
  apply Array.getElem_setIfInBounds_self

private theorem region_other (regions : Array ByteArray) (valid : i < regions.size) (diff : i ≠ j) (b : ByteArray) :
    (regions.set! j b)[i]! = regions[i]! := by
  rw [Array.set!_eq_setIfInBounds,getElem!_pos _ _ (by simpa using valid),getElem!_pos regions i valid]
  exact Array.getElem_setIfInBounds_ne valid diff.symm

private theorem source_byte (sv : Backed m src) (dv : Backed m dst) (sep : Separated src dst)
    (written : pos+n ≤ dst.length) (read : j < src.length) :
    (copyField src dst m pos n).regions[src.region]![src.start+j]! =
      m.regions[src.region]![src.start+j]! := by
  by_cases diff : src.region ≠ dst.region
  · simp only [copyField,region_other _ sv.region diff]
  · have same := Classical.not_not.mp diff
    have valid : src.start+j < m.regions[dst.region]!.size := by
      rw [←same]
      have := sv.extent
      omega
    rw [same]
    simp only [copyField,region_same _ dv.region]
    apply write_outside _ _ _ _ _ valid
    rcases sep with apart | before | after
    · contradiction
    · left; omega
    · right; omega

/-- Under actual view separation, a second checked field sees the original
    source bytes. Its stores extend exactly the same contiguous prefix. -/
theorem copy_append (sv : Backed m src) (dv : Backed m dst) (sep : Separated src dst)
    (inSrc : pos+n+k ≤ src.length) (inDst : pos+n+k ≤ dst.length) :
    copyField src dst (copyField src dst m pos n) (pos+n) k = copyField src dst m pos (n+k) := by
  let current := copyField src dst m pos n
  let original := m.regions[src.region]!
  let base := m.regions[dst.region]!
  let first := fun j => original[src.start+pos+j]!
  let data := writeBytes base (dst.start+pos) first n
  have target : current.regions[dst.region]! = data := region_same m.regions dv.region data
  have same (j : Nat) (hj : j < k) :
      current.regions[src.region]![src.start+(pos+n)+j]! = first (n+j) := by
    simpa [current,first,original,Nat.add_assoc] using
      (source_byte (pos := pos) (n := n) (j := pos+n+j) sv dv sep (by omega) (by omega))
  have tail : writeBytes data (dst.start+(pos+n)) (fun j => current.regions[src.region]![src.start+(pos+n)+j]!) k =
      writeBytes base (dst.start+pos) first (n+k) := by
    rw [write_congr data same,←Nat.add_assoc]
    exact write_append base first
  change { current with regions := current.regions.set! dst.region (writeBytes current.regions[dst.region]!
    (dst.start+(pos+n)) (fun j => current.regions[src.region]![src.start+(pos+n)+j]!) k) } = _
  rw [target,tail]
  simp [current,copyField,first,base,original,Array.set!_eq_setIfInBounds]

theorem Backed.after_copy {v : ByteView} (h : Backed m v) (dv : Backed m dst) :
    Backed (copyField src dst m pos n) v := by
  constructor
  · simpa [copyField, Array.set!_eq_setIfInBounds] using h.region
  · by_cases same : v.region = dst.region
    · simp only [copyField,same,region_same _ dv.region,write_size]
      exact same ▸ h.extent
    · simpa only [copyField,region_other _ h.region same] using h.extent

theorem copy_empty (dv : Backed m dst) : copyField src dst m pos 0 = m := by
  have actual : m.regions[dst.region]! = m.regions[dst.region]'dv.region := getElem!_pos m.regions dst.region dv.region
  simp [copyField,writeBytes,actual,Array.set!_eq_setIfInBounds,Array.setIfInBounds,dv.region]

/-- Scalar field writes in order, including the tail and the original short-buffer exit. -/
inductive Fields (src dst : ByteView) (layout : ByteLayout) :
    Nat → Nat → Nat → Memory → Nat → Bool → Memory → Prop where
  | empty : Fields src dst layout pos 0 cap m 0 true m
  | byteRefused (nonzero : 0 < n) (short : n < layout.bytes) :
      Fields src dst layout pos n 0 m 0 false m
  | byte (short : n+1 < layout.bytes)
      (tail : Fields src dst layout (pos+1) n cap (copyField src dst m pos 1) k ok final) :
      Fields src dst layout pos (n+1) (cap+1) m (k+1) ok final
  | wordRefused (inside : layout.bytes ≤ n) (short : cap < layout.bytes) :
      Fields src dst layout pos n cap m 0 false m
  | word (tail : Fields src dst layout (pos+layout.bytes) n cap
        (copyField src dst m pos layout.bytes) k ok final) :
      Fields src dst layout pos (n+layout.bytes) (cap+layout.bytes) m (k+layout.bytes) ok final

private theorem Fields.steps (f : Fields s d layout pos n cap initial k ok final) :
    Steps layout.bytes n cap k ok := by
  induction f with
  | empty => exact .empty _
  | byteRefused nz small => exact .byteRefused nz small
  | byte small _ ih => exact .byte small ih
  | wordRefused h small => exact .wordRefused h small
  | word _ ih => exact .word ih

private theorem Steps.bounds (h : Steps width n cap k ok) : k ≤ n ∧ k ≤ cap := by
  induction h <;> omega

theorem committed_bounds (positive : 0 < width) : committed width n cap ≤ n ∧ committed width n cap ≤ cap :=
  (steps_exist positive n cap).bounds

/-- For a short copy, one word at each end covers exactly the requested range.
    The overlap between those two destination stores receives the same bytes. -/
theorem two_ends_cover (fits : width ≤ n) (short : n ≤ 2*width) :
    i < width ∨ (n-width ≤ i ∧ i < n) ↔ i < n := by omega

/-- The final memory of the scalar field sequence equals one copy from the
    incoming source. This also covers disjoint windows of the same region. -/
theorem Fields.snapshot (f : Fields src dst layout pos n cap initial k ok final)
    (sv : Backed initial src) (dv : Backed initial dst) (sep : Separated src dst)
    (inSrc : pos+n ≤ src.length) (inDst : pos+cap ≤ dst.length) :
    final = copyField src dst initial pos k := by
  induction f with
  | empty | byteRefused | wordRefused => exact (copy_empty dv).symm
  | byte small tail ih =>
    have bound := tail.steps.bounds
    rw [ih (sv.after_copy dv) (dv.after_copy dv) (by omega) (by omega)]
    simpa [Nat.add_comm 1] using copy_append sv dv sep (n := 1) (k := _) (by omega) (by omega)
  | word tail ih =>
    have bound := tail.steps.bounds
    rw [ih (sv.after_copy dv) (dv.after_copy dv) (by omega) (by omega)]
    simpa only [Nat.add_comm layout.bytes _] using copy_append sv dv sep (n := layout.bytes) (k := _) (by omega) (by omega)

/-- A bounded byte loop saves its last read in a word. For disjoint source
    and destination slices, one snapshot preserves both that read and memory. -/
theorem Fields.copy_last_byte (steps : Fields src dst .u8 0 n n initial n true before)
    (sv : Backed initial src) (dv : Backed initial dst) (sep : Separated src dst)
    (inSrc : n+1 ≤ src.length) (inDst : n+1 ≤ dst.length) :
    (copyField src dst before n 1, before.regions[src.region]![src.start+n]!) =
    (copyField src dst initial 0 (n+1), initial.regions[src.region]![src.start+n]!) := by
  rw [steps.snapshot sv dv sep (by omega) (by omega)]
  apply Prod.ext
  · simpa using copy_append sv dv sep (pos := 0) (n := n) (k := 1) (by omega) (by omega)
  · exact source_byte sv dv sep (by omega) (by omega)

/-- Every scalar count schedule has a corresponding sequence of field stores. -/
theorem Steps.fields (steps : Steps layout.bytes n cap k ok) (pos : Nat) (initial : Memory) :
    ∃ final, Fields src dst layout pos n cap initial k ok final := by
  induction steps generalizing pos initial with
  | empty => exact ⟨initial,.empty⟩
  | byteRefused nz small => exact ⟨initial,.byteRefused nz small⟩
  | wordRefused fits short => exact ⟨initial,.wordRefused fits short⟩
  | byte short _ ih =>
    obtain ⟨final,tail⟩ := ih (pos+1) (copyField src dst initial pos 1)
    exact ⟨final,.byte short tail⟩
  | word _ ih =>
    obtain ⟨final,tail⟩ := ih (pos+layout.bytes) (copyField src dst initial pos layout.bytes)
    exact ⟨final,.word tail⟩

/-- The same memory and ordinary outcome on either termination path. -/
theorem Fields.outcome (f : Fields src dst layout pos n cap initial k ok final)
    (sv : Backed initial src) (dv : Backed initial dst) (sep : Separated src dst)
    (inSrc : pos+n ≤ src.length) (inDst : pos+cap ≤ dst.length) :
    ok = decide (n ≤ cap) ∧ final = copyField src dst initial pos (committed layout.bytes n cap) := by
  have positive : 0 < layout.bytes := by cases layout <;> decide
  obtain ⟨eq,count⟩ := f.steps.result positive
  exact ⟨count,eq ▸ f.snapshot sv dv sep inSrc inDst⟩

end Vive.Values.CopyBytes
