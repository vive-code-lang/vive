-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.ObjectCodec.Decode

namespace Vive.Core.Reference.ObjectCodec
open Interleaving.Objects (MemberByte)

/-- Follow declaration-order positions through records and arrays.
    The accumulated offset is relative to the original object. -/
inductive Path : ObjectShape → List Nat → ObjectShape → Nat → Prop
  | root : Path s [] s 0
  | step (field : (parts s)[i]? = some (child, k)) (tail : Path child ids target shift) :
      Path s (i :: ids) target (k + shift)

variable {s t u : ObjectShape} {i : Nat}

theorem Path.then (p : Path s ids t a) (q : Path t js u b) : Path s (ids ++ js) u (a+b) := by
  induction p with
  | root => simpa using q
  | step hit _ ih => simpa [Nat.add_assoc] using Path.step hit (ih q)

theorem Path.form (p : Path s ids t off) (ok : aligned s) : aligned t ∧ off + t.layout.size ≤ s.layout.size := by
  induction p with
  | root => exact ⟨ok, by simp⟩
  | step hit _ ih =>
    have mem := List.mem_of_getElem? hit
    obtain ⟨shape, inner⟩ := ih (aligned_part ok mem)
    have outer := ((geometry ok).2.part mem).2
    exact ⟨shape, by omega⟩

theorem Path.contains (p : Path s ids t off) (ok : aligned s) (read : MemberByte j t (base+off)) : MemberByte j s base := by
  induction p generalizing base with
  | root => exact read
  | step hit _ ih =>
    have mem := List.mem_of_getElem? hit
    exact member ok mem (ih (aligned_part ok mem) (by simpa [Nat.add_assoc] using read))

theorem Path.item (h : i < n) : Path (.array n s) [i] s (i*s.layout.size) := by
  have hit : (parts (.array n s))[i]? = some (s,i*s.layout.size) := by simp [parts, h]
  exact .step hit .root

theorem Image.part (item : Image kind src s base v) (ix : (parts s)[i]? = some (t,k)) :
    ∃ xs x, v = .record xs ∧ xs[i]? = some x ∧ Image kind src t (base+k) x := by
  cases item with
  | scalar => simp [parts] at ix
  | @fields _ vals _ many len each =>
    have bound : i < vals.length := len ▸ (List.getElem?_eq_some_iff.mp ix).1
    have present := getElem?_pos vals i bound
    exact ⟨vals, _, rfl, present, each t k _ (paired.mpr ⟨i, ix, present⟩)⟩

theorem field_lookup {vs : List Value} (slot : vs[i]? = some x) : readFields (.record vs) (i::rest) = readFields x rest := by
  simp [readFields, slot]

/-- The bytes at the offset obtained by the path represent the
    same value as the interpreter's ordinary nested field lookup. -/
theorem Path.load (p : Path s ids t k) (parent : Image kind src s base v) :
    ∃ x, readFields v ids = .ok x ∧ Image kind src t (base+k) x := by
  induction p generalizing base v with
  | root => exact ⟨v, rfl, parent⟩
  | step ix _ ih =>
    obtain ⟨_, _, rfl, sel, child⟩ := parent.part ix
    obtain ⟨x, read, expected⟩ := ih child
    exact ⟨x, (field_lookup sel).trans read, by simpa [Nat.add_assoc] using expected⟩

theorem Path.decoded {data : ByteArray} (p : Path s ids t k) (layout : aligned s) (fit : base+s.layout.size ≤ data.size)
    (parent : readObject s data base = some v) :
    ∃ x, readFields v ids = .ok x ∧ readObject t data (base+k) = some x := by
  obtain ⟨x, read, encoded⟩ := p.load (representation layout fit parent)
  exact ⟨x, read, Stored.decoded encoded⟩

end Vive.Core.Reference.ObjectCodec
