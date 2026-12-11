-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.ObjectCodec.Decode
import Vive.Core.Reference.ObjectCodec.LayoutPath

namespace Vive.Core.Reference.ObjectCodec
open Interleaving.Objects (MemberByte)

variable {s t : ObjectShape} {i : Nat}

theorem Path.contains (p : Path s ids t off) (ok : aligned s) (read : MemberByte j t (base+off)) : MemberByte j s base := by
  induction p generalizing base with
  | root => exact read
  | step hit _ ih =>
    have mem := List.mem_of_getElem? hit
    exact member ok mem (ih (aligned_part ok mem) (by simpa [Nat.add_assoc] using read))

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
