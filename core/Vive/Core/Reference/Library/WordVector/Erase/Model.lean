-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordVector.Cursor.Buffer
import Vive.Core.Reference.Library.WordVector.Mutate

/-! Truncation and clear select a prefix. Ordered removal publishes a
    word and joins its two neighbors in the original sequence. -/
namespace Vive.Core.Reference.Library.WordVector

namespace Erase
open Adapter

inductive Operation where | remove | truncate | clear
  deriving DecidableEq

def Operation.name : Operation → String | .remove => "remove" | .truncate => "truncate" | .clear => "clear"
def Operation.all : List Operation := [.remove,.truncate,.clear]
def Operation.arity : Operation → Arity | .clear => .zero | _ => .one
def Operation.pos (q : Operation) (r : Request) : UInt64 := if q = .clear then 0 else r.a
def Operation.ok (q : Operation) (r : Request) := decide (q ≠ .remove ∨ r.a.toNat < r.vec.len)
def Operation.observe (q : Operation) (r : Request) :=
  if q = .remove ∧ q.ok r then r.vec.get r.a.toNat else 0
def Operation.updated (q : Operation) (r : Request) :=
  if q = .remove then
    if q.ok r then r.vec.erase r.a.toNat else r.vec
  else r.vec.front (q.pos r).toNat

def Operation.units (q : Operation) (r : Request) :=
  r.vec.len - ((q.pos r).toNat + if q = .remove then 1 else 0)

def Operation.spec (q : Operation) (r : Request) :=
  r.call q.arity (some (q.updated r)) (q.ok r) (q.observe r) r.mem (q.units r)

abbrev Certificate (p : Checked) (proc : CheckedProc) (q : Operation) := Mutation q.arity q.spec p proc

theorem Operation.retained (q : Operation) (r : Request) :
    (q.updated r).Valid ∧ (q.updated r).cap = r.vec.cap := by
  unfold updated
  split
  · split
    · exact ⟨r.valid.erase _,rfl⟩
    · exact ⟨r.valid,rfl⟩
  · exact ⟨r.valid.front _,rfl⟩

theorem removed (r : Request) (hit : r.a.toNat < r.vec.len) :
    let v := Operation.remove.updated r
    Operation.remove.ok r ∧ Operation.remove.observe r = r.vec.get r.a.toNat ∧ v.len = r.vec.len-1 ∧
      v.items.toList = r.vec.items.toList.take r.a.toNat ++ r.vec.items.toList.drop (r.a.toNat+1) := by
  simp [Operation.ok,Operation.observe,Operation.updated,hit,Buffer.erase_len hit,Buffer.erase_items]

theorem refused (r : Request) (bad : r.vec.len ≤ r.a.toNat) :
    Operation.remove.ok r = false ∧ Operation.remove.updated r = r.vec ∧ Operation.remove.observe r = 0 := by
  simp [Operation.ok,Operation.observe,Operation.updated,Nat.not_lt.mpr bad]

end Erase

end Vive.Core.Reference.Library.WordVector
