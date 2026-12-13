-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.LinkedKeys.Frame

/-! Each step borrows the actual resident. Its forward link lies at
    twice the zero-based slot index plus one. -/
namespace ViveProofs.Libraries.Authored.Membership
open Vive.Core Reference Reference.Library Collection.Linked IndexedSort

def compared (a : Arena) (x : Value) (n : Node) (equal : UInt64) (s : Bank) :=
  ((state a x n.id s).put 6 (n.id-1)).put 8 equal

variable (z : Worker rs p q ty) {a : Arena} {n : Node}

theorem compare (live : Collection.Linked.Resident a n) (u : z.key.Ready n.item) (v : z.key.Ready x)
    (next : ∀ r, StructuralKeys.Answer .equality z.key n.item x r → ∀ s, At p pol q 11 9 m (compared a x n r s) P)
    (s : Bank) : At p pol q 11 4 m (state a x n.id s) P := by
  let candidate := (state a x n.id s).put 6 (n.id-1)
  refine At.write (z.body.site 4) 6 (n.id-1) rfl ?_
  refine At.advance (ok:=true) (after:=m) (t:=candidate.set 7 (IndexedSort.ref n.item)) (z.body.site 5) ?_ ?_
  · change runOp _ (packed 11 candidate) _ (.borrowCell 7 4 (.reg 6))=_
    rw [loan live (slots:=packed 11 candidate) rfl rfl,packed_set]
  refine At.set (z.body.site 6) 1 rfl ?_
  refine z.invoke (z.body.site 7) u v rfl (fun _ => rfl) ?_
  intro r h
  refine Resident.dropRef (z.body.site 8) n.item rfl ?_
  exact At.rebase (next r h) rfl

private theorem successor (live : valid n.id) : ((n.id-1)*2+1).toNat = addr n.id false := by
  have bound : slot n.id*2+1 < 2^64 := by unfold valid limit at live; unfold slot; omega
  rw [UInt64.toNat_add,UInt64.toNat_mul,index live.1]
  change ((slot n.id*2)%2^64+1)%2^64 = slot n.id*2+1
  rw [Nat.mod_eq_of_lt (by omega : slot n.id*2 < 2^64),Nat.mod_eq_of_lt bound]

include z in
theorem continue_ (h : a.At l n k)
    (next : ∀ s, At p pol q 11 3 m (state a x k s) P) (s : Bank) :
    At p pol q 11 12 m (compared a x n equal s) P := by
  let first := (n.id-1)*2
  let slots := ((compared a x n equal s).put 9 first).put 10 (first+1)
  refine At.write (z.body.site 12) 9 first rfl ?_
  refine At.write (z.body.site 13) 10 (first+1) rfl ?_
  refine At.write (z.body.site 14) 3 k ?_ (At.jump (z.body.site 15) ?_)
  · have table : readWords (packed 11 slots) 5 = .ok a.links.toSubarray := rfl
    have pos : readArg (packed 11 slots) (.reg 10) = .ok ((n.id-1)*2+1) := rfl
    change runOp _ (packed 11 slots) _ (.load 3 5 (.reg 10)) = _
    simp only [runOp,table,pos,bind,Except.bind,successor h.valid,Arena.linkWord,h.after,pure,Except.pure,packed_set]
    rfl
  exact At.rebase next rfl

end ViveProofs.Libraries.Authored.Membership
