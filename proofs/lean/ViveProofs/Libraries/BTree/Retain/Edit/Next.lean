-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Retain.Choice
import ViveProofs.Libraries.BTree.Mutable.Cursor.Step

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Retain.Edit

open Traversal

def parts (u : State) (v : Arena) (s : Tape) (i : Nat) :=
  [(u.hole v i).cursor v s,.word u.head,.word u.removed,.word (v.slot i).toUInt64,v.key i]
def ticket (u : State) (v : Arena) (s : Tape) (i : Nat) := Value.record (parts u v s i)

namespace Next

def code (lend : String) : List Instr :=
  [.step (.set 8 (.lit 0)) 1 1,.step (.unpack 0 [3,4,5]) 2 2,
   .step (.call lend [] [8,3,6,7,2] []) 3 5,.step (.pack 1 [3,4,5,6,7]) 4 4,.ret true,
   .step (.pack 0 [3,4,5]) 6 6,.ret false]

abbrev Layout (p : Checked) (q : CheckedProc) := Delegate p q code 6 (Mutable.Cursor.Lend.Layout p)
def inspect (p : Checked) (q : CheckedProc) := delegate p q 2 code 6 (Mutable.Cursor.Lend.inspect p)

def args (u : State) (v : Arena) (s : Tape) : Option Nat → Slots
  | none => #[some (u.image v s),none,none]
  | some i => #[none,some (ticket u v s i),some (v.value i)]

def post (u : State) (v : Arena) (s : Tape) (k : Nat) (m : Memory) :=
  Mutable.Cursor.stepPost (fun a _ => args u a) v 0 s k m

theorem worker (g : Layout p q) (u : State) (ready : Current v 0 s k)
    (resident : k < v.n → u.holds v k) :
    Produces p pol (Machine.frame q (args u v s none)) m (post u v s k m) := by
  have pick : ∀ i, visit v 0 k = some i → u.toSparse.holds v i := by
    intro i eq
    obtain ⟨live,same⟩ := Traversal.live ready.stack.bound eq
    have : k = i := by simpa [at_] using same
    subst i
    exact resident live
  obtain ⟨_,_,_,_,ran,out,rfl,rfl,rfl,pos,same,stable⟩ := Mutable.Cursor.Lend.selected (pol:=pol) (m:=m) g.inner u.toSparse ready pick
  refine Produces.start g.body (n:=9) (s:=Bank.empty.set 0 (some (u.image v s))) ?_ rfl
  refine At.write (g.body.site 0) 8 0 rfl ?_
  refine Records.unpack (g.body.site 1) (u.parts v s) rfl ?_
  cases sel : visit v 0 k with
  | none =>
    have eq := stable sel
    subst out
    rw [sel] at ran
    refine At.call g.target (g.body.site 2) id ran rfl (restore_keep rfl) ?_
    refine Records.pack (g.body.site 5) (u.parts v s) rfl ?_
    exact At.finish (g.body.site 6) (args u v s none) rfl ⟨s,by simp [sel],by rw [sel],rfl,pos,same,stable⟩
  | some i =>
    rw [sel] at ran
    let filled := fun b : Bank =>
      (((b.set 3 (some ((u.hole v i).cursor v out))).set 6 (reg (v.slot i))).set 7 (some (v.key i))).set 2 (some (v.value i))
    refine At.call g.target (g.body.site 2) filled ran rfl (restore_four rfl) ?_
    refine Records.pack (g.body.site 3) (parts u v out i) rfl ?_
    exact At.finish (g.body.site 4) (args u v out (some i)) rfl ⟨out,by simp [sel],by rw [sel],rfl,pos,same,stable⟩

end Next

end Retain.Edit

end ViveProofs.Libraries.BTree
