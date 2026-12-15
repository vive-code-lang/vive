-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Traversal.Advance.Current
import ViveProofs.Libraries.BTree.Entry.Replace.Slot
import ViveProofs.Libraries.IndexedSort.Delegate

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Mutable.Cursor

open Traversal Entry

def path (s : Tape) := Value.owner s.path.id_ s.path.table
def fields (map : Value) (r : UInt64) (s : Tape) := [map,path s,.word s.used.toUInt64,.word r]
def image (v : Arena) (r : UInt64) (s : Tape) := Value.record (fields v.object r s)
def cleared (v : Arena) (r : UInt64) (s : Tape) (i : Nat) := Value.record (fields (Replace.pending v i) r s)
def held (v : Arena) (r : UInt64) (s : Tape) (i : Nat) := [cleared v r s i,.word (v.slot i).toUInt64,v.key i]
def ticket (v : Arena) (r : UInt64) (s : Tape) (i : Nat) := Value.record (held v r s i)

def stepPost (args : Arena → UInt64 → Tape → Option Nat → Slots)
    (v : Arena) (r : UInt64) (s : Tape) (k : Nat) (m : Memory) : Post :=
  fun ok vals mem => ∃ out, ok = (visit v r k).isSome ∧ vals = args v r out (visit v r k) ∧ mem=m ∧
    Current v r out (after v r k) ∧ s.path.Same out.path ∧ (visit v r k = none → out=s)

namespace Lend

def code (step : String) : List Instr :=
  [.step (.unpack 1 [7,8,9,10]) 1 1,
   .step (.unpack 7 [11,12,13,14,15,16,17,18]) 2 2,
   .step (.borrow 5 11 ⟨false,[]⟩) 3 3,
   .step (.call step [] [5,8,9,0,2] []) 13 14,
   .step (.stake 12 (.reg 2) 6) 5 9,
   .step (.unpack 6 [3,4]) 6 6,
   .step (.pack 7 [11,12,13,14,15,16,17,18]) 7 7,
   .step (.pack 1 [7,8,9,10]) 8 8,
   .ret true,
   .step (.drop 2) 10 10,
   .step (.pack 7 [11,12,13,14,15,16,17,18]) 11 11,
   .step (.pack 1 [7,8,9,10]) 12 12,
   .ret false,
   .step (.endLoans [5]) 4 4,
   .step (.endLoans [5]) 10 10]

abbrev Layout (p : Checked) (q : CheckedProc) := Delegate p q code 14 (Advance.Layout p)
def inspect (p : Checked) (q : CheckedProc) := delegate p q 3 code 14 (Advance.inspect p)

def cursor (u : Sparse) (v : Arena) (r : UInt64) (s : Tape) := Value.record (fields (u.map v) r s)

def argsAt (u : Sparse) (v : Arena) (r : UInt64) (s : Tape) : Option Nat → Slots
  | none => #[word r,some (cursor u v r s),none,none,none]
  | some i => #[word r,some (cursor (u.hole v i) v r s),reg (v.slot i),some (v.key i),some (v.value i)]

def args (v : Arena) := argsAt (Sparse.init v) v

/-- The path still indexes the original nodes. Only the resident
    selected by this step must remain in the physical sparse store. -/
theorem selected (g : Layout p q) (u : Sparse) (ready : Current v r s k)
    (hit : ∀ i, visit v r k = some i → u.holds v i) :
    Produces p pol (Machine.frame q (argsAt u v r s none)) m (stepPost (argsAt u) v r s k m) := by
  obtain ⟨_,out,done,pos,same,stable⟩ := Advance.current (pol:=pol) (m:=m) g.inner ready
  let init := (Bank.empty.put 0 r).set 1 (some (cursor u v r s))
  refine Produces.start g.body (n:=19) (s:=init) ?_ rfl
  refine Records.unpack (g.body.site 0) (fields (u.map v) r s) rfl ?_
  refine Records.unpack (g.body.site 1) (u.fields v) rfl ?_
  refine At.borrow (g.body.site 2) v.table rfl ?_
  cases sel : visit v r k with
  | none =>
    have eq := stable sel
    subst out
    rw [sel] at done
    refine At.call g.target (g.body.site 3) id done rfl (restore_keep rfl) ?_
    refine At.clear (g.body.site 14) 5 rfl ?_
    refine Records.pack (g.body.site 10) (u.fields v) rfl ?_
    refine Records.pack (g.body.site 11) (fields (u.map v) r s) rfl ?_
    exact At.finish (g.body.site 12) (argsAt u v r s none) rfl ⟨s,by rw [sel];rfl,by rw [sel],rfl,pos,same,stable⟩
  | some i =>
    rw [sel] at done
    refine At.call g.target (g.body.site 3) (fun b => ((b.set 8 out.path.slot).set 9 (reg out.used)).set 2 (reg (v.slot i)))
      done rfl (Resident.restore_three rfl) ?_
    refine At.clear (g.body.site 13) 5 rfl ?_
    refine Sparse.takeItem (hit i sel) (live ready.stack.bound sel).1 (g.body.site 4) rfl rfl ?_
    refine Records.unpack (g.body.site 5) [v.key i,v.value i] rfl ?_
    refine Records.pack (g.body.site 6) ((u.hole v i).fields v) rfl ?_
    refine Records.pack (g.body.site 7) (fields ((u.hole v i).map v) r out) rfl ?_
    exact At.finish (g.body.site 8) (argsAt u v r out (some i)) rfl ⟨out,by rw [sel];rfl,by rw [sel],rfl,pos,same,stable⟩

theorem worker (g : Layout p q) (ready : Current v r s k) :
    Produces p pol (Machine.frame q (args v r s none)) m (stepPost args v r s k m) := by
  exact selected g (Sparse.init v) ready fun i eq => v.resident i (live ready.stack.bound eq).1

end Lend

namespace Next

def code (lend : String) : List Instr :=
  [.step (.scalar 3 (.project 0 ⟨false,[3]⟩)) 1 1,
   .step (.call lend [] [3,0,4,5,2] []) 2 4,
   .step (.pack 1 [0,4,5]) 3 3,
   .ret true,
   .ret false]

abbrev Layout (p : Checked) (q : CheckedProc) := Delegate p q code 3 (Lend.Layout p)
def inspect (p : Checked) (q : CheckedProc) := delegate p q 1 code 3 (Lend.inspect p)

def args (v : Arena) (r : UInt64) (s : Tape) : Option Nat → Slots
  | none => #[some (image v r s),none,none]
  | some i => #[none,some (ticket v r s i),some (v.value i)]

theorem worker (g : Layout p q) (ready : Current v r s k) :
    Produces p pol (Machine.frame q (args v r s none)) m (stepPost args v r s k m) := by
  obtain ⟨_,_,_,_,ran,out,rfl,rfl,rfl,pos,same,none_⟩ := Lend.worker (pol:=pol) (m:=m) g.inner ready
  refine Produces.start g.body (n:=6) (s:=Bank.empty.set 0 (some (image v r s))) ?_ rfl
  refine At.write (g.body.site 0) 3 r rfl ?_
  cases sel : visit v r k with
  | none =>
    have eq := none_ sel
    subst out
    rw [sel] at ran
    refine At.call g.target (g.body.site 1) id ran rfl (restore_keep rfl) ?_
    exact At.finish (g.body.site 4) (args v r s none) rfl ⟨s,by simp [sel],by rw [sel],rfl,pos,same,none_⟩
  | some i =>
    rw [sel] at ran
    let filled := fun b : Bank =>
      (((b.set 0 (some (cleared v r out i))).set 4 (reg (v.slot i))).set 5 (some (v.key i))).set 2 (some (v.value i))
    refine At.call g.target (g.body.site 1) filled ran rfl (restore_four rfl) ?_
    refine Records.pack (g.body.site 2) (held v r out i) rfl ?_
    exact At.finish (g.body.site 3) (args v r out (some i)) rfl ⟨out,by simp [sel],by rw [sel],rfl,pos,same,none_⟩

end Next

end Mutable.Cursor

end ViveProofs.Libraries.BTree
