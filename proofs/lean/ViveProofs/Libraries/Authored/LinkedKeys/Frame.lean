-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.LinkedKeys.Shape

/-! Membership borrows the query only during the search. Both
    exits end the loan and reconstruct the original list record
    while publishing a single decision bit. -/
namespace ViveProofs.Libraries.Authored
open Vive.Core

namespace Membership
open Reference Reference.Library Collection.Linked IndexedSort
variable (z : Kernel rs ty p q)
open StructuralKeys (bit)
private def contents (a : Arena) := [source a,link a,.word a.front,.word a.back,.word a.top,.word a.vacant]
private def combined (a : Arena) (s : Bank) := (fields.foldl (fun s i => s.set i none) s).set 0 (some a.pack)
private theorem merge (s : Bank) (a : Arena) (h : fields.mapM (liveAt (packed 16 s))=.ok (contents a)) :
    runOp pol (packed 16 s) m (.pack 0 fields)=.ok ⟨true,packed 16 (combined a s),m⟩ := by
  have fold (xs : List Nat) (s : Bank) :
      xs.foldl (fun t i => t.set! i none) (packed 16 s) = packed 16 (xs.foldl (fun t i => t.set i none) s) := by
    induction xs generalizing s with
    | nil => rfl
    | cons x xs ih => simp only [List.foldl_cons,Keys.packed_set,ih]
  simp only [runOp,h,bind,Except.bind,pure,Except.pure,fold,Keys.packed_set]; rfl
def closed (a : Arena) (x : Value) (cur prev : UInt64) (s : Bank) (v : UInt64) :=
  ((state a x cur prev s).set 4 none).put 2 v
include z in
private theorem publish (b : Bool) (answer : b=true ↔ P) :
    At p pol q 16 18 m (closed a x cur prev s (bit b)) (Slices.decision (args a x) m P) := by
  let data := closed a x cur prev s (bit b)
  refine At.advance (ok:=true) (after:=m) (t:=combined a data) (z.cmp.body.site 18) (merge data a rfl) ?_
  exact At.finish (z.cmp.body.site 19) (args a x (word (bit b))) rfl ⟨b,rfl,rfl,rfl,answer⟩
include z in
theorem hit {P : Prop} (yes : P) (s : Bank) :
    At p pol q 16 26 m (state a x cur prev s) (Slices.decision (args a x) m P) := by
  let b := z.cmp.body
  refine At.clear (b.site 26) 4 rfl (At.jump (b.site 27) ?_)
  refine At.write (b.site 15) 2 1 rfl (At.jump (b.site 16) ?_)
  exact publish z true (by simp [yes])
include z in
theorem miss (no : ¬P) (s : Bank) :
    At p pol q 16 22 m (state a x cur prev s) (Slices.decision (args a x) m P) := by
  let b := z.cmp.body
  refine At.clear (b.site 22) 4 rfl (At.jump (b.site 23) ?_)
  refine At.write (b.site 17) 2 0 rfl ?_
  exact publish z false (by simp [no])
private def entry (a : Arena) (x : Value) := (Bank.empty.set 0 (some a.pack)).set 1 (some x)
private def unpack (a : Arena) (x : Value) : Bank :=
  (fields.zip (contents a)).foldl (fun s (i,v) => s.set i (some v)) ((entry a x).set 0 none)
private theorem split_ (a : Arena) (x : Value) :
    runOp pol (packed 16 (entry a x)) m (.unpack 0 fields)=.ok ⟨true,packed 16 (unpack a x),m⟩ := by
  have take : liveAt (packed 16 (entry a x)) 0=.ok (.record (contents a)) := rfl
  have fold (xs : List (Nat × Value)) (s : Bank) :
      xs.foldl (fun t (i,v) => t.set! i (some v)) (packed 16 s) = packed 16 (xs.foldl (fun t (i,v) => t.set i (some v)) s) := by
    induction xs generalizing s with
    | nil => rfl
    | cons x xs ih => cases x; simp only [List.foldl_cons,Keys.packed_set,ih]
  simp only [runOp,take,bind,Except.bind,pure,Except.pure,fold,Keys.packed_set,unpack]
include z in
theorem begin {a : Arena} (body : ∀ s,At p pol q 16 5 m (state a x a.front 0 s) P) :
    Produces p pol (Machine.frame q (args a x none)) m P := by
  let b := z.cmp.body
  refine Produces.start b (s:=entry a x) (n:=16) ?_ rfl
  refine At.advance (ok:=true) (after:=m) (t:=unpack a x) (b.site 0) (split_ a x) ?_
  refine At.advance (ok:=true) (after:=m) (t:=(unpack a x).set 4 (IndexedSort.ref x)) (b.site 1) rfl ?_
  refine At.write (b.site 2) 12 a.front rfl ?_
  refine At.write (b.site 3) 13 1 rfl ?_
  refine At.write (b.site 4) 14 0 rfl ?_
  exact At.rebase body rfl
end Membership

end ViveProofs.Libraries.Authored
