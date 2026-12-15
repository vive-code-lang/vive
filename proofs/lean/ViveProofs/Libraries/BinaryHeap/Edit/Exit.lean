-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BinaryHeap.Edit.Root

namespace ViveProofs.Libraries.BinaryHeap.Edit

open Vive.Core Reference Library IndexedSort
open StructuralKeys (Plan)
variable {p : Checked} {pol : RunPolicy} {q : CheckedProc} {m : Memory}

def closeCode (root : String) : List Instr :=
  [.step (.unpack 0 [3]) 1 1,
   .step (.compactKeep 3 1) 2 4,
   .step (.call root [] [3, 2] []) 3 2,
   .ret true,
   .step (.pack 0 [3]) 5 5,
   .ret false]
def popCode (root : String) : List Instr :=
  [.step (.unpack 0 [3]) 1 1,
   .step (.compactNextBack 3 2) 2 3,
   .step (.compactKeep 3 2) 3 2,
   .step (.call root [] [3, 1] []) 4 5,
   .ret true,
   .step (.pack 0 [3]) 6 6,
   .ret false]

abbrev Close (p : Checked) (q : CheckedProc) (k : Plan) := Delegate p q closeCode 1 (fun q => Root p q k)
def close? (p : Checked) (q : CheckedProc) (k : Plan) := delegate p q 2 closeCode 1 (fun q => root? p q k)
abbrev Pop (p : Checked) (q : CheckedProc) (k : Plan) := Delegate p q popCode 2 (fun q => Root p q k)
def pop? (p : Checked) (q : CheckedProc) (k : Plan) := delegate p q 3 popCode 2 (fun q => root? p q k)

def offered (cap : Nat) (tail : List Value) (x : Value) := #[some (owner cap tail),some x,none]
def post (k : Plan) (cap : Nat) (tail : List Value) (x : Value) (m : Memory) : Post := fun ok fields mem =>
  ∃ ys, ok=true ∧ fields=#[none,none,some (object cap ys)] ∧ mem=m ∧ Repaired k (tail.length+1) (x::tail).toArray ys

private def cursor (cap : Nat) (x : Cursor) := Bank.empty.set 3 (some (.compact cap x))

theorem close (g : Close p q k) (cap : Nat) (v : Valid k tail) (key : k.Ready x) :
    Produces p pol (Machine.frame q (offered cap tail x)) m (post k cap tail x m) := by
  obtain ⟨_,_,_,mem,ran,ys,rfl,rfl,eq,h⟩ :=
    root (m:=m) (pol:=pol) g.inner cap (filled x tail) filled_close (v.replace key)
  subst mem
  refine Produces.start g.body (n:=4) (s:=(Bank.empty.set 0 (some (owner cap tail))).set 1 (some x)) ?_ rfl
  refine Records.unpack (g.body.site 0) [.compact cap (exposed tail)] rfl ?_
  refine At.advance (g.body.site 1) (ok:=true) (after:=m) (t:=cursor cap (filled x tail)) rfl ?_
  refine At.call g.target (g.body.site 2) (fun b => (b.set 3 none).set 2 (some (object cap ys))) ran rfl (restore_pair rfl) ?_
  exact At.finish (g.body.site 3) #[none,none,some (object cap ys)] rfl ⟨ys,rfl,rfl,rfl,by simpa using h⟩

def consumed (cap : Nat) (tail : List Value) := #[some (owner cap tail),none]

private theorem finish (g : Pop p q k) (cap : Nat) (c : Cursor) (read : c.close=some xs) (ready : Open k xs) :
    At p pol q 4 3 m (cursor cap c) (settled k cap xs m) := by
  obtain ⟨_,_,_,mem,ran,ys,rfl,rfl,eq,h⟩ := root (m:=m) (pol:=pol) g.inner cap c read ready
  subst mem
  refine At.call g.target (g.body.site 3) (fun b => (b.set 3 none).set 1 (some (object cap ys))) ran rfl (restore_pair rfl) ?_
  exact At.finish (g.body.site 4) #[none,some (object cap ys)] rfl ⟨ys,rfl,rfl,rfl,h⟩

theorem pop (g : Pop p q k) (cap : Nat) (v : Valid k tail) :
    Produces p pol (Machine.frame q (consumed cap tail)) m (settled k cap (relocate tail) m) := by
  refine Produces.start g.body (n:=4) (s:=Bank.empty.set 0 (some (owner cap tail))) ?_ rfl
  refine Records.unpack (g.body.site 0) [.compact cap (exposed tail)] rfl ?_
  rcases List.eq_nil_or_concat tail with rfl | ⟨xs,x,h⟩
  · refine At.test (g.body.site 1) false rfl ?_
    exact finish g cap (exposed []) rfl .empty
  · rw [List.concat_eq_append] at h
    subst tail
    rw [show relocate (xs++[x])=(x::xs).toArray by simp [relocate]]
    let b := cursor cap (exposed (xs++[x]))
    let t := (cursor cap (exposed xs)).set 2 (some x)
    refine At.advance (g.body.site 1) (ok:=true) (after:=m) (t:=t) ?_ ?_
    · change runOp pol (packed 4 b) m (.compactNextBack 3 2)=_
      have read : readCompact (packed 4 b) 3=.ok (cap,exposed (xs++[x])) := rfl
      have hit : (exposed (xs++[x])).nextBack=some (x,exposed xs) := Vive.Core.Compaction.nextBack_append _ _ _ _
      simp only [runOp,read,bind,pure,Except.bind,Except.pure,hit]
      rfl
    refine At.advance (g.body.site 2) (ok:=true) (after:=m) (t:=cursor cap (filled x xs)) rfl ?_
    exact finish g cap _ filled_close v.relocate

end ViveProofs.Libraries.BinaryHeap.Edit
