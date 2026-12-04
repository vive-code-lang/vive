-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Into.Open
import ViveProofs.Libraries.BTree.Delegate

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Into

open Traversal
open Range (Interval dir)
open Resident.Stable (Indices)

namespace Projection

def wrap (x : Value) := Value.record [x]
abbrev image (v : Arena) (s : Cursor) (x : Interval) := wrap (value v s x)

namespace Create

def code (worker : String) : List Instr :=
  [.step (.call worker [] [0, 2] []) 1 3,
   .step (.pack 1 [2]) 2 2,
   .ret true,
   .ret false]

def setCode (worker : String) : List Instr :=
  [.step (.unpack 0 [3]) 1 1,
   .step (.call worker [] [3, 2] []) 2 4,
   .step (.pack 1 [2]) 3 3,
   .ret true,
   .step (.pack 0 [3]) 5 5,
   .ret false]

def source (v : Arena) (set : Bool) := if set then wrap v.object else v.object

def ctor (set : Bool) := if set then setCode else code
def locals (set : Bool) := if set then 2 else 1
abbrev Layout (p : Checked) (q : CheckedProc) (set : Bool) :=
  Delegate p q (ctor set) (locals set) (fun f => PLift (Body f Open.code 12))

def inspect (p : Checked) (q : CheckedProc) (set : Bool) : Option (Layout p q set) :=
  delegate p q (if set then 1 else 0) (ctor set) (locals set) (fun f => body? f Open.code 12)

theorem worker {set : Bool} (g : Layout p q set) (v : Arena) (fit : v.links.size < UInt64.size) :
    ∃ fuel, Returns p pol fuel (Machine.frame q #[some (source v set),none]) m true
      #[none,some (image v (begin_ v) (whole v))] m := by
  let val := value v (begin_ v) (whole v)
  let out := #[none,some (wrap val)]
  let init := Bank.empty.set 0 (some (source v set))
  obtain ⟨_,run_⟩ := Open.worker (p:=p) (pol:=pol) (m:=m) g.inner.down v fit
  apply StructuralKeys.Owned.returns
  cases set
  · refine Produces.start g.body (n:=3) (s:=init) ?_ rfl
    refine At.call g.target (g.body.site 0) (fun t => (t.set 0 none).set 2 (some val)) run_ rfl
      (by exact Nat.le_refl 2) (restore_pair (by simp) (by simp) rfl) ?_
    refine Records.pack (g.body.site 1) [val] rfl ?_
    exact At.finish (g.body.site 2) out rfl ⟨rfl,rfl,rfl⟩
  · refine Produces.start g.body (n:=4) (s:=init) ?_ rfl
    refine Records.unpack (g.body.site 0) [v.object] rfl ?_
    refine At.call g.target (g.body.site 1) (fun t => (t.set 3 none).set 2 (some val)) run_ rfl
      (by exact Nat.le_refl 2) (restore_pair (by simp) (by simp) rfl) ?_
    refine Records.pack (g.body.site 2) [val] rfl ?_
    exact At.finish (g.body.site 3) out rfl ⟨rfl,rfl,rfl⟩

end Create

namespace Count

def code (worker : String) : List Instr :=
  [.step (.borrow 2 0 ⟨true,[0]⟩) 1 1,
   .step (.call worker [] [2, 1] []) 3 3,
   .ret true,
   .step (.endLoans [2]) 4 4,
   .jump 2]

abbrev Layout (p : Checked) (q : CheckedProc) := Delegate p q code 1 (fun f => PLift (Body f Length.code 1))
def inspect (p : Checked) (q : CheckedProc) : Option (Layout p q) :=
  delegate p q 1 code 1 (fun f => body? f Length.code 1)

theorem worker (g : Layout p q) (v : Arena) (s : Cursor) (x : Interval) :
    ∃ cost, Returns p pol cost (Machine.frame q #[ref (image v s x),none]) m true #[ref (image v s x),reg x.length] m := by
  let val := value v s x
  obtain ⟨_,len⟩ := length (p:=p) (m:=m) (pol:=pol) g.inner.down v s x
  apply StructuralKeys.Owned.returns
  refine Produces.start g.body (n:=3) (s:=Bank.empty.set 0 (ref (wrap val))) ?_ rfl
  refine At.borrow (g.body.site 0) val rfl ?_
  refine At.call g.target (g.body.site 1) (·.set 1 (reg x.length)) len rfl (by exact Nat.le_refl 2) (restore_set (by simp) rfl) ?_
  refine At.clear (g.body.site 3) 2 rfl (At.jump (g.body.site 4) ?_)
  exact At.finish (g.body.site 2) #[ref (wrap val),reg x.length] rfl ⟨rfl,rfl,rfl⟩

end Count

end Projection

end Into

end ViveProofs.Libraries.BTree
