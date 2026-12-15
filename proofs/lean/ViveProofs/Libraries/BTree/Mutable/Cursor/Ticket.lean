-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Mutable.Cursor.Step
import ViveProofs.Libraries.BTree.Mutable.State
import ViveProofs.Libraries.StructuralKeys.Reader.Relations
import ViveProofs.Libraries.BTree.Entry.Replace.Restore

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Mutable.Cursor

open Traversal Entry

namespace Put

def code (restore : String) : List Instr :=
  [.step (.unpack 0 [2,3,4]) 1 1,
   .step (.unpack 2 [5,6,7,8]) 2 2,
   .step (.call restore [] [5,3,4,1] []) 3 5,
   .step (.pack 2 [5,6,7,8]) 4 4,
   .ret true,
   .step (.pack 2 [5,6,7,8]) 6 6,
   .step (.pack 0 [2,3,4]) 7 7,
   .ret false]

abbrev Layout (p : Checked) (q : CheckedProc) := Delegate p q code 6 (Replace.Restore.Layout p)
def inspect (p : Checked) (q : CheckedProc) := delegate p q 2 code 6 (Replace.Restore.inspect p)

def args (v : Arena) (r : UInt64) (s : Tape) (i : Nat) (value : Value) :=
  #[some (ticket v r s i),some value,none]

def post (v : Arena) (r : UInt64) (s : Tape) (k : Nat) (live : i < v.n) (value : Value) (m : Memory) : Post :=
  let out := Replace.tree v i live value
  fun ok vals mem => ok=true ∧ vals=#[none,none,some (image out r s)] ∧ mem=m ∧ Valid out ∧ Current out r s k

/-- Restoring the key to the vacant slot leaves the next cut and path valid. -/
theorem worker (g : Layout p q) (ok : Valid v) (ready : Current v r s k) (live : i < v.n) (value : Value) :
    Produces p pol (Machine.frame q (args v r s i value)) m (post v r s k live value m) := by
  let out := Replace.tree v i live value
  have next_ : Current out r s k := ⟨ready.fits,ready.length,stack live value ready.stack⟩
  obtain ⟨_,ran⟩ := Replace.Restore.worker (pol:=pol) (m:=m) g.inner v live value
  let b := (Bank.empty.set 0 (some (ticket v r s i))).set 1 (some value)
  refine Produces.start g.body (n:=9) (s:=b) ?_ rfl
  refine Records.unpack (g.body.site 0) (held v r s i) rfl ?_
  refine Records.unpack (g.body.site 1) (fields (Replace.pending v i) r s) rfl ?_
  refine At.call g.target (g.body.site 2) (fun z => ((z.set 5 (some out.object)).set 4 none).set 1 none)
    ran rfl (Resident.restore_three rfl) ?_
  refine Records.pack (g.body.site 3) (fields out.object r s) rfl ?_
  exact At.finish (g.body.site 4) #[none,none,some (image out r s)] rfl ⟨rfl,rfl,rfl,Replace.valid live value ok,next_⟩

end Put

namespace Key

def code : List Instr := [.step (.borrow 1 0 ⟨true,[2]⟩) 1 1,.ret true]
abbrev Layout (q : CheckedProc) := PLift (Body q code 0)

theorem worker (g : Layout q) (v : Arena) (r : UInt64) (s : Tape) (i : Nat) :
    ∃ cost, Returns p pol cost (Machine.frame q #[ref (ticket v r s i),none]) m true
      #[ref (ticket v r s i),ref (v.key i)] m := by
  apply Produces.returns
  refine Produces.start g.down (n:=2) (s:=Bank.empty.set 0 (ref (ticket v r s i))) ?_ rfl
  refine At.borrow (g.down.site 0) (v.key i) rfl ?_
  exact At.finish (g.down.site 1) #[ref (ticket v r s i),ref (v.key i)] rfl ⟨rfl,rfl,rfl⟩

end Key

namespace KeyWord

def code : List Instr := [.step (.scalar 1 (.project 0 ⟨false,[2]⟩)) 1 1,.ret true]
abbrev Layout (q : CheckedProc) := PLift (Body q code 0)

theorem worker (g : Layout q) (v : Arena) (r : UInt64) (s : Tape) (key : v.key i = .word x) :
    ∃ cost, Returns p pol cost (Machine.frame q #[some (ticket v r s i),none]) m true
      #[some (ticket v r s i),word x] m := by
  simp only [ticket,held,key]
  let item := Value.record [cleared v r s i,.word (v.slot i).toUInt64,.word x]
  apply Produces.returns
  refine Produces.start g.down (n:=2) (s:=Bank.empty.set 0 (some item)) ?_ rfl
  refine At.write (g.down.site 0) 1 x rfl ?_
  exact At.finish (g.down.site 1) #[some item,word x] rfl ⟨rfl,rfl,rfl⟩

end KeyWord

namespace Cmp

def code (compare : String) : List Instr :=
  [.step (.borrow 3 0 ⟨false,[2]⟩) 1 1,
   .step (.borrow 4 1 ⟨false,[]⟩) 2 2,
   .step (.set 2 (.lit 1)) 3 3,
   .step (.call compare [] [3,4,2] []) 5 5,
   .ret true,
   .step (.endLoans [3,4]) 4 4]

abbrev Layout (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) :=
  Delegate p q code 2 (fun t => PLift (StructuralKeys.Related .order p t key))

def inspect (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) :=
  delegate p q 3 code 2 (StructuralKeys.relate p · .order key)

def args (v : Arena) (r : UInt64) (s : Tape) (i : Nat) (query : Value) (order : Option Value) :=
  #[some (ticket v r s i),some query,order]

def post (v : Arena) (r : UInt64) (s : Tape) (i : Nat) (query : Value) (m : Memory) : Post :=
  fun ok vals mem => ∃ c, ok=true ∧ vals=args v r s i query (word c) ∧ mem=m ∧ Rank v.order (v.key i) query c

theorem worker {v : Arena} (g : Layout p q v.projection) (live : i<v.n) (ready : v.projection.Ready query) :
    Produces p pol (Machine.frame q (args v r s i query none)) m (post v r s i query m) := by
  obtain ⟨_,c,ran,rel⟩ := g.inner.down pol m _ _ (v.valid _ live) ready
  let init := (Bank.empty.set 0 (some (ticket v r s i))).set 1 (some query)
  refine Produces.start g.body (n:=5) (s:=init) ?_ rfl
  refine At.borrow (g.body.site 0) (v.key i) rfl ?_
  refine At.borrow (g.body.site 1) query rfl ?_
  refine At.set (g.body.site 2) 1 rfl ?_
  refine At.call g.target (g.body.site 3) (·.put 2 c) ran rfl (restore_set rfl) ?_
  refine At.endLoans (g.body.site 5) rfl ?_
  exact At.finish (g.body.site 4) (args v r s i query (word c)) rfl ⟨c,rfl,rfl,rfl,rel⟩

end Cmp

namespace Close

def code : List Instr := [.step (.unpack 0 [1,2,3,4]) 1 1,.step (.drop 2) 2 2,.ret true]
abbrev Layout (q : CheckedProc) := PLift (Body q code 3)

theorem worker (g : Layout q) (v : Arena) (r : UInt64) (s : Tape) :
    ∃ cost, Returns p pol cost (Machine.frame q #[some (image v r s),none]) m true
      #[none,some v.object] (release (path s) m) := by
  let b := ((Bank.empty.set 1 (some v.object)).set 3 (reg s.used)).put 4 r
  apply Produces.returns
  refine Produces.start g.down (n:=5) (s:=Bank.empty.set 0 (some (image v r s))) ?_ rfl
  refine Records.unpack (g.down.site 0) (fields v.object r s) rfl ?_
  refine At.advance (g.down.site 1) (ok:=true) (t:=b) (after:=release (path s) m) rfl ?_
  exact At.finish (g.down.site 2) #[none,some v.object] rfl ⟨rfl,rfl,rfl⟩

end Close

end Mutable.Cursor

end ViveProofs.Libraries.BTree
