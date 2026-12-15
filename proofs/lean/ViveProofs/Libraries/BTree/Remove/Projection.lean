-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Remove.Pair
import ViveProofs.Libraries.BTree.Into.Drain

namespace ViveProofs.Libraries.BTree.Remove

open Vive.Core Reference Library IndexedSort
variable {v : Arena} {p : Checked} {pol : RunPolicy} {q : CheckedProc} {m : Memory}

namespace Map

def code (name : String) : List Instr :=
  [.step (.call name [] [0,1,3] []) 1 4,.step (.unpack 3 [4,2]) 2 2,
   .step (.drop 4) 3 3,.ret true,.ret false]

abbrev Layout (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) :=
  Delegate p q code 2 (fun t => Pair.Layout p t key)
def inspect (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) :=
  delegate p q 0 code 2 (fun t => Pair.inspect p t key)

theorem worker (g : Layout p q v.projection) (x : Entry.Needle v) (idx : Pages.Indexed v) :
    Produces p pol (Machine.frame q (fields .value v x.needle none)) m (post .value x m) := by
  obtain ⟨_,b,_,mem,ran,out,rfl,same,h⟩ := Pair.worker (pol:=pol) (m:=m) g.inner x idx
  change mem=m at same
  subst mem
  let init := (Bank.empty.set 0 (some v.object)).set 1 (ref x.needle)
  refine Produces.start g.body (n:=5) (s:=init) ?_ rfl
  refine At.call g.target (g.body.site 0) (fun s => (s.set 0 (some out.object)).set 3 (x.rank.map v.pair))
    ran rfl (restore_pair rfl) ?_
  cases h with
  | miss no keep =>
    exact At.finish (g.body.site 4) (fields .value out x.needle none) rfl
      ⟨out,by rw [no];rfl,by rw [no];rfl,.miss no keep⟩
  | @hit i _ yes taken =>
    rw [yes]
    refine Records.unpack (g.body.site 1) [v.key i,v.value i] rfl ?_
    refine Into.dispose (g.body.site 2) (v.key i) rfl ?_
    exact At.finish (g.body.site 3) (fields .value out x.needle (some (v.value i))) rfl
      ⟨out,by rw [yes];rfl,by rw [yes];rfl,.hit yes taken⟩

end Map

namespace Set

def code (name : String) : List Instr :=
  [.step (.unpack 0 [4]) 1 1,
   .step (.call name [] [4, 1, 3] []) 2 6,
   .step (.unpack 3 [5, 6]) 3 3,
   .step (.move 5 2) 4 4,
   .step (.pack 0 [4]) 5 5,
   .ret true,
   .step (.pack 0 [4]) 7 7,
   .ret false]

abbrev Layout (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) :=
  Delegate p q code 4 (fun t => Pair.Layout p t key)
def inspect (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) :=
  delegate p q 1 code 4 (fun t => Pair.inspect p t key)

theorem worker (g : Layout p q v.projection) (x : Entry.Needle v) (idx : Pages.Indexed v) :
    Produces p pol (Machine.frame q (fields .key v x.needle none)) m (post .key x m) := by
  obtain ⟨_,b,_,mem,ran,out,rfl,same,h⟩ := Pair.worker (pol:=pol) (m:=m) g.inner x idx
  change mem=m at same
  subst mem
  let init := (Bank.empty.set 0 (some v.set)).set 1 (ref x.needle)
  refine Produces.start g.body (n:=7) (s:=init) ?_ rfl
  refine Records.unpack (g.body.site 0) [v.object] rfl ?_
  refine At.call g.target (g.body.site 1) (fun s => (s.set 4 (some out.object)).set 3 (x.rank.map v.pair))
    ran rfl (restore_pair rfl) ?_
  cases h with
  | miss no keep =>
    refine Records.pack (g.body.site 6) [out.object] rfl ?_
    exact At.finish (g.body.site 7) (fields .key out x.needle none) rfl
      ⟨out,by rw [no];rfl,by rw [no];rfl,.miss no keep⟩
  | @hit i _ yes taken =>
    rw [yes]
    refine Records.unpack (g.body.site 2) [v.key i,v.value i] rfl ?_
    let s := ((Bank.empty.set 1 (ref x.needle)).set 4 (some out.object)).set 6 (some (v.value i))
    refine At.advance (g.body.site 3) (t:=s.set 2 (some (v.key i))) (ok:=true) (after:=m) rfl ?_
    refine Records.pack (g.body.site 4) [out.object] rfl ?_
    exact At.finish (g.body.site 5) (fields .key out x.needle (some (v.key i))) rfl
      ⟨out,by rw [yes];rfl,by rw [yes];rfl,.hit yes taken⟩

end Set

end ViveProofs.Libraries.BTree.Remove
