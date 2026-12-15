-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Pop.End

namespace ViveProofs.Libraries.BTree.Pop

open Vive.Core Reference Library IndexedSort Pages

namespace Map

def code (last : Bool) (pop : String) : List Instr :=
  [.step (.set 2 (.lit last.toNat.toUInt64)) 1 1,.step (.call pop [] [0,2,1] []) 2 3,.ret true,.ret false]

abbrev Layout (p : Checked) (q : CheckedProc) (last : Bool) := Delegate p q (code last) 1 (End.Layout p)
def inspect (p : Checked) (q : CheckedProc) (last : Bool) := delegate p q 1 (code last) 1 (End.inspect p)

theorem worker (g : Layout p q last) (x : Indexed v) :
    Produces p pol (Machine.frame q (fields false v none)) m (post false last v m) := by
  obtain ⟨_,ok,_,_,ran,u,rfl,rfl,change⟩ := End.worker (pol:=pol) (m:=m) g.inner last x
  let val := if ok then some (v.pair (rank last v)) else none
  refine Produces.start g.body (n:=3) (s:=Bank.empty.set 0 (some v.object)) ?_ rfl
  refine At.write (g.body.site 0) 2 last.toNat.toUInt64 rfl ?_
  refine At.call g.target (g.body.site 1) (fun b => (b.set 0 (some u.object)).set 1 val)
    ran rfl (restore_pair rfl) ?_
  cases ok <;> exact At.finish (g.body.site _) (fields false u val) rfl ⟨u,rfl,rfl,change⟩

end Map

namespace Set

def code (pop : String) : List Instr :=
  [.step (.unpack 0 [3]) 1 1,
   .step (.call pop [] [3, 2] []) 2 6,
   .step (.unpack 2 [4, 5]) 3 3,
   .step (.move 4 1) 4 4,
   .step (.pack 0 [3]) 5 5,
   .ret true,
   .step (.pack 0 [3]) 7 7,
   .ret false]

abbrev Layout (p : Checked) (q : CheckedProc) (last : Bool) := Delegate p q code 4 (fun w => Map.Layout p w last)
def inspect (p : Checked) (q : CheckedProc) (last : Bool) := delegate p q 1 code 4 (fun w => Map.inspect p w last)

theorem worker (g : Layout p q last) (x : Indexed v) :
    Produces p pol (Machine.frame q (fields true v none)) m (post true last v m) := by
  obtain ⟨_,ok,_,mem,ran,u,rfl,same,h⟩ := Map.worker (pol:=pol) (m:=m) g.inner x
  subst mem
  let i := rank last v
  let value := if ok then some (v.pair i) else none
  refine Produces.start g.body (n:=6) (s:=Bank.empty.set 0 (some v.set)) ?_ rfl
  refine Records.unpack (g.body.site 0) [v.object] rfl ?_
  refine At.call g.target (g.body.site 1) (fun b => (b.set 3 (some u.object)).set 2 value) ran rfl (restore_pair rfl) ?_
  cases ok with
  | false =>
    refine Records.pack (g.body.site 6) [u.object] rfl ?_
    exact At.finish (g.body.site 7) (fields true u none) rfl ⟨u,rfl,rfl,h⟩
  | true =>
    refine Records.unpack (g.body.site 2) [v.key i,v.value i] rfl ?_
    let out := ((Bank.empty.set 3 (some u.object)).set 5 (some (v.value i))).set 1 (some (v.key i))
    refine At.advance (g.body.site 3) (t:=out) (ok:=true) (after:=m) rfl ?_
    refine Records.pack (g.body.site 4) [u.object] rfl ?_
    exact At.finish (g.body.site 5) (fields true u (some (v.key i))) rfl ⟨u,rfl,rfl,h⟩

end Set

end ViveProofs.Libraries.BTree.Pop
