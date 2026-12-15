-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Insert.Map.Strict

namespace ViveProofs.Libraries.BTree.Insert.Set

open Vive.Core Reference Library IndexedSort

def mode (bit : Bool) := if bit then Map.Mode.absent else .strict

def code (bit : Bool) (name : String) : List Instr :=
  let payload := if bit then 3 else 2
  let row := payload+1
  [.step (.unpack 0 [row]) 1 1,
   .step (.set payload (.lit 0)) 2 2,
   .step (.call name [] (if bit then [row,1,payload,2] else [row,1,payload]) []) 3 5,
   .step (.pack 0 [row]) 4 4,
   .ret true,
   .step (.pack 0 [row]) 6 6,
   .ret false]

abbrev Layout (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) (bit : Bool) :=
  Delegate p q (code bit) 2 (fun t => Map.Layout p t key (mode bit))
def inspect (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) (bit : Bool) :=
  delegate p q 2 (code bit) 2 (fun t => Map.inspect p t key (mode bit))

def value (v : Arena) := Value.record [v.object]
def fields (bit : Bool) (v : Arena) (k out : Option Value) :=
  if bit then #[some (value v),k,out] else #[some (value v),k]
def input (bit : Bool) (v : Arena) (key : Value) := fields bit v (some key) none
def output (bit : Bool) (s : Map.Status) (v : Arena) (key : Value) :=
  if s.ok (mode bit) then fields bit v none (word (if s=.added then 1 else 0)) else input bit v key

def post (bit : Bool) (x : Entry.Needle v) (pol : RunPolicy) (m : Memory) : Post :=
  fun b ys after => ∃ status out, b=status.ok (mode bit) ∧ ys=output bit status out x.needle ∧
    Map.Outcome x (.word 0) pol m (mode bit) status out after

def reply (bit : Bool) (v : Arena) (key : Value) (status : Map.Status) (s : Bank) :=
  let s := s.set (if bit then 4 else 3) (some v.object)
  let ok := status.ok (mode bit)
  let s := (s.set 1 (if ok then none else some key)).set (if bit then 3 else 2) (if ok then none else word 0)
  if bit then s.set 2 (if ok then word (if status=.added then 1 else 0) else none) else s

theorem worker {v : Arena} (g : Layout p q v.projection bit) (x : Entry.Needle v) (state : Available v) :
    Produces p pol (Machine.frame q (input bit v x.needle)) m (post bit x pol m) := by
  let k := x.needle
  let s := (Bank.empty.set 0 (some (value v))).set 1 (some k)
  cases bit
  · obtain ⟨_,_,_,after,ran,u,tag,rfl,rfl,h⟩ := Map.strict (pol:=pol) (m:=m) g.inner x (.word 0) state
    refine Produces.start g.body (n:=4) (s:=s) ?_ rfl
    refine Records.unpack (g.body.site 0) [v.object] rfl ?_
    refine At.set (g.body.site 1) 0 rfl ?_
    refine At.call g.target (g.body.site 2) (reply false u k tag) ran rfl (restore_three (by cases tag <;>rfl)) ?_
    let out := output false tag u k
    cases tag <;>
      refine Records.pack (g.body.site _) [u.object] rfl ?_ <;>
      exact At.finish (g.body.site _) out rfl ⟨_,u,rfl,rfl,h⟩
  obtain ⟨_,_,_,after,ran,u,tag,rfl,rfl,h⟩ := Map.absent (pol:=pol) (m:=m) g.inner x (.word 0) state
  refine Produces.start g.body (n:=5) (s:=s) ?_ rfl
  refine Records.unpack (g.body.site 0) [v.object] rfl ?_
  refine At.set (g.body.site 1) 0 rfl ?_
  refine At.call g.target (g.body.site 2) (reply true u k tag) ran rfl (Traversal.restore_four (by cases tag <;>rfl)) ?_
  let out := output true tag u k
  cases tag <;>
    refine Records.pack (g.body.site _) [u.object] rfl ?_ <;>
    exact At.finish (g.body.site _) out rfl ⟨_,u,rfl,rfl,h⟩

end ViveProofs.Libraries.BTree.Insert.Set
