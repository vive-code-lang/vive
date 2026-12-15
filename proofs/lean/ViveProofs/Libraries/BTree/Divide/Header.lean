-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Divide.Worker

namespace ViveProofs.Libraries.BTree.Divide

open Vive.Core Reference Library IndexedSort
open StructuralKeys (Plan)
variable {v : Arena}

namespace Set

def code (split : String) : List Instr :=
  [.step (.unpack 0 [4]) 1 1,
   .step (.call split [] [4,1,3] []) 2 5,
   .step (.pack 2 [3]) 3 3,
   .step (.pack 0 [4]) 4 4,
   .ret true,
   .step (.pack 0 [4]) 6 6,
   .ret false]

abbrev Layout (p : Checked) (q : CheckedProc) (key : Plan) := Delegate p q code 2 (fun q => Divide.Layout p q key)
def inspect (p : Checked) (q : CheckedProc) (key : Plan) := delegate p q 1 code 2 (fun q => Divide.inspect p q key)

theorem worker (g : Layout p q v.projection) (x : Entry.Needle v) (avail : Insert.Available v) :
    Produces p pol (Machine.frame q (args true x v none)) m (post true x pol m) := by
  obtain ⟨_,ok,_,mem,ran,a,b,rfl,h⟩ := Divide.worker (pol:=pol) (m:=m) g.inner x avail
  have output : ok=b.isSome := by cases h <;> rfl
  subst ok
  let start := (Bank.empty.set 0 (some v.set)).set 1 (ref x.needle)
  refine Produces.start g.body (n:=5) (s:=start) ?_ rfl
  refine Records.unpack (g.body.site 0) [v.object] rfl ?_
  refine At.call g.target (g.body.site 1) (fun s => (s.set 4 (some a.object)).set 3 (b.map (value false)))
    ran rfl (restore_pair rfl) ?_
  cases b with
  | none =>
    refine Records.pack (g.body.site 5) [a.object] rfl ?_
    exact At.finish (g.body.site 6) (args true x a none) rfl ⟨a,none,rfl,h⟩
  | some b =>
    refine Records.pack (g.body.site 2) [b.object] rfl ?_
    refine Records.pack (g.body.site 3) [a.object] rfl ?_
    exact At.finish (g.body.site 4) (args true x a (some b)) rfl ⟨a,some b,rfl,h⟩

end Set

def name (set : Bool) := if set then "btree_set_split_off" else "btree_split_off"

def Impl (p : Checked) (q : CheckedProc) (k : Plan) : Bool → Type
  | false => Layout p q k
  | true => Set.Layout p q k

def read (p : Checked) (q : CheckedProc) (k : Plan) : (set : Bool) → Option (Impl p q k set)
  | false => inspect p q k
  | true => Set.inspect p q k

theorem split (set : Bool) (g : Impl p q v.projection set) (x : Entry.Needle v) (avail : Insert.Available v) :
    Produces p pol (Machine.frame q (args set x v none)) m (post set x pol m) := by
  cases set
  · exact worker g x avail
  · exact Set.worker g x avail

structure Header (rs : List Record) (p : Checked) (q : CheckedProc) (set : Bool) where
  schema : Schema rs
  data : Ty
  receiver : schema.Receiver set data
  params : q.decl.args.map (·.ty)=[data,.ref schema.keyTy,data]
  worker : Impl p q schema.projection set

def header? (rs : List Record) (p : Checked) (q : CheckedProc) (set : Bool) : Option (Header rs p q set) := do
  let tys := q.decl.args.map (·.ty)
  let [t,_,_] := tys | none
  let s ← Schema.receiver? rs p set t
  if eq : tys=[t,.ref s.val.keyTy,t] then
    return ⟨s.val,t,s.property,eq,←read p q s.val.projection set⟩
  none

def reader (set : Bool) : Resident.Reader :=
  ⟨name set,fun rs p q => Header rs p q set,fun rs p q => header? rs p q set⟩

end ViveProofs.Libraries.BTree.Divide
