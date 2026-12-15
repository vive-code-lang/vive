-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Append.Worker
import ViveProofs.Libraries.BTree.Header

namespace ViveProofs.Libraries.BTree.Append

open Vive.Core Reference Library IndexedSort
open Relations (Trees)
open StructuralKeys (Plan)

def inputs (set : Bool) (a b : Arena) :=
  if set then #[some (.record [a.object]),some (.record [b.object])] else args a b

def answer (set : Bool) (t : Trees) (pol : RunPolicy) (m : Memory) : Post := fun ok vals out =>
  ∃ a b, vals = inputs set a b ∧ Outcome t pol m ok a b out

namespace Set

def code (merge : String) : List Instr :=
  [.step (.unpack 0 [2]) 1 1,.step (.unpack 1 [3]) 2 2,.step (.call merge [] [2,3] []) 3 6,
   .step (.pack 0 [2]) 4 4,.step (.pack 1 [3]) 5 5,.ret true,
   .step (.pack 0 [2]) 7 7,.step (.pack 1 [3]) 8 8,.ret false]

abbrev Layout (p : Checked) (q : CheckedProc) (k : Plan) := Delegate p q code 2 (fun w => Append.Layout p w k)
def inspect (p : Checked) (q : CheckedProc) (k : Plan) := delegate p q 2 code 2 (fun w => Append.inspect p w k)

theorem worker {t : Trees} (g : Layout p q t.a.projection) (fit : Room t) :
    Produces p pol (Machine.frame q (inputs true t.a t.b)) m (answer true t pol m) := by
  obtain ⟨_,ok,_,_,ran,a,b,rfl,result⟩ := Append.worker (pol:=pol) (m:=m) g.inner fit
  let init := (Bank.empty.set 0 (some (.record [t.a.object]))).set 1 (some (.record [t.b.object]))
  refine Produces.start g.body (n:=4) (s:=init) ?_ rfl
  refine Records.unpack (g.body.site 0) [t.a.object] rfl ?_
  refine Records.unpack (g.body.site 1) [t.b.object] rfl ?_
  refine At.call g.target (g.body.site 2) (fun s => (s.set 2 (some a.object)).set 3 (some b.object))
    ran rfl (restore_pair rfl) ?_
  cases ok <;>
    refine Records.pack (g.body.site _) [a.object] rfl ?_ <;>
    refine Records.pack (g.body.site _) [b.object] rfl ?_ <;>
    exact At.finish (g.body.site _) (inputs true a b) rfl ⟨a,b,rfl,result⟩

end Set

def name (set : Bool) := if set then "btree_set_append" else "btree_append"

def Impl (p : Checked) (q : CheckedProc) (k : Plan) : Bool → Type
  | false => Layout p q k
  | true => Set.Layout p q k

def read (p : Checked) (q : CheckedProc) (k : Plan) : (set : Bool) → Option (Impl p q k set)
  | false => inspect p q k
  | true => Set.inspect p q k

theorem join {t : Trees} (set : Bool) (g : Impl p q t.a.projection set) (fit : Room t) :
    Produces p pol (Machine.frame q (inputs set t.a t.b)) m (answer set t pol m) := by
  cases set
  · exact worker g fit
  · exact Set.worker g fit

structure Header (rs : List Record) (p : Checked) (q : CheckedProc) (set : Bool) where
  schema : Schema rs
  data : Ty
  receiver : schema.Receiver set data
  params : q.decl.args.map (·.ty) = [data,data]
  worker : Impl p q schema.projection set

def header? (rs : List Record) (p : Checked) (q : CheckedProc) (set : Bool) : Option (Header rs p q set) := do
  let tys := q.decl.args.map (·.ty)
  let [t,_] := tys | none
  let s ← Schema.receiver? rs p set t
  if eq : tys = [t,t] then
    return ⟨s.val,t,s.property,eq,← read p q s.val.projection set⟩
  none

def reader (set : Bool) : Resident.Reader :=
  ⟨name set,fun rs p q => Header rs p q set,fun rs p q => header? rs p q set⟩

end ViveProofs.Libraries.BTree.Append
