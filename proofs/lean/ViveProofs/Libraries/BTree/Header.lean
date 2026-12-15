-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Projection.Set
import ViveProofs.Libraries.BTree.Projection.Map
import ViveProofs.Libraries.Resident.Reader

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

open FrameOccupancy.Composition

/-- The concrete ordered map declaration selected by a worker. -/
structure Schema (rs : List Record) where
  mapTy : Ty
  pairTy : Ty
  keyTy : Ty
  valueTy : Ty
  data : layout rs mapTy = .product [.owner,.slots pairTy,.owner,.word,.word,.word,.word,.word]
  pair_ : layout rs pairTy = .product [keyTy,valueTy]
  projection : StructuralKeys.Plan
  declared : StructuralKeys.Declared rs .ordering keyTy projection

def Schema.read (rs : List Record) (p : Checked) (mapTy : Ty) : Option (Schema rs) :=
  match eq : layout rs mapTy with
  | .product [.owner,.slots t,.owner,.word,.word,.word,.word,.word] =>
    match e : layout rs t with
    | .product [key,value] => do
      let pr ← StructuralKeys.infer rs .ordering p.procs.length key
      return ⟨mapTy,t,key,value,eq,e,pr.val,pr.property⟩
    | _ => none
  | _ => none

def Schema.Receiver {rs} (s : Schema rs) (set : Bool) (ty : Ty) :=
  if set then layout rs ty = .product [s.mapTy] ∧ s.valueTy = .word else ty = s.mapTy

def Schema.receiver? (rs : List Record) (p : Checked) (set : Bool) (ty : Ty) :
    Option {data : Schema rs // data.Receiver set ty} := do
  let mapTy ← if set then
      match layout rs ty with
      | .product [t] => some t
      | _ => none
    else some ty
  let data ← read rs p mapTy
  if eq : set then
    match place : layout rs ty with
    | .product [t] =>
      if ok : t = data.mapTy ∧ data.valueTy = .word then
        return ⟨data,by simp [Receiver,eq,place,ok.1,ok.2]⟩
      none
    | _ => none
  else if same : ty = data.mapTy then
    return ⟨data,by simp [Receiver,eq,same]⟩
  else none

inductive Op where | pair | value | copy | member | bound | setBound
  deriving DecidableEq

namespace Op

def name : Op → String
  | .pair => "btree_get_key_value"
  | .value => "btree_get"
  | .copy => "btree_copy"
  | .member => "btree_set_get"
  | .bound => "btree_bound"
  | .setBound => "btree_set_bound"

def isSet (j : Op) := j == .member || j == .setBound
def hasFlags (j : Op) := j == .bound || j == .setBound

def output (s : Schema rs) : Op → Ty
  | .pair | .bound => .ref s.pairTy
  | .value => .ref s.valueTy
  | .copy => s.valueTy
  | .member | .setBound => .ref s.keyTy

def params (j : Op) (outer : Ty) (s : Schema rs) :=
  [Ty.ref outer,.ref s.keyTy] ++ (if j.hasFlags then [.word,.word] else []) ++ [output s j]

def Impl (p : Checked) (q : CheckedProc) (k : StructuralKeys.Plan) : Op → Type
  | .pair => GetPair.Layout p q k
  | .value => Get.Layout p q k false
  | .copy => Get.Layout p q k true
  | .member => Set.Layout p q k false
  | .bound => Bound.Layout p q k
  | .setBound => Set.Layout p q k true

def read (p : Checked) (q : CheckedProc) (k : StructuralKeys.Plan) : (j : Op) → Option (Impl p q k j)
  | .pair => GetPair.inspect p q k
  | .value => Get.inspect p q k false
  | .copy => Get.inspect p q k true
  | .member => Set.inspect p q k false
  | .bound => Bound.inspect p q k
  | .setBound => Set.inspect p q k true

end Op

structure Header (rs : List Record) (p : Checked) (q : CheckedProc) (op : Op) where
  outer : Ty
  schema : Schema rs
  receiver : schema.Receiver op.isSet outer
  params : q.decl.args.map (·.ty) = op.params outer schema
  worker : op.Impl p q schema.projection

def inspect (rs : List Record) (p : Checked) (q : CheckedProc) (op : Op) : Option (Header rs p q op) := do
  let types : List Ty := q.decl.args.map (·.ty)
  let some (.ref receiver) := types.head? | none
  let s ← Schema.receiver? rs p op.isSet receiver
  if eq : types = op.params receiver s.val then
    return ⟨receiver,s.val,s.property,eq,← op.read p q s.val.projection⟩
  none

end ViveProofs.Libraries.BTree
