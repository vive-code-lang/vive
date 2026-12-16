-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Phrases
import Vive.Source.Signature.Types

/-! A place starts at a binding or a window and alternates field lists
    with subscripts. Rebuilding a parsed path recovers every selector,
    coordinate expression and source site exactly. -/
namespace Vive.Compiler.Correspondence.Framed
open Surface (Expr Token Site)

inductive PlacePath where
  | root (key : Token) (fields : List Token) (opening : Option Expr)
  | index (base : PlacePath) (site : Site) (coordinate : Expr) (fields : List Token)

namespace PlacePath

def project (path : PlacePath) (f : Token) : PlacePath :=
  match path with
  | .root n fields opened => .root n (f::fields) opened
  | .index p at_ i fields => .index p at_ i (f::fields)

private def select (x : Expr) (fields : List Token) := fields.foldr (fun k e => Expr.field e k) x

def rebuild : PlacePath → Expr
  | .root n fs opened => select (opened.getD (.name n)) fs
  | .index path at_ x fs => select (.index path.rebuild at_ x) fs

private theorem project_rebuild (p : PlacePath) : (p.project f).rebuild = .field p.rebuild f := by
  cases p <;> rfl

/-- Gather fields from the outside in. Subscripts start new field groups.
    An opened window keeps its original range beside its indexed slot. -/
def parse (e : Expr) (slot : Option String := none) : Option PlacePath :=
  walk e []
where
  walk (e : Expr) (fields : List Token) : Option PlacePath :=
    match e with
    | .name n => some (.root n fields.reverse none)
    | .field p k => walk p (k::fields)
    | .index p s i => (walk p []).map (.index · s i fields.reverse)
    | .window .. => slot.map fun name => .root (e.site.token name) fields.reverse (some e)
    | _ => none

private theorem endField (e : Expr) (keys : List Token) :
    parse.walk slot e (keys ++ [k]) = (parse.walk slot e keys).map (·.project k) := by
  cases e with
  | field e tag => exact endField e (tag::keys)
  | _ => simp [parse.walk,project,Option.map_map,Function.comp_def]
termination_by e

theorem parse_field : parse (.field e k) slot = (parse e slot).map (·.project k) :=
  endField e []

theorem exact (h : parse e slot = some p) : p.rebuild = e := by
  cases e with
  | name n => cases h; rfl
  | field e k =>
    rw [parse_field] at h
    obtain ⟨q,hit,rfl⟩ := Option.map_eq_some'.mp h
    rw [project_rebuild,exact hit]
  | index e s i =>
    obtain ⟨q,hit,rfl⟩ := Option.map_eq_some'.mp h
    change Expr.index q.rebuild s i = _
    rw [exact hit]
  | window => obtain ⟨_,_,rfl⟩ := Option.map_eq_some'.mp h; rfl
  | _ => cases h
termination_by e

end PlacePath

def PlacePath.coordinates : PlacePath → List Expr
  | .root .. => []
  | .index p _ i _ => p.coordinates ++ [i]

/-- The complete assignment from which a resident edit is lifted. -/
structure WrittenStore where
  header : Phrase
  parser : SyntaxContext
  target : Expr
  value : Expr
  update : Option Token
  parsed : Statement.parse parser header = .ok (.write target value update)

def WrittenStore.ofStatement (parser : SyntaxContext) (header : Phrase)
    (stmt : Statement) (h : Statement.parse parser header = .ok stmt) : Option WrittenStore :=
  match stmt with
  | .write target value op => some ⟨header,parser,target,value,op,h⟩
  | _ => none

def requested : Expr → Expr
  | .propagate _ e => e
  | e => e

structure ResidentSource extends WrittenStore where
  path : PlacePath
  indexed : 0 < path.coordinates.length
  located : ∃ slot, PlacePath.parse (requested target) slot = some path

theorem ResidentSource.targetAt (s : ResidentSource) : s.path.rebuild = requested s.target :=
  s.located.elim fun _ hit => PlacePath.exact hit

def WrittenStore.resident (s : WrittenStore) : Except String ResidentSource :=
  match h : PlacePath.parse (requested s.target) with
  | some (.index p site coordinate fs) => .ok ⟨s,.index p site coordinate fs,by simp [PlacePath.coordinates],⟨none,h⟩⟩
  | _ => .error "expected a resident path"

/-- A resident editor starts at one subscript of the original path.
    Earlier subscripts are consumed by the caller and enclosing editors. -/
structure EditorSource extends ResidentSource where
  outer : Fin path.coordinates.length

namespace EditorSource

def remaining (src : EditorSource) := src.path.coordinates.length - (src.outer.val + 1)

def arguments (src : EditorSource) : List String :=
  (List.range src.remaining).map (fun i => "index" ++ toString i)

def slots (src : EditorSource) (row replacement : String) : List (String × String) :=
  [("row",row)] ++ src.arguments.map (·,"word") ++ [("value",replacement)]

def formal (slot : String × String) : Source.Formal :=
  {name := slot.1, type := some slot.2, live := true}

def signature (src : EditorSource) (row replacement : String) : Source.Signature :=
  {entry := (src.slots row replacement).map (Source.Field.slot ∘ formal), ok := ⟨true,[]⟩,err := ⟨true,[]⟩}

theorem signature_fields (src : EditorSource) :
    (src.signature row replacement).formals = (src.slots row replacement).map formal := by
  simp [signature,Source.Signature.formals,List.filterMap_map,Function.comp_def]

/-- The current coordinate addresses the enclosing resident in the
    caller. The editor takes that row, each remaining coordinate and
    the replacement, in that order. -/
theorem arity (src : EditorSource) :
    (src.signature row replacement).formals.length + src.outer.val = src.path.coordinates.length + 1 := by
  rw [signature_fields]
  simp [slots,arguments,remaining]
  have := src.outer.isLt
  omega

end EditorSource

end Vive.Compiler.Correspondence.Framed
