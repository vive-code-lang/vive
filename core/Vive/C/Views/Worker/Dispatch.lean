-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Worker.Parser
import Vive.C.Scalar.DefinitionIndex

/-! A range-specialized worker forwards its parameters in order
    through a conditional tail call. Both the test and the destination
    are read from the original definition before the entry jump. -/
namespace Vive.C.Views

structure Tail where
  condition : Scalar.Expr
  target : String

structure Callable where
  worker : Worker
  forward : Option Tail

def Callable.name (f : Callable) := f.worker.name

namespace Parser
open Scalar (Tokens)

private def identifier : Tokens → Option (String × Tokens)
  | .name x :: rest => some (x,rest)
  | _ => none

private def tail? (vars : Vars) : Tokens → Option (Option Tail × Tokens)
  | .name "if" :: .symbol "(" :: ts => do
    let (cond_,.symbol ")" :: .name "return" :: rest) ← Scalar.Parser.expression {} ts | none
    let (symbol,args,.symbol ";" :: rest) ← Scalar.Parser.callHeadWith identifier rest | none
    guard (args == vars.map Variable.name)
    return (some ⟨cond_,symbol⟩,rest)
  | ts => some (none,ts)

def prologue (vars : Vars) (ts : Tokens) := do
  let (flags,ts) := Hoisted.declarations ts
  let (tail,rest) ← tail? vars ts
  return ((tail,flags),rest)

private def valid (w : Worker) (flags : List String) := uniqueLabels w && decide (declared w flags)

def callable (text : String) :=
  ((Scalar.Parser.readWith prologue declarations contents text Packed.tokens).filter (fun (w,_,flags) => valid w flags)).map fun (w,tail,_) => Callable.mk (proposals w) tail

theorem references (read : callable text = some f) :
    ∃ ts, Packed.tokens text = some ts ∧ f.worker.helpers = Scalar.WordHelper.references ts := by
  obtain ⟨_,hit,rfl⟩ := Option.map_eq_some'.mp read
  exact Scalar.Parser.referencesWith (Option.filter_eq_some.mp hit).1
end Parser

namespace Program
abbrev Resolver := String → Option Callable
/-- The emitter stores a family of worker definitions together.
    Every part of a family must parse as a complete C function. -/
def parts (text : String) : List String := Id.run do
  let mark := "static inline"
  let (start,done) := Source.Rows.foldl text (fun (acc : String.Pos × List String) row =>
    let next := String.Pos.mk row.after.byte
    if row.slice.isEmpty && row.number > 1 && text.substrEq next mark 0 mark.utf8ByteSize then
      (next,text.extract acc.1 row.slice.startPos :: acc.2)
    else acc) {} (0,[])
  if done.isEmpty || (Parser.callable text).isSome then return [text]
  let bodies := (text.extract start text.endPos :: done).reverse
  if bodies.all (fun s => (Parser.callable s).isSome) then return bodies else return []

/-- A recognized whole function, including a preceding clone attribute,
    contributes its original text directly to the definition index. -/
theorem intact (parsed : Parser.callable text = some f) : parts text = [text] := by
  simp [parts,parsed,Id.run]

def sections (texts : List String) := texts.flatMap parts

abbrev Index (texts) := Scalar.DefinitionIndex Parser.callable (sections texts)
def index (texts : List String) : Index texts := Scalar.DefinitionIndex.prepare Parser.callable (sections texts)
def resolve (texts : List String) : Resolver := (index texts).get Callable.name

theorem resolved (t : Index texts) (sym : String) : t.get Callable.name sym = resolve texts sym := by
  unfold resolve
  rw [Scalar.DefinitionIndex.first,Scalar.DefinitionIndex.first]

structure Definition (texts : List String) (symbol : String) where
  text : String
  func : Callable
  member : text ∈ sections texts
  parsed : Parser.callable text = some func
  named : func.name = symbol
  selected : resolve texts symbol = some func

abbrev Definition.worker (d : Definition texts symbol) := d.func.worker

def locate (idx : Index texts) (sym : String) : Option (Definition texts sym) :=
  match hit : idx.find Callable.name sym with
  | none => none
  | some row =>
    let pf := idx.selected hit
    some ⟨row.1,row.2,pf.1,pf.2.1,pf.2.2,by rw [←resolved idx,Scalar.DefinitionIndex.get,hit]; rfl⟩

def select (find : Resolver) (f : Callable) (args : Slots) : Option Worker := do
  if let some t := f.forward then
    if ← test (lookup f.worker.params args) t.condition then
      let body ← find t.target
      guard (body.forward.isNone && body.worker.params.map Variable.mode == f.worker.params.map Variable.mode)
      return body.worker
  return f.worker
end Program
end Vive.C.Views
