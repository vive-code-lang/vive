-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Lock.Parser
import Vive.Core.DeferredIndex
import Vive.Core.Reference.Library.SharedCell.Operation

/-! Parse each method as a sequence of whole-object transfers. A payload’s C type fixes both the allocation size and the pointer cast at every inline element access. The opaque payload, buffer descriptor, and individual handle words are separate cells. Field projections are permitted only on the concrete enclosing handle or guard record. -/
namespace Vive.C.Sync.Carried

open Callback.Workers (Shape Mode Layout Part Program Block)
open Core.Reference.Library.SharedCell (Operation operation?)

inductive Role
  | create | call (op : Operation)
  deriving DecidableEq, Repr

def role (sym : String) := if sym == "shared_new" then some Role.create else (operation? sym).map Role.call

def Role.payload : Role → Option Nat
  | .create => some 0
  | .call (.lock _) => some 2
  | .call .unlock | .call .close => some 1
  | _ => none

def Role.symbol : Role → String
  | .create => "vv_shared_new"
  | .call op => op.symbol

structure TypeInfo where
  name : String
  size : UInt64
  deriving DecidableEq, Hashable, Repr

/-- The method signature and each payload layout must read the same C
    definitions in source order. Keep the text for foreign adapters. -/
structure UnitReader where
  declarations : List String
  definitions : List (String × Thunk (Option Scalar.Tokens))
  types : Thunk Storage.Catalog

def UnitReader.prepare (u : TranslationUnit) : UnitReader :=
  ⟨u.declarations, u.definitions.map fun text => (text, Core.deferredIndex fun _ => Scalar.Lexer.functionTokens text),
    Core.deferredIndex fun _ => Service.Body.Parser.catalog u.declarations⟩

private def UnitReader.type? (u : UnitReader) (name : String) : Option TypeInfo := do
  let size ← match name with
    | "uint64_t" => some 8
    | "vv_buffer" => some 24
    | _ => (u.types.get.types.lookup name).map (·.size)
  guard (size > 0 && size < 2^64)
  return ⟨name,size.toUInt64⟩

def UnitReader.payload (u : UnitReader) (sym : String) (r : Role) : Option TypeInfo := do
  let some i := r.payload | return ⟨"uint64_t",8⟩
  let ty ← u.definitions.findSome? fun (_,tokens) => do
    let .name "static" :: .name "inline" :: ts ← tokens.get | none
    let (name,vs,_) ← (Callback.Workers.Parser.declarations false).signature ts
    guard (name == sym)
    return (←vs[i]?).ty.base
  u.type? ty

def payload (u : TranslationUnit) (sym : String) (r : Role) :=
  (UnitReader.prepare u).payload sym r

def desc := Shape.whole "vv_buffer"
def TypeInfo.shape (ty : TypeInfo) := if ty.name == "uint64_t" then Shape.word else .whole ty.name

private def guardName (part : String) : Option String := do
  let (pre,last::_) := (part.splitOn "\n").span (!·.startsWith "}") | none
  let ts ← Scalar.Lexer.tokenize (String.intercalate "\n" (pre ++ [last]))
  let [.name name,.symbol ";"] ← Scalar.Header.consume "uint64_t f0; vv_buffer f1; }" ts | none
  guard (Scalar.Lexer.identifier name)
  return name

def layout (ds : List String) (ty : TypeInfo) : Layout :=
  let base := Callback.Workers.layout ds
  let guards := ds.flatMap fun text => ((text.splitOn "typedef struct {").drop 1).filterMap guardName
  let aggregates := some (guards.map fun name => (name,[Part.word,Part.whole "vv_buffer"]))
  let opaqueTypes := if ty.name == "uint64_t" then ["vv_buffer"] else ["vv_buffer",ty.name]
  {base with aggregates,opaqueTypes}

private def transfers : Block → Bool
  | .call .. | .ret .. => true
  | .set writes _ => writes.all fun (_,v) => (v matches .word _ | .cell _)
  | _ => false

private def parseWith (ds : List String) (ty : TypeInfo) (l : Layout) (text : String)
    (tokens : Option Scalar.Tokens) :=
  (Lock.parseWorker ty.name l ds text tokens).filter fun c =>
    c.syntax_.blocks.all fun (_,b) => transfers b

def parse (u : TranslationUnit) (ty : TypeInfo) (text : String) :=
  parseWith u.declarations ty (layout u.declarations ty) text (Scalar.Lexer.functionTokens text)

def UnitReader.program (u : UnitReader) (ty : TypeInfo) : Program :=
  let l := layout u.declarations ty
  u.definitions.filterMap fun (text,tokens) => parseWith u.declarations ty l text tokens.get

def program (u : TranslationUnit) (ty : TypeInfo) : Program :=
  (UnitReader.prepare u).program ty

/-- Reusing tokens retains every successfully parsed definition in order. -/
theorem program_eq (u : TranslationUnit) (ty : TypeInfo) :
    program u ty = u.definitions.filterMap (parse u ty) := by
  simp only [program,UnitReader.program,UnitReader.prepare,List.filterMap_map]
  rfl

theorem definition (found : Callback.Workers.find (program u ty) sym = some w) :
    ∃ text ∈ u.definitions, parse u ty text = some w := by
  rw [program_eq] at found
  exact List.mem_filterMap.mp (List.mem_of_find?_eq_some found)

def isHandle : Mode → Bool | ⟨.record _ 1,true⟩ => true | _ => false
def isGuard : Mode → Bool
  | ⟨.aggregate _ [.word,.whole "vv_buffer"],true⟩ => true
  | _ => false

def params (ty : TypeInfo) (r : Role) (ms : List Mode) :=
  let item := Mode.mk ty.shape true
  match r,ms with
  | .create,[v,k,h] => v == item && isHandle k && isHandle h
  | .call (.lock _),[h,g,v] => isHandle h && isGuard g && v == item
  | .call .unlock,[g,v,h] => isGuard g && v == item && isHandle h
  | .call .close,[h,v] => isHandle h && v == item
  | .call .retain,[a,b] => isHandle a && isHandle b
  | .call .release,[a] => isHandle a
  | _,_ => false

end Vive.C.Sync.Carried
