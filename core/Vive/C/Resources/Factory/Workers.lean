-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Objects.Group.Bindings
import Vive.C.Service.Body.Parser.Bytes
import Vive.C.Service.Body.Parser.Selection
import Vive.C.Resources.Growth.Cycle

namespace Vive.C.Resources.Factory
open Objects (Variable)
open Objects.Machine (Code)
open Scalar (Tokens Place)

structure Worker where
  code : Code
  literal : Option (Array UInt8)

private def prologue : Scalar.Parser.Prologue Variable (Option (Variable × Array UInt8)) :=
  fun vars ts => match ts with
  | .name "vv_bytes" :: .name name :: ts => do
    guard (Scalar.Lexer.identifier name && !vars.any (·.name == name))
    let (data,tail) ← Service.Body.Parser.byteInitializer ts
    return (some (⟨"vv_bytes",name,false,false⟩,data),tail)
  | ts => some (none,ts)

def parseWith (defs : Objects.Machine.Support) (text : String) : Option Worker := do
  let ts ← (Scalar.Lexer.functionSource text).bind Service.Body.Parser.tokens
  guard (ts[2]? == some (.name "bool"))
  let (w,lit) ← Scalar.Parser.parseWorkerParts Objects.Parser.declarations prologue (fun ts => Objects.Parser.packet ts)
    text (fun _ => some ts)
  let w := {w with locals := w.locals ++ (lit.map Prod.fst).toList}
  guard (decide ((w.vars.map Variable.name).Nodup ∧ (w.blocks.map Prod.fst).Nodup))
  return ⟨Objects.Machine.build defs false w,lit.map Prod.snd⟩

def find (u : TranslationUnit) (name : String) :=
  let ctx := Objects.Machine.support u.declarations
  u.definitions.findSome? fun text => (parseWith ctx text).filter (·.code.worker.name == name)

private def walk (c : Code) : Nat → String → Option Bool
  | 0,_ => none
  | n+1,pc => match c.fetch pc with
    | some (.ret ok) => some ok
    | some (.jump next) => walk c n next
    | _ => none

def exit (c : Code) (label : String) := walk c c.worker.blocks.length label

def ends (c : Code) (yes no : String) := exit c yes == some true && exit c no == some false

def signature (c : Code) : Option (Place × Place) := do
  let [x,out] := c.worker.params | none
  guard (x.ty == "uint64_t" && !x.pointer && out.ty == "uint64_t" && out.pointer && !out.constant)
  return (x.place,out.place)

def rawCall (c : Code) (pc : String) (params : List Scalar.Actual) : Option Objects.Group.Invocation := do
  let .call site false ← Objects.Group.lookup c pc | none
  guard (site.preflight.isNone && decide (site.args = params.map Views.Call.Operand.actual))
  return site

def delegate (c : Code) (pc : String) : Option String := do
  let (x,out) ← signature c
  let site ← rawCall c pc [⟨x,false⟩,⟨out,true⟩]
  guard (ends c site.yes site.no)
  return site.symbol

end Vive.C.Resources.Factory
