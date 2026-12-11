-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Syntax.Tree
import Vive.Surface.Types.Basic

namespace Vive.Surface.Host

def storage : Ty → Option String
  | .host n => some n
  | .hostSlice (.host n) => some ("slice." ++ n)
  | .hostSlice .text => some "slice.str"
  | .text => some "str"
  | .rawWord => some "word"
  | .named "Bool" => some "bool"
  | _ => none

inductive Step where
  | field (site : Site) (record member : String) (ty : Ty)
  | index (site : Site) (position : Expr) (ty : Ty)
  | length (site : Site)
  deriving Inhabited, Repr

structure Path where
  root : Token
  rootType : Ty
  steps : Array Step
  type : Ty
  deriving Inhabited, Repr

def resolveWith (lookupField : String → String → Except String Ty) (locals : String → Option Ty) (expr : Expr) : Except String (Option Path) := do
  let rec walk : Expr → Except String (Option Path)
    | .name t => do
      let some ty := if t.isColumn then none else locals t.text | return none
      match ty with
      | .host _ | .hostSlice _ => return some ⟨t,ty,#[],ty⟩
      | _ => return none
    | .field base name => do
      let some p ← walk base | return none
      match p.type with
      | .hostSlice _ =>
        unless name.text == "len" do throw "host slice only exposes len"
        return some {p with type := .rawWord, steps := p.steps.push (.length name.toSite)}
      | .host record =>
        let ty ← lookupField record name.text
        return some {p with type := ty, steps := p.steps.push (.field name.toSite record name.text ty)}
      | _ => throw "host path intermediates require a checked host record"
    | .index base site i => do
      let some p ← walk base | return none
      let .hostSlice elem := p.type | throw "host indexing requires a checked slice"
      return some {p with type := elem, steps := p.steps.push (.index site i elem)}
    | _ => return none
  walk expr

abbrev Schemas := Std.HashMap String (Array (String × Ty))

def resolve (env : Schemas) (locals : String → Option Ty) (expr : Expr) : Except String (Option Path) :=
  resolveWith lookupField locals expr
where
  lookupField record member := do
    let some fields := env[record]? | throw s!"missing checked host schema for {record}"
    let some (_,ty) := fields.find? (fun f => f.1 == member) | throw s!"unknown host field {record}.{member}"
    return ty

end Vive.Surface.Host
