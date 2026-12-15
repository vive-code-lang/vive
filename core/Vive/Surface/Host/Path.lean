-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Syntax.Tree
import Vive.Core.IR.ValueType

namespace Vive.Surface.Host
open Core (Ty)

inductive Step where
  | field (site : Site) (record member : String) (ty : Ty)
  | index (site : Site) (position : Expr) (ty : Ty)
  | length (site : Site)
  deriving Inhabited, Repr

structure Path where
  root : Token
  steps : Array Step
  type : Ty
  deriving Inhabited, Repr

def aggregate (ty : Ty) : Bool := ty matches .host (.record _) | .host (.slice _)

def resolve (lookupField : String → String → Except String Ty) (locals : String → Option Ty) (expr : Expr) : Except String (Option Path) := do
  let rec walk : Expr → Except String (Option Path)
    | .name t => do
      let some ty := if t.isColumn then none else locals t.text | return none
      return if aggregate ty then some ⟨t,#[],ty⟩ else none
    | .field base name => do
      let some p ← walk base | return none
      match p.type with
      | .host (.slice _) =>
        unless name.text == "len" do throw "host slice only exposes len"
        return some {p with type := .word, steps := p.steps.push (.length name.toSite)}
      | .host (.record record) =>
        let ty ← lookupField record name.text
        return some {p with type := ty, steps := p.steps.push (.field name.toSite record name.text ty)}
      | _ => throw "host path intermediates require a checked host record"
    | .index base site i => do
      let some p ← walk base | return none
      let .host (.slice e) := p.type | throw "host indexing requires a checked slice"
      let elem := Ty.host e.type
      return some {p with type := elem, steps := p.steps.push (.index site i elem)}
    | _ => return none
  walk expr

end Vive.Surface.Host
