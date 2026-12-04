-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Api.Edits.Routes.Compare

/-! Changing statement bodies in a source graph can move
    every subsequent token. Compare the declaration data
    in the parsed units by spelling and value. An alias
    records the target and its bound labels. -/
namespace ViveProofs.Effects.Api.Edits.Changes
open Vive.Surface
open Link
open ViveProofs.Surface.Rewrite (Paired)

structure Head where
  binders : List String
  signature : Form
  isFrame : Bool
  alias : Option (String × List String)

def head (f : FunctionDecl) : Head := {
  binders := f.typeParameters.toList.map Token.text
  signature := form f
  isFrame := Directory.framed f
  alias := match f.body with | .forwarding t bs => some (t.text,Routes.labels bs) | _ => none
}

def callable (d : Decl) := match d.value with | .function f => some (head f) | _ => none

structure Headings (a b : Decl) : Prop where
  name : a.name.text = b.name.text
  members : (Resolve.members a).map Token.text = (Resolve.members b).map Token.text
  visible : a.isPublic = b.isPublic
  value : Environment.Declarations.value a = Environment.Declarations.value b
  callable_ : callable a = callable b

def aliases (u : UnitSource) := u.parsed.imports.toList.map (fun i => (i.alias.text,i.path.text))

structure UnitChange (u v : UnitSource) : Prop where
  name : u.parsed.name.text = v.parsed.name.text
  imports : aliases u = aliases v
  decls : Paired Headings u.parsed.declarations v.parsed.declarations

structure Edit (g h : ModuleGraph) : Prop where
  root : g.root = h.root
  units : Paired UnitChange g.modules h.modules

theorem Headings.body (d : Decl) (f : FunctionDecl) (before after : Array Stmt) :
    Headings {d with value := .function {f with body := .statements before}}
      {d with value := .function {f with body := .statements after}} := ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem Headings.function (h : Headings d r) (read : d.value = .function f) :
    ∃ g, r.value = .function g ∧ head f = head g := by
  have both := h.callable_
  cases kind : r.value <;> simp [callable,read,kind] at both
  exact ⟨_,rfl,both⟩

private def nativeRoot : Option Environment.Declarations.Value → Bool
  | some (.record ..) | some (.resource ..) => true
  | _ => false

private theorem eligible (d : Decl) : Symbols.external d = (d.isPublic && nativeRoot (Environment.Declarations.value d)) := by
  unfold Symbols.external Environment.Declarations.value
  cases d.value <;> rfl

theorem Headings.exported (h : Headings a b) : Symbols.external a = Symbols.external b := by
  rw [eligible,eligible,h.visible,h.value]

end ViveProofs.Effects.Api.Edits.Changes
