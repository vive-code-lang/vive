-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Package.Header
import ViveProofs.Inference.Package.Workers.Resolve
import ViveProofs.Surface.Rewrite.Decision

/-! Linking a required definition preserves its complete header,
    including each lexical binder or fixed intrinsic Bool reference.
    Only the physical declaration name and scoped uses in its
    statement body are rewritten. -/

namespace ViveProofs.Inference.Package.Workers

open Vive.Surface Vive.Surface.Elaboration

open Vive.Surface.Package (Scope Interface linkContext linkDeclaration linkFunction memberName resolvedFn resolvedBody)
open ViveProofs.Surface.Rewrite (Block observed observing block_iff bind_ok pure_ok mapM_ok)

abbrev Context := Vive.Surface.Package.Names

def Change (ctx : Context) (b : Token) := Block (observed (ctx.rewrite #[b]))

def update (fn : FunctionDecl) (stmts : Array Stmt) := {fn with body := .statements stmts}

theorem mapped {p : α → Prop} {q : β → Prop} {g : α → β} :
    (∃ x, (∃ y, p y ∧ g y = x) ∧ q x) ↔ (∃ y, p y ∧ q (g y)) :=
  ⟨fun ⟨_,⟨y,t,rfl⟩,h⟩ => ⟨y,t,h⟩,fun ⟨y,t,h⟩ => ⟨_,⟨y,t,rfl⟩,h⟩⟩

theorem body_iff (ctx : Context) (h : Contract d f b) (body : f.body = .statements stmts) :
    resolvedFn ctx f true = .ok out ↔ ∃ ys, Change ctx b stmts ys ∧ update f ys = out := by
  simp only [resolvedFn,h.2.2.1.1,↓reduceIte,pure_bind,body,resolvedBody]
  simp only [bind_ok,pure_ok,Except.ok.injEq,exists_eq_left',block_iff (observing _),Change,update,mapped,h.2.2.1.1]

def rename (owner : Interface) (d : Decl) (f : FunctionDecl) (ys : Array Stmt) : Decl :=
  {d with name := {d.name with text := memberName owner.package owner.name d.name.text},
          isPublic := true,value := .function (update f ys)}

theorem declaration_iff {ctx : Context} (h : Contract d f b) (body : f.body = .statements stmts)
    (stored : ctx.owner.schemes.contains d.name.text) (simple : Effects.Symbols.Simple d.name.text)
    (no : ctx.privateNames[d.name.text]? = none) :
    linkDeclaration ctx d = .ok out ↔ ∃ ys, Change ctx b stmts ys ∧ rename ctx.owner d f ys = out := by
  have name := resolved_name simple (.inr stored) no
  cases hit : ctx.owner.members[d.name.text]? <;>
    simp [-bind_pure_comp,linkDeclaration,linkFunction,h.1,h.2.1,stored,hit,body,bind_ok,pure_ok,name,body_iff ctx h body,rename,mapped]

end ViveProofs.Inference.Package.Workers
