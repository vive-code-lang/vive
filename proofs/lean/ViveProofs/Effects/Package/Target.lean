-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Package.Reexports
import ViveProofs.Effects.Package.Scope

namespace ViveProofs.Effects.Package
open Vive.Surface (Decl DeclValue FunctionDecl Token)
open Vive.Surface.Package
open Vive.Core.Result (bind_ok)

theorem visibility_iff (m : Interface) :
    m.checkVisibility n caller site external = .ok () ↔ m.privateSite? n external = none := by
  unfold Interface.checkVisibility
  cases m.privateSite? n external <;> simp [Vive.Surface.failAt,pure,Except.pure]

/-- The authored qualified call selects a visible procedure in the
    unique imported module. It carries the alias's supplied bindings. -/
def Destination (s : Scope) (m : Interface) (d : Decl) (r : ForwardTarget) :=
  ∃ f t qualifier mod, d.value = .function f ∧ f.body = .forwarding t r.bindings ∧
    qualified t.text = some (qualifier,r.callee) ∧ m.imports[qualifier]? = some mod ∧
    Locates s mod r.owner ∧ r.owner.privateSite? r.callee true = none

theorem Destination.known (h : Destination s m d r) : Known s r.owner := by
  obtain ⟨_,_,_,_,_,_,_,_,found,_⟩ := h
  exact found.2

theorem Destination.public (h : Destination s m d r) (hit : r.owner.members[r.callee]? = some f) : f.public := by
  obtain ⟨_,_,_,_,_,_,_,_,_,visible⟩ := h
  simpa [Interface.privateSite?,hit] using visible

theorem destination_iff (ok : Coherent s) : forwardTarget s m name d = .ok r ↔ Destination s m d r := by
  constructor
  · intro read
    unfold forwardTarget at read
    split at read <;> try contradiction
    rename_i shape
    split at read <;> try contradiction
    rename_i parts
    split at read <;> try contradiction
    rename_i imp
    obtain ⟨owner,load,read⟩ := bind_ok read
    obtain ⟨_,visible,done_⟩ := bind_ok read
    cases Except.ok.inj done_
    exact ⟨_,_,_,_,shape,rfl,parts,imp,(module_iff ok).mp load,(visibility_iff _).mp visible⟩
  · rintro ⟨f,t,q,mod,shape,body,parts,imp,loaded,visible⟩
    obtain ⟨_,_,_,_,_,_,_⟩ := f
    cases body
    have found := (module_iff ok).mpr loaded
    have permit : r.owner.checkVisibility r.callee (m.procedureSite name).1 t.toSite true = .ok () :=
      (visibility_iff _).mpr visible
    simp [forwardTarget,shape,parts,imp,found,permit,Bind.bind,Except.bind,pure,Except.pure]

theorem Destination.unique (ok : Coherent s) (left : Destination s m d r) (right : Destination s m d t) : r = t := by
  have one := (destination_iff (name := d.name.text) ok).mpr left
  exact Except.ok.inj (one.symm.trans ((destination_iff ok).mpr right))

end ViveProofs.Effects.Package
