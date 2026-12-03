-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Package.Interface
import Vive.Core.Result

/-! The package header reader visits ordinary members, required
    numeric definitions and hidden finalizers in that order. -/
namespace ViveProofs.Signatures.Loading
open Lean (Json)
open Vive.Surface.Package
open Vive.Core.Result (bind_ok)

def schemes (j : Json) : Result (Array Json) :=
  match j.getObjVal? "sourceSchemes" with
  | .error _ => pure #[]
  | .ok value => value.getArr?

def finalizers (j : Json) := (j.getObjValAs? (Array Json) "privateFinalizers").toOption.getD #[]

theorem stages (j : Json) : Interface.fromApi j = (do
    let seed ← baseFromApi j
    let functions ← j.getObjValAs? (Array Json) "functions"
    let ordinary ← functions.foldlM Interface.readMember seed
    let definitions ← schemes j
    let withSchemes ← definitions.foldlM Interface.readRequired ordinary
    (finalizers j).foldlM Interface.readFinalizer withSchemes) := by
  unfold Interface.fromApi schemes finalizers
  cases defs : j.getObjVal? "sourceSchemes" <;> cases hidden : j.getObjValAs? (Array Json) "privateFinalizers" <;>
    simp [defs,hidden,bind_pure,pure_bind,Except.toOption]

theorem read (ok : Interface.fromApi j = .ok out) :
    ∃ seed funcs ordinary defs typed, baseFromApi j = .ok seed ∧ j.getObjValAs? (Array Json) "functions" = .ok funcs ∧
      funcs.foldlM Interface.readMember seed = .ok ordinary ∧ schemes j = .ok defs ∧
      defs.foldlM Interface.readRequired ordinary = .ok typed ∧ (finalizers j).foldlM Interface.readFinalizer typed = .ok out := by
  rw [stages] at ok
  obtain ⟨_,base,ok⟩ := bind_ok ok
  obtain ⟨_,read,ok⟩ := bind_ok ok
  obtain ⟨_,members,ok⟩ := bind_ok ok
  obtain ⟨_,required,ok⟩ := bind_ok ok
  obtain ⟨_,typed,final_⟩ := bind_ok ok
  exact ⟨_,_,_,_,_,base,read,members,required,typed,final_⟩

def Address (j : Json) (m : Interface) :=
  j.getObjValAs? String "module" = .ok m.name ∧ j.getObjValAs? String "package" = .ok m.package

theorem initial (pass : baseFromApi j = .ok m) :
    Address j m ∧ m.members = {} ∧ m.schemes = {} ∧ m.privateFinalizers = #[] := by
  unfold baseFromApi at pass
  repeat' first
    | obtain ⟨_,_,pass⟩ := bind_ok pass
    | split at pass
    | (cases pass; exact ⟨⟨by assumption,by assumption⟩,rfl,rfl,rfl⟩)

theorem inserted {m : Interface} (ok : m.insertMember g = .ok out) :
    m.members[g.name.text]? = none ∧ m.forwards[g.name.text]? = none ∧ m.schemes[g.name.text]? = none ∧
      out = {m with members := m.members.insert g.name.text g,order := m.order.push g.name.text} := by
  unfold Interface.insertMember at ok
  split at ok
  · contradiction
  rename_i fresh
  cases Except.ok.inj ok
  simpa [Std.HashMap.contains_eq_isSome_getElem?,and_assoc] using fresh

end ViveProofs.Signatures.Loading
