-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Navigation.Scope

/-! Lookup first checks the whole visible name and then follows the component fields through record types. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Navigation
open Vive.Editor

inductive Projection (idx : Index) : Symbol → List String → Symbol → Prop
  | self : Projection idx s [] s
  | field (type : idx.fields[s.typeName]? = some record_) (member : record_[name]? = some n)
      (more : Projection idx n props result) : Projection idx s (name :: props) result

private def field (idx : Index) (key : String) (s : Symbol) : Option (ForInStep Symbol) := do
  let n ← (← idx.fields[s.typeName]?)[key]?
  return .yield n

private theorem chain (idx : Index) (keys : List String) (s : Symbol) :
    forIn keys s (field idx) = some t ↔ Projection idx s keys t := by
  induction keys generalizing s with
  | nil =>
    constructor
    · intro eq;cases Option.some.inj eq;exact .self
    · intro path;cases path;rfl
  | cons key keys ih =>
    rw [List.forIn_cons]
    constructor
    · intro hit
      obtain ⟨move,lookup,rest⟩ := Option.bind_eq_some.mp hit
      unfold field at lookup
      obtain ⟨record_,ty,lookup⟩ := Option.bind_eq_some.mp lookup
      obtain ⟨n,member,lookup⟩ := Option.bind_eq_some.mp lookup
      cases Option.some.inj lookup
      exact .field ty member ((ih _).mp rest)
    · intro path
      cases path with
      | field ty member more =>
        have h := (ih _).mpr more
        simpa [field,ty,member] using h

def Member (i : Index) (visible : SymbolLookup) (name : String) (s : Symbol) :=
  visible name = some s ∨ (visible name = none ∧ ∃ base fields root, name.splitOn "." = base :: fields ∧
    visible base = some root ∧ Projection i root fields s)

theorem member_iff (i : Index) (env : SymbolLookup) : i.lookup? env key = some s ↔ Member i env key s := by
  unfold Index.lookup? Member
  cases hit : env key with
  | some local_ => simp
  | none =>
    cases split_ : key.splitOn "." with
    | nil => simp
    | cons first xs =>
      cases root : env first with
      | none => simp [root,and_assoc,exists_and_left]
      | some sym =>
        simp only [root,pure_bind,bind_pure]
        change forIn xs sym (field i) = some s ↔ _
        rw [chain]
        simp [root,and_assoc,exists_and_left]


end Navigation

end ViveProofs.Diagnostics.Editor
