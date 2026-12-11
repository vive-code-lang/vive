-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Policy.Projection
import Vive.Core.Result
import Vive.Core.IR.FieldLookup.Proof

/-! The implementation resolves the same ordered field path
    while accumulating its indices in reverse. Every success
    starts at a live input and traverses valid nominal fields. -/
namespace ViveProofs.CoreSyntax.Policy
open Vive.Core (Slot Ty Record Result)
open Vive.Core.Effects (Permit resolve)

private theorem selected {r : Record} :
    r.fieldType? args key = some (i,t) ↔ FieldAt (r.fieldsAt args) key i t := by
  rw [Record.fieldType?_eq,←field_iff]
  cases (r.fieldsAt args).findIdx? (·.name == key) with
  | none => simp
  | some n => by_cases eq : n = i <;> simp [eq]

private abbrev State := MProd (List Nat) Ty
private abbrev Visit := String → State → Result (ForInStep State)

private def Moves (rs : List Record) (step : Visit) :=
  ∀ name old next, step name old = .ok next ↔
    ∃ i t, Projection rs old.2 name i t ∧ next = .yield ⟨i::old.1,t⟩

private theorem scanned {keys : List String} (moves : Moves rs step) (ok : forIn keys s step = .ok last) :
    ∃ path, Path rs s.2 keys path last.2 ∧ last.1 = path.reverse ++ s.1 := by
  induction keys generalizing s with
  | nil => rw [List.forIn_nil] at ok; cases ok; exact ⟨[],.root,rfl⟩
  | cons key ks ih =>
    rw [List.forIn_cons] at ok
    obtain ⟨next,visit,rest⟩ := Result.bind_ok ok
    obtain ⟨i,t,pick,rfl⟩ := (moves ..).mp visit
    obtain ⟨path,more,e⟩ := ih rest
    exact ⟨i::path,.field pick more,by simpa using e⟩

private theorem performed (moves : Moves rs step) (path_ : Path rs root keys path t) (prev : List Nat) :
    forIn keys ⟨prev,root⟩ step = .ok ⟨path.reverse ++ prev,t⟩ := by
  induction path_ generalizing prev with
  | root => rfl
  | field h _ ih =>
    rw [List.forIn_cons,(moves _ ⟨prev,_⟩ _).mpr ⟨_,_,h,rfl⟩]
    simp [ih,bind,Except.bind]

private theorem route {p : Permit} {step : Visit} (moves : Moves rs step) :
    (do let state ← forIn p.fields (⟨[],ty⟩ : State) step
        return (p.effect,p.slot,state.1.reverse)) = .ok b ↔ Routed rs ty p b := by
  constructor
  · intro ok
    obtain ⟨state,each,e⟩ := Result.bind_ok ok
    obtain ⟨path,ps,write_⟩ := scanned moves each
    cases e
    exact ⟨path,_,ps,by simp [write_]⟩
  · rintro ⟨_,_,path,rfl⟩
    simp [performed moves path,bind,Except.bind,pure,Except.pure]

theorem resolve_iff : resolve rs args p = .ok b ↔ Resolved rs args p b := by
  unfold resolve Resolved
  cases h : args[p.slot]? with
  | none => simp
  | some slot =>
    cases live : slot.live
    · simp [live,throw,bind,Except.bind]
    simp only [Option.some.injEq,exists_eq_left',live,if_true,true_and,pure_bind]
    apply route
    intro name old next
    dsimp only
    constructor
    · intro ok
      split at ok
      case h_2 => cases ok
      rename_i n ts src
      split at ok
      case h_2 => cases ok
      rename_i decl rec_
      split at ok
      case h_2 => cases ok
      rename_i i idx
      cases ok
      exact ⟨_,_,⟨n,ts,decl,src,nominal_iff.mp rec_,selected.mp idx⟩,rfl⟩
    · rintro ⟨i,t,⟨n,ts,decl,src,rec_,field⟩,rfl⟩
      simp [src,nominal_iff.mpr rec_,selected.mpr field,pure,Except.pure]

end ViveProofs.CoreSyntax.Policy
