-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Consumer.Slots
import ViveProofs.Effects.Package.Types.Snapshot

/-! A nominal reference in a successfully resolved signature chooses
    either a local declaration or an explicitly visible qualified one.
    Intrinsic forms use the mode-specific interpretation. -/
namespace ViveProofs.Effects.Package.Consumer
open Vive.Surface Vive.Surface.Package
open Types (primitive)
open ViveProofs.Surface.Rewrite (bind_ok pure_ok)
open Std (HashMap)

variable {s t : Scope} {m owner : Interface} {d : Decl}

def nominal (owner : Interface) (d : Decl) := Ty.named (memberName owner.package owner.name d.name.text)

theorem named_iff : s.named m mode raw = .ok ty ↔ primitive s m raw mode = some ty ∨
    (primitive s m raw mode = none ∧ ∃ owner d, s.type m raw = .ok (owner,d) ∧ nominal owner d = ty) := by
  unfold Scope.named primitive nominal
  cases picked : (s.builtin? m raw).bind (fun (_,label) => builtinType? label mode) <;>
    simp only [picked,reduceCtorEq,pure_ok,bind_ok,Prod.exists,pure_bind,Option.some.injEq,or_false,false_or,true_and,false_and]

theorem primitive_iff : primitive s m raw mode = some ty ↔ ∃ owner label, Intrinsic s m raw owner label ∧ BuiltinType label mode ty := by
  simp [primitive,Option.bind_eq_some,Prod.exists,←intrinsic_iff,←builtin_type_iff]

theorem primitive_local (plain : qualified raw = none) :
    primitive s m raw mode = if m.builtin raw then builtinType? raw mode else none := by
  unfold primitive Scope.builtin?
  by_cases here : m.builtin raw <;> by_cases marker : raw.contains '/' <;> simp [here,marker,plain]

theorem primitive_remote (path : qualified raw = some (q,k)) (owner_ : s.binding? m q = .ok owner) :
    primitive s m raw mode =
      if raw.contains '/' && s.modules[q]?.isSome && owner.builtin k then builtinType? k mode else none := by
  have nop := mt (standard_iff m).mp (no_local path)
  unfold primitive Scope.builtin?
  by_cases physical_ : raw.contains '/'
  · cases hit : s.modules[q]? with
    | none => simp [physical_,path,nop,hit]
    | some here =>
      rw [Scope.binding?,hit] at owner_
      cases Except.ok.inj owner_
      by_cases yes : owner.builtin k <;> simp [physical_,path,nop,hit,yes]
  · simp [physical_,nop]

theorem local_type (plain : qualified raw = none) :
    s.type m raw = .ok (owner,d) ↔ m = owner ∧ m.types[raw]? = some d := by
  unfold Scope.type
  cases hit : m.types[raw]? <;> simp [plain,hit,pure_ok]

theorem remote_type (path : qualified raw = some (q,k)) (flat_ : Flat m) :
    s.type m raw = .ok (owner,d) ↔ s.binding? m q = .ok owner ∧ owner.types[k]? = some d ∧ d.isPublic := by
  have free : raw ∉ m.types := by
    intro has
    rw [flat_ _ has] at path
    contradiction
  have miss := HashMap.getElem?_eq_none free
  unfold Scope.type
  simp only [path,miss]
  cases target_ : s.binding? m q with
  | error e => simp [target_,Bind.bind,Except.bind]
  | ok v =>
    cases got : v.types[k]? with
    | none => simp [got,Bind.bind,Except.bind,pure,Except.pure]; rintro rfl; simp [got]
    | some g =>
      by_cases same : v = owner
      · subst v
        by_cases pub : g.isPublic <;> simp [got,pub,Bind.bind,Except.bind,pure,Except.pure]
        all_goals rintro rfl; simp [pub]
      · by_cases pub : g.isPublic <;> simp [got,pub,same,Bind.bind,Except.bind,pure,Except.pure]

theorem selected (path : qualified raw = some (q,k)) (sel : t.binding? m q = .ok owner)
    (found : owner.types[k]? = some d) (pub : d.isPublic) : t.type m raw = .ok (owner,d) := by
  simp [Scope.type,path,sel,found,pub,Bind.bind,Except.bind,pure,Except.pure]

end ViveProofs.Effects.Package.Consumer
