-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Provider.Preservation
import Vive.Core.Reference.ByteOrigin.Machine

namespace Vive.Core.Reference.ByteOrigin
open FrameOccupancy
open Composition (Certificate Inputs)
open OctetLifetime (stock store Outcome Restored)
variable {p : Checked} {q : CheckedProc} {oracle : Provider.Oracle σ} {args slots : Slots}

/-- Only a reply to a typed invocation carries obligations. A callback
    may update its receiver and the bytes behind an input descriptor. -/
abbrev Replies [Measure] (p : Checked) (oracle : Provider.Oracle σ) :=
  Provider.TypedReplies p oracle (Answer p)

theorem Replies.closed [Measure] : Replies p (@Provider.closed σ) := Provider.TypedReplies.closed

theorem Replies.contract [Measure] (plan : Plan p) (host : Provider.DirectReplies p oracle) :
    Replies p oracle :=
  host.typed fun found native arity result => plan.answer found native arity result

private theorem typedAt (cert : Certificate src p name hosted) (found : p.findProc? name = some q)
    (typed : Inputs p.records q.decl args) (path : Provider.Current p policy (Composition.Supply p.records) q (entrySlots q args) f ks) :
    Typed p f := by
  obtain ⟨_,_,_,_,matches_⟩ := Composition.suppliedCurrent cert found typed path
  exact fun _ _ seen => matches_.typedSlot seen

variable [Measure] (plan : Plan p) (cert : Certificate src p name hosted) (found : p.findProc? name = some q)
  (typed : Inputs p.records q.decl args)
include plan cert found typed

private theorem preserves :
    Provider.Preserves p policy q args (Answer p) (After p outside post base) := by
  intro f ks m path state
  change Session p outside post base f ks m at state
  have here := typedAt cert found typed path
  exact ⟨state.machine plan here,state.response here⟩

variable (init : Backing p args m (stride p q)) (packed : (store m).Packed)
include init packed

theorem Plan.active (host : Replies p oracle)
    (ran : Provider.Prefix p policy oracle q args m before f ks n final) :
    Provider.Current p policy (Composition.Supply p.records) q (entrySlots q args) f ks ∧
      Session p (stock m) (Summary p q args) (stock m) f ks n :=
  (preserves plan cert found typed).prefix cert found typed host
    (Session.initial plan found typed.arity init packed) ran

theorem Plan.prefix (host : Replies p oracle)
    (ran : Provider.Prefix p policy oracle q args m before f ks n final) :
    Typed p f ∧ Session p (stock m) (Summary p q args) (stock m) f ks n := by
  obtain ⟨here,loans⟩ := plan.active cert found typed init packed host ran
  exact ⟨typedAt cert found typed here,loans⟩

theorem Plan.outcome (host : Replies p oracle)
    (ran : Provider.Execution p policy oracle (Machine.frame q args) [] m before stop n final) :
    Outcome (Summary p q args) (stock m) n stop :=
  (preserves plan cert found typed).finish cert found typed host ⟨_,.root,.entry⟩
    (Session.initial plan found typed.arity init packed) ran

theorem Plan.provider (host : Replies p oracle)
    (ran : Provider.Execution p policy oracle (Machine.frame q args) [] m before (.returned ok slots) n final) :
    Summary p q args slots ∧ Restored m n := by
  obtain ⟨desc,inv⟩ := plan.outcome cert found typed init packed host ran
  exact ⟨desc,inv.finished packed⟩

theorem Plan.serial
    (ran : Machine.exec p policy fuel (Machine.frame q args) [] m = .ok (.returned ok slots,n)) :
    Summary p q args slots ∧ Restored m n :=
  plan.provider cert found typed init packed Replies.closed (Provider.Execution.of_exec (host := ()) ran)

theorem Plan.spans (host : Replies p oracle)
    (ran : Provider.Prefix p policy oracle q args m before f ks n final) : Spans p f n := by
  obtain ⟨types,active⟩ := plan.prefix cert found typed init packed host ran
  exact active.spans (other := OctetLifetime.Counts.empty) types

theorem Plan.reads (host : Replies p oracle)
    (ran : Provider.Prefix p policy oracle q args m before f ks n final) : Reads f n :=
  (plan.spans cert found typed init packed host ran).reads

end Vive.Core.Reference.ByteOrigin
