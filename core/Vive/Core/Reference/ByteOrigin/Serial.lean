-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.ByteOrigin.Machine

namespace Vive.Core.Reference.ByteOrigin
open FrameOccupancy.Composition (Certificate Inputs)
open Machine (Frame Continuation)
open OctetLifetime (stock store Outcome Restored)
variable {p : Checked} {q : CheckedProc} {oracle : Provider.Oracle σ} {args slots : Slots}

/-- Only a reply to a typed invocation carries obligations. A callback
    may update its receiver and the bytes behind an input descriptor. -/
def Replies [Measure] (p : Checked) (oracle : Provider.Oracle σ) :=
  ∀ name q leaf, Machine.findProc p name = .ok q → q.decl.nativeLeaf = some leaf →
    ∀ args m host out final, Inputs p.records q.decl args → oracle leaf args m host out final →
      FrameOccupancy.Composition.Supply p.records q.decl args out.ok out.slots ∧ Answer p q args m out

theorem Replies.closed [Measure] : Replies p (@Provider.closed σ) := fun _ _ _ _ _ _ _ _ _ _ _ no => no.elim

theorem Replies.contract [Measure] (plan : Plan p)
    (host : ∀ name q leaf, Machine.findProc p name = .ok q → q.decl.nativeLeaf = some leaf →
      ∀ args m state out next, Inputs p.records q.decl args → oracle leaf args m state out next →
        Provider.direct q.decl ∧ Provider.Contract (Provider.stored p.records) q.decl args m out) :
    Replies p oracle := by
  intro name q leaf at_ native args m state out final typed ran
  obtain ⟨abi,answer⟩ := host name q leaf at_ native args m state out final typed ran
  exact ⟨answer.supply abi,plan.answer (Interleaving.Hosted.found at_) native typed.arity answer⟩

private abbrev layout (p : Checked) := FrameOccupancy.Composition.Supply p.records

private theorem typedAt (cert : Certificate src p name hosted) (found : p.findProc? name = some q)
    (typed : Inputs p.records q.decl args) (path : Provider.Current p policy (layout p) q (entrySlots q args) f ks) :
    Typed p f := by
  obtain ⟨_,_,_,_,matches_⟩ := FrameOccupancy.Composition.suppliedCurrent cert found typed path
  exact fun _ _ seen => matches_.typedSlot seen

private theorem one [Measure] (plan : Plan p) (cert : Certificate src p name hosted) (found : p.findProc? name = some q)
    (typed : Inputs p.records q.decl args) (host : Replies p oracle)
    (path : Provider.Current p policy (layout p) q (entrySlots q args) f ks)
    (state : Session p outside post base f ks m) (step : Provider.Step p policy oracle f ks m before next final) :
    Provider.validNext p policy (layout p) q (entrySlots q args) next ∧ After p outside post base next := by
  have here := typedAt cert found typed path
  cases step with
  | ordinary raw =>
    have closed : Provider.Step p policy (@Provider.closed Unit) f ks m () next () := .ordinary raw
    exact ⟨closed.valid (fun _ _ _ _ _ _ _ _ _ _ bad => bad.elim) path,state.machine plan here raw⟩
  | foreign call =>
    cases call with
    | dispatch site prep resolved leaf reply =>
      have actuals := cert.prepare found typed path site resolved prep
      obtain ⟨output,valid⟩ := host _ _ _ resolved leaf _ _ _ _ _ actuals reply
      obtain ⟨_,saved,seen⟩ := path
      exact ⟨⟨_,saved,.native seen site prep (Provider.resolved resolved) leaf output⟩,state.response here site resolved prep valid⟩

theorem Plan.active [Measure] (plan : Plan p) (cert : Certificate src p name hosted) (found : p.findProc? name = some q)
    (typed : Inputs p.records q.decl args) (init : Backing p args m (stride p q)) (packed : (store m).Packed) (host : Replies p oracle)
    (ran : Provider.Prefix p policy oracle q args m before f ks n final) :
    Provider.Current p policy (FrameOccupancy.Composition.Supply p.records) q (entrySlots q args) f ks ∧
      Session p (stock m) (Summary p q args) (stock m) f ks n := by
  induction ran with
  | begin => exact ⟨⟨_,.root,.entry⟩,.initial plan found typed.arity init packed⟩
  | next _ step ih => exact one plan cert found typed host ih.1 ih.2 step

theorem Plan.prefix [Measure] (plan : Plan p) (cert : Certificate src p name hosted) (found : p.findProc? name = some q)
    (typed : Inputs p.records q.decl args) (init : Backing p args m (stride p q)) (packed : (store m).Packed) (host : Replies p oracle)
    (ran : Provider.Prefix p policy oracle q args m before f ks n final) :
    Typed p f ∧ Session p (stock m) (Summary p q args) (stock m) f ks n := by
  obtain ⟨here,loans⟩ := plan.active cert found typed init packed host ran
  exact ⟨typedAt cert found typed here,loans⟩

private theorem finish [Measure] (plan : Plan p) (cert : Certificate src p name hosted) (found : p.findProc? name = some q)
    (typed : Inputs p.records q.decl args) (host : Replies p oracle)
    (path : Provider.Current p policy (layout p) q (entrySlots q args) f ks)
    (state : Session p outside post base f ks m) (ran : Provider.Execution p policy oracle f ks m before result n final) :
    Outcome post base n result := by
  induction ran with
  | stop step => exact (one plan cert found typed host path state step).2
  | next step _ ih =>
    obtain ⟨current,after⟩ := one plan cert found typed host path state step
    exact ih current after

theorem Plan.outcome [Measure] (plan : Plan p) (cert : Certificate src p name hosted) (found : p.findProc? name = some q)
    (typed : Inputs p.records q.decl args) (init : Backing p args m (stride p q)) (packed : (store m).Packed) (host : Replies p oracle)
    (ran : Provider.Execution p policy oracle (Machine.frame q args) [] m before stop n final) :
    Outcome (Summary p q args) (stock m) n stop :=
  finish plan cert found typed host ⟨_,.root,.entry⟩ (.initial plan found typed.arity init packed) ran

theorem Plan.provider [Measure] (plan : Plan p) (cert : Certificate src p name hosted) (found : p.findProc? name = some q)
    (typed : Inputs p.records q.decl args) (init : Backing p args m (stride p q)) (packed : (store m).Packed) (host : Replies p oracle)
    (ran : Provider.Execution p policy oracle (Machine.frame q args) [] m before (.returned ok slots) n final) :
    Summary p q args slots ∧ Restored m n := by
  obtain ⟨desc,inv⟩ := plan.outcome cert found typed init packed host ran
  exact ⟨desc,inv.finished packed⟩

theorem Plan.serial [Measure] (plan : Plan p) (cert : Certificate src p name hosted) (found : p.findProc? name = some q)
    (typed : Inputs p.records q.decl args) (init : Backing p args m (stride p q)) (packed : (store m).Packed)
    (ran : Machine.exec p policy fuel (Machine.frame q args) [] m = .ok (.returned ok slots,n)) :
    Summary p q args slots ∧ Restored m n :=
  plan.provider cert found typed init packed Replies.closed (Provider.Execution.of_exec (host := ()) ran)

theorem Plan.spans [Measure] (plan : Plan p) (cert : Certificate src p name hosted) (found : p.findProc? name = some q)
    (typed : Inputs p.records q.decl args) (init : Backing p args m (stride p q)) (packed : (store m).Packed) (host : Replies p oracle)
    (ran : Provider.Prefix p policy oracle q args m before f ks n final) : Spans p f n := by
  obtain ⟨types,active⟩ := plan.prefix cert found typed init packed host ran
  exact active.spans (other := OctetLifetime.Counts.empty) types

theorem Plan.reads [Measure] (plan : Plan p) (cert : Certificate src p name hosted) (found : p.findProc? name = some q)
    (typed : Inputs p.records q.decl args) (init : Backing p args m (stride p q)) (packed : (store m).Packed) (host : Replies p oracle)
    (ran : Provider.Prefix p policy oracle q args m before f ks n final) : Reads f n :=
  (plan.spans cert found typed init packed host ran).reads

end Vive.Core.Reference.ByteOrigin
