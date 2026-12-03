-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.OctetLifetime.Machine

namespace Vive.Core.Reference.OctetLifetime
open FrameOccupancy.Composition (Certificate Inputs)
open Machine (Frame Continuation)
open Interleaving.Hosted (SameSlots)
variable {p : Checked} {q : CheckedProc} {oracle : Provider.Oracle σ} {args slots : Slots}

/-- Only a reply to a typed invocation carries obligations. A callback
    may update its receiver and the bytes behind an input descriptor. -/
def Replies (p : Checked) (oracle : Provider.Oracle σ) :=
  ∀ name q leaf, Machine.findProc p name = .ok q → q.decl.nativeLeaf = some leaf →
    ∀ args m host out final, Inputs p.records q.decl args → oracle leaf args m host out final →
      FrameOccupancy.Composition.Supply p.records q.decl args out.ok out.slots ∧ Response q args m out

theorem Replies.closed : Replies p (@Provider.closed σ) := fun _ _ _ _ _ _ _ _ _ _ _ no => no.elim

theorem Replies.contract (plan : Covers p)
    (host : ∀ name q leaf, Machine.findProc p name = .ok q → q.decl.nativeLeaf = some leaf →
      ∀ args m state out next, Inputs p.records q.decl args → oracle leaf args m state out next →
        Provider.direct q.decl ∧ Provider.Contract (Provider.stored p.records) q.decl args m out) :
    Replies p oracle := by
  intro name q leaf at_ native args m state out final typed ran
  obtain ⟨abi,answer⟩ := host name q leaf at_ native args m state out final typed ran
  exact ⟨answer.supply abi,Response.ofContract (plan.body (Interleaving.Hosted.found at_)) native typed.arity answer⟩

private abbrev layout (p : Checked) := FrameOccupancy.Composition.Supply p.records

private theorem one (plan : Covers p) (cert : Certificate src p name hosted) (found : p.findProc? name = some q)
    (typed : Inputs p.records q.decl args) (host : Replies p oracle)
    (path : Provider.Current p policy (layout p) q (entrySlots q args) f ks)
    (state : Session p post base f ks m) (step : Provider.Step p policy oracle f ks m before next final) :
    Provider.validNext p policy (layout p) q (entrySlots q args) next ∧ After p post base next := by
  cases step with
  | ordinary raw =>
    have closed : Provider.Step p policy (@Provider.closed Unit) f ks m () next () := .ordinary raw
    exact ⟨closed.valid (fun _ _ _ _ _ _ _ _ _ _ bad => bad.elim) path,state.machine plan raw⟩
  | foreign call =>
    cases call with
    | dispatch site prep resolved leaf reply =>
      have actuals := cert.prepare found typed path site resolved prep
      obtain ⟨output,valid⟩ := host _ _ _ resolved leaf _ _ _ _ _ actuals reply
      obtain ⟨_,saved,seen⟩ := path
      exact ⟨⟨_,saved,.native seen site prep (Provider.resolved resolved) leaf output⟩,state.response site resolved prep valid⟩

theorem Covers.prefix (plan : Covers p) (cert : Certificate src p name hosted) (found : p.findProc? name = some q)
    (typed : Inputs p.records q.decl args) (packed : (store m).Packed) (host : Replies p oracle)
    (ran : Provider.Prefix p policy oracle q args m before f ks n final) :
    Session p (SameSlots q args) (stock m) f ks n := by
  suffices Provider.Current p policy (layout p) q (entrySlots q args) f ks ∧
      Session p (SameSlots q args) (stock m) f ks n from this.2
  induction ran with
  | begin => exact ⟨⟨_,.root,.entry⟩,.initial (plan.body found) typed.arity packed⟩
  | next _ step ih => exact one plan cert found typed host ih.1 ih.2 step

private theorem finish (plan : Covers p) (cert : Certificate src p name hosted) (found : p.findProc? name = some q)
    (typed : Inputs p.records q.decl args) (host : Replies p oracle)
    (path : Provider.Current p policy (layout p) q (entrySlots q args) f ks)
    (state : Session p post base f ks m) (ran : Provider.Execution p policy oracle f ks m before result n final) :
    Outcome post base n result := by
  induction ran with
  | stop step => exact (one plan cert found typed host path state step).2
  | next step _ ih =>
    obtain ⟨current,after⟩ := one plan cert found typed host path state step
    exact ih current after

theorem Covers.provider (plan : Covers p) (cert : Certificate src p name hosted) (found : p.findProc? name = some q)
    (typed : Inputs p.records q.decl args) (packed : (store m).Packed) (host : Replies p oracle)
    (ran : Provider.Execution p policy oracle (Machine.frame q args) [] m before (.returned ok slots) n final) :
    SameSlots q args slots ∧ Restored m n := by
  obtain ⟨desc,inv⟩ := finish plan cert found typed host ⟨_,.root,.entry⟩ (.initial (plan.body found) typed.arity packed) ran
  exact ⟨desc,inv.finished packed⟩

theorem Covers.serial (plan : Covers p) (cert : Certificate src p name hosted) (found : p.findProc? name = some q)
    (typed : Inputs p.records q.decl args) (packed : (store m).Packed)
    (ran : Machine.exec p policy fuel (Machine.frame q args) [] m = .ok (.returned ok slots,n)) :
    SameSlots q args slots ∧ Restored m n :=
  plan.provider cert found typed packed Replies.closed (Provider.Execution.of_exec (host := ()) ran)

end Vive.Core.Reference.OctetLifetime
