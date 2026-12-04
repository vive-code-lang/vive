-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.External.Source
import ViveProofs.Scheduling.Admission.Dynamic.History.Replay

namespace ViveProofs.Scheduling.Admission.Dynamic.External
open Vive.Core Reference

open Vive.Compiler.Correspondence
open Lexical (Packet resultWidth emitted HostFrame)
open Lexical.Borrowed (Actuals aligned returned)
open Interleaving
open Vive.Runtime.Service (RunOptions)
open Lexical.SmallStep (Activation Tick Path Finite start)
open History (Plain Offer Replayed transport anonymous stream sequence votes pack Reads)
variable {src : Lexical.Borrowed.Program} {pol : RunPolicy} {base : Provider.Oracle σ}

abbrev voted (src : Lexical.Borrowed.Program) (pol : RunPolicy) (base : Provider.Oracle σ) (f : Plain α) :=
  Lexical.SmallStep.dispatch (sourceWith src pol f base)

def decision (x : Stored α σ) := x.2.1
def changeVote (x : Stored α σ) (z : β) : Stored β σ := (x.1,z,x.2.2)

variable {f : Plain α} {g : Plain β} {x y : Stored α σ}
  {site : Lexical.SmallStep.Activation} {req : Lexical.Request}

private theorem selected_vote {x y : Stored α σ} :
    voted src pol base f site (.launch a b) vs x child y ↔
      ∃ flag, f x.2.1 = some (flag,y.2.1) ∧ y.1 = x.1 ∧ y.2.2 = x.2.2 ∧
        child = .done (Lexical.Task.answer (pol.admitParallel && flag)) := by
  obtain ⟨m,cur,h⟩ := x
  obtain ⟨n,rest,t⟩ := y
  change (∃ v, (match f cur with
    | some (bit,last) => v = Lexical.Task.answer (pol.admitParallel && bit) ∧ (n,rest,t) = (m,last,h)
    | none => False) ∧ child = .done v) ↔ _
  cases h : f cur with
  | none => simp
  | some pair => obtain ⟨b,s⟩ := pair; simp [and_assoc,and_left_comm,and_comm,eq_comm]

/-- Consult a supplier of proposals at the named group and
    observation. Other requests use the ordinary lexical call. -/
def labelled (src : Lexical.Borrowed.Program) (pol : RunPolicy) (base : Provider.Oracle σ) (f : Offer α) :
    Lexical.SmallStep.Dispatch Lexical.SmallStep.Activation (Stored α σ) :=
  fun site req args x child z =>
    match req with
    | .launch scope name => voted src pol base (f scope name) site req args x child z
    | _ => voted src pol base (fun _ => none) site req args x child z

@[simp] theorem unlabelled (f : Plain α) : labelled src pol base (anonymous f) = voted src pol base f := by
  funext site req args x child z
  cases req <;> rfl

theorem replace {f : Offer α} {g : Offer β} :
    History.Replaces (labelled src pol base f) (labelled src pol base g) decision changeVote f g := by
  intro site req args x child y go
  cases req with
  | launch scope name =>
    obtain ⟨v,got,mem,h,c⟩ := selected_vote.mp go
    refine ⟨[⟨scope,name,v⟩],⟨_,got,rfl⟩,?_⟩
    rintro s t ⟨_,hit,rfl⟩
    exact selected_vote.mpr ⟨v,hit,mem,h,c⟩
  | procedure name loans =>
    obtain ⟨k,d,xs,bind_,found,allowed,provided,child,rfl⟩ := go
    exact ⟨[],rfl,fun _ _ same => ⟨k,d,xs,bind_,found,allowed,provided,child,congrArg (changeVote _) same.symm⟩⟩
  | foreign hdr =>
    obtain ⟨v,⟨sent,keep⟩,c⟩ := go
    exact ⟨[],keep.symm,fun _ _ same => ⟨v,⟨sent,same.symm⟩,c⟩⟩
  | access name mode =>
    obtain ⟨v,⟨grant,r,ref,act⟩,c⟩ := go
    have keep := congrArg (fun v => v.2.2.1) act
    refine ⟨[],keep,?_⟩
    rintro s t rfl
    exact ⟨v,⟨grant,r,ref,congrArg (fun z => (z.1, changeVote z.2 s)) act⟩,c⟩

theorem carried (p : Lexical.SmallStep.Path (voted src pol base f) c x child y) :
    Replayed (anonymous f) (anonymous g) decision changeVote x y
      (fun a b => Lexical.SmallStep.Path (voted src pol base g) c a child b) := by
  have map_ := replace (src := src) (pol := pol) (base := base) (f := anonymous f) (g := anonymous g)
  rw [unlabelled,unlabelled] at map_
  exact transport map_ p

/-- Passing a finite list of decisions reaches the same command
    as any stream starting with that list, if the list is
    exhausted there. This includes every intervening supplier. -/
theorem choices_iff :
    Lexical.SmallStep.Path (voted src pol base stream) c (m,b,h) q (n,r,k) ↔
      ∃ choices, b = pack choices r ∧ Lexical.SmallStep.Path (voted src pol base sequence) c (m,choices,h) q (n,[],k) := by
  constructor
  · intro go
    obtain ⟨log,read,run⟩ := carried (g := sequence) go
    exact ⟨votes log,History.stream_iff.mp read,run _ [] (by simp)⟩
  · rintro ⟨choices,eq,go⟩
    obtain ⟨log,act,run⟩ := carried (g := stream) go
    have same : choices = votes log := by simpa [decision] using act
    exact run b r (History.stream_iff.mpr (same ▸ eq))

theorem proposed_iff :
    (source src pol base).produces name xs (m,b,h) v (n,r,k) ↔
      ∃ choices, b = pack choices r ∧ (sourceWith src pol sequence base).produces name xs (m,choices,h) v (n,[],k) := by
  simp only [←Lexical.SmallStep.returns_iff]
  exact choices_iff

end ViveProofs.Scheduling.Admission.Dynamic.External
