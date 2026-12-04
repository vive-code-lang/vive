-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.History.Reader
import ViveProofs.Scheduling.Admission.Dynamic.Source

namespace ViveProofs.Scheduling.Admission.Dynamic.History
open Vive.Core Reference

open Vive.Compiler.Correspondence.Lexical
open SmallStep (Activation Code Dispatch Tick Path Finite start dispatch)
open Borrowed (Actuals)

variable {src : Borrowed.Program} {pol : RunPolicy}

/-- A source dispatch retaining the lexical coordinates of a
    launch. Every other request uses the original transition. -/
def send (src : Borrowed.Program) (pol : RunPolicy) (f : Offer σ) : Dispatch Activation (Memory × σ) :=
  fun site req args before child after_ =>
    match req with
    | .launch g n => ∃ bit, f g n before.2 = some (bit,after_.2) ∧ after_.1 = before.1 ∧
        child = .done (Task.answer (pol.admitParallel && bit))
    | _ => dispatch src site req args before.1 child after_.1 ∧ after_.2 = before.2

abbrev Runs (src : Borrowed.Program) (pol : RunPolicy) (f : Offer σ) (key : String) (xs : Actuals) :=
  Finite (send src pol f) (start src key xs)

private def give (pol : RunPolicy) (f : Plain σ) : HostFrame.ProviderFn σ :=
  fun _ _ m s => (f s).map fun (r : Bool × σ) => (⟨pol.admitParallel && r.1,#[],m⟩,r.2)

abbrev channel (pol : RunPolicy) (f : Plain σ) := Borrowed.Channel.host false (HostFrame.oracle (give pol f)) (some Virtual.marker)

def model (src : Borrowed.Program) (pol : RunPolicy) (f : Plain σ) := (src.serial pol).on (channel pol f)

private theorem grant {f : Plain σ} {calls : Borrowed.Behavior (Memory × σ)} :
    (model src pol f).reply calls fn env ⟨.launch g name,args,v⟩ (m,b) (n,r) ↔
      ∃ bit, f b = some (bit,r) ∧ n = m ∧ v = Task.answer (pol.admitParallel && bit) := by
  simp only [Borrowed.Program.reply,model,channel,Borrowed.Channel.host,Launch.provider,HostFrame.oracle,give]
  cases val : f b with
  | none => simp
  | some pair =>
    obtain ⟨bit,last⟩ := pair
    simp only [Option.map_some,Option.some.injEq,Prod.mk.injEq]
    constructor
    · rintro ⟨_,⟨rfl,rfl⟩,v,h⟩
      exact ⟨_,⟨rfl,rfl⟩,h,v⟩
    · rintro ⟨_,⟨rfl,rfl⟩,h,v⟩
      exact ⟨_,rfl,v,h⟩

theorem dispatching {f : Plain σ} : dispatch (model src pol f) = send src pol (anonymous f) := by
  funext site req args before child after_
  obtain ⟨m,b⟩ := before
  obtain ⟨n,r⟩ := after_
  apply propext
  cases req with
  | launch g name =>
    simp only [dispatch,SmallStep.replies,grant,send,anonymous]
    constructor
    · rintro ⟨_,⟨bit,got,same,rfl⟩,eq⟩
      exact ⟨bit,got,same,eq⟩
    · rintro ⟨bit,got,same,eq⟩
      exact ⟨_,⟨bit,got,same,rfl⟩,eq⟩
  | procedure key ports =>
    constructor
    · rintro ⟨k,d,xs,h,pk,ok,prep,same,eq⟩
      obtain ⟨mem,host⟩ := Prod.mk.inj eq
      exact ⟨⟨k,d,xs,h,pk,ok,prep,same,mem⟩,host⟩
    · rintro ⟨⟨k,d,xs,h,pk,ok,prep,same,mem⟩,host⟩
      exact ⟨k,d,xs,h,pk,ok,prep,same,Prod.ext mem host⟩
  | access key kind =>
    constructor
    · rintro ⟨v,⟨permit,d,get,act⟩,ret⟩
      obtain ⟨sent,host⟩ := Borrowed.Channel.host_perform.mp act
      exact ⟨⟨v,⟨permit,d,get,sent⟩,ret⟩,host⟩
    · rintro ⟨⟨v,⟨permit,d,get,sent⟩,ret⟩,host⟩
      exact ⟨v,⟨permit,d,get,Borrowed.Channel.host_perform.mpr ⟨sent,host⟩⟩,ret⟩
  | foreign native => simp [send,dispatch,SmallStep.replies,Borrowed.Program.reply,channel,Borrowed.Channel.host,Borrowed.Channel.closed]

theorem model_iff :
    (model src pol f).produces name xs a v z ↔ Runs src pol (anonymous f) name xs a v z := by
  rw [←SmallStep.returns_iff,SmallStep.Returns,dispatching]
  rfl

theorem dynamic_iff :
    (Dynamic.source src pol).produces name xs a v z ↔ Runs src pol (anonymous stream) name xs a v z :=
  model_iff (f := stream)

/-- A complete source run receiving precisely the listed
    votes at the listed group and observation names. -/
def Issued (src : Borrowed.Program) (name : String) (pol : RunPolicy) (xs : Actuals)
    (m : Memory) (log : Record) (v : Option Packet) (n : Memory) :=
  Runs src pol byName name xs (m,log) v (n,[])

end ViveProofs.Scheduling.Admission.Dynamic.History
