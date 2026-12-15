-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.ABI.Mapped.Owners.Results
import Vive.Compiler.Rendered.Host.Owners

/-! The actual host wrapper and its managed worker, including
private allocation and publication of fresh result words.
Allocator decisions are synchronized only on reached requests. -/
namespace ViveProofs.ABI.Mapped.Owners

open Vive.Core Native.MappedC.Bodies Native.MappedC.Owners
open Reference Reference.Machine
open Vive.C.Mapped
open Vive.C.Mapped.Body (Cells Space Point Block)
open Vive.C.Mapped.Owners (Flavor Buffer Data Ledger Allocator)
open ABI.Mapped.Bodies (Holds Rep)

open Vive.C.Scalar (Store)
open Vive.Compiler.Rendered (Request)
open Vive.Compiler.Rendered.Host.Owners (Image)
open ViveProofs.HostEntry (Prepared)
variable {input : Checked} {name : String} {req : Request} {e : Export input name req issued_}
variable {heap : Heap} {space : Space} {caller : Store} {policy : RunPolicy} {alloc : Allocator}

def run (product : Vive.C.Export) (kinds : List Kind) (header : String) (clang : Bool)
    (hints : Vive.C.Scalar.Helpers) (heap : Heap) (space : Space) (caller : Store) (alloc : Allocator) (fuel : Nat)
    (api : Vive.C.Mapped.Owners.Helpers := .specified) (words : Vive.C.Scalar.Helpers := .specified) : Option Result_ := do
  let (wrap,rt) ← Mapped.parse product kinds header clang hints
  return Vive.C.Mapped.Owners.wrapper wrap product.unit.definitions rt heap space caller api alloc words fuel

def Synchronized (e : Export input name req issued_) (policy : RunPolicy) (alloc : Allocator) (heap : Heap)
    (space : Space) (fuel : Nat) :=
  compatibleCall policy alloc space e.product.unit.definitions e.wrapper.call.target (e.wrapper.cells heap) fuel

theorem policy_synchronized (fits : Realizable policy) : Synchronized e policy (policyAllocator policy) heap space fuel := controlled fits

theorem selected (im : Image e) : im.worker.worker.root.proc = im.host.proc :=
  Option.some.inj ((Inventory.contains im.worker.worker.selected).1.symm.trans (Prepared.checked im.made).resolved)

private theorem initial_ledger (bound : ViveProofs.HostEntry.Initial graph decl xs args m) : Paired {} m := by
  obtain ⟨_,_,rfl⟩ := bound
  exact ⟨rfl,rfl,rfl,rfl⟩

variable (runtime : Vive.C.Views.Runtime.Checked clang header) (hints : Vive.C.Scalar.Helpers)
variable (sized : e.loans.Sized heap)

include runtime hints sized in
theorem preflight (bad : ¬e.loans.Admitted heap) (fuel : Nat) :
    run e.product e.image.args header clang hints heap space caller alloc fuel api words =
      some (Tuple.declined e.byValue e.image.count caller,{}) := by
  have no := mt (e.allows runtime hints sized).mp bad
  have eq := Vive.C.Mapped.Guards.defined e.image.ordered (runtime.library.link hints) heap
  change Vive.C.Mapped.evaluate e.loans _ heap e.wrapper.checks.sequence = _ at eq
  rw [eq,Option.some.injEq] at no
  rw [Bool.eq_false_iff.mpr no] at eq
  change Vive.C.Mapped.evaluate e.image.wrapper.footprints _ heap e.image.wrapper.checks.sequence = some false at eq
  simp [run,e.parsed runtime hints,Vive.C.Mapped.Owners.wrapper,eq,Wrapper.refusal,Tuple.declined,Export.wrapper,
    e.image.style,e.image.output,Export.byValue]

private def receive (w : Wrapper) (heap : Heap) (caller : Store) (state : Vive.C.Mapped.Owners.State) :=
  (w.observe heap caller state.1,state.2)

private theorem outcome (im : Image e) (bound : ViveProofs.HostEntry.Initial im.host.program im.host.proc.decl xs args m)
    (h : Status schema (extend im.worker.worker.root im.worker.worker.table) space m
      (exec im.host.program policy fuel (frame im.host.proc args) [] m) state)
    (objects : ¬e.wrapper.byValue → Tuple.Writable (e.wrapper.destinations heap) caller e.wrapper.count)
    (apart : ¬e.wrapper.byValue → Tuple.Distinct (e.wrapper.destinations heap) e.wrapper.count) :
    Corresponds xs e.wrapper.byValue e.wrapper.count (e.wrapper.destinations heap) caller
      (runHostObserved input name xs fuel policy) (receive e.wrapper heap caller state) := by
  have prep := Prepared.checked im.made
  have route : Scheduler.callable im.host.program im.host.proc args policy fuel m =
      exec im.host.program policy fuel (frame im.host.proc args) [] m := by simp [Scheduler.callable,im.ordinary]
  obtain ⟨state,l⟩ := state
  cases state with
  | undefined | trapped => contradiction
  | running w x stack =>
    rw [prep.diagnostic bound (route.trans h)]
    exact .running
  | returned b cells =>
    obtain ⟨slots,mem,ran,done⟩ := h
    obtain ⟨values,sent⟩ := publishes im.worker.plain im.worker.form done.held objects apart
    have order := im.outputs
    have count : e.result.image.wrapper.count = e.result.image.count := e.image.output
    rw [←count] at order
    obtain ⟨report,record,no,matched,packet⟩ := reported bound order values done.regions done.paired
    rw [←packet] at sent
    rw [prep.invokes.mpr ⟨_,_,_,_,bound,route.trans ran,record⟩]
    exact .returned no matched done.closed sent

variable (ok : e.loans.Admitted heap) (im : Image e)
variable (inputs : Host.initial im.toHead space heap xs)
variable (objects : ¬e.byValue → Tuple.Writable (e.wrapper.destinations heap) caller e.image.count)
variable (sync : Synchronized e policy alloc heap space fuel)
include runtime hints sized ok im inputs objects sync

theorem correspondence :
    ∃ actual, run e.product e.image.args header clang hints heap space caller alloc fuel = some actual ∧
      Corresponds xs e.byValue e.image.count (e.wrapper.destinations heap) caller
        (runHostObserved input name xs fuel policy) actual := by
  obtain ⟨args,mem,bound,size,slots⟩ := Host.Inputs.bound inputs
  rw [←selected im] at size slots
  have call := agreement im.worker.worker (initial_ledger bound) size slots sync
  rw [selected im] at call
  have k : e.wrapper.count = e.image.count := e.image.output
  have mode : e.wrapper.byValue = e.byValue := e.image.style
  have apart : ¬e.byValue → Tuple.Distinct (e.wrapper.destinations heap) e.image.count :=
    fun ptr => Mapped.separate e.image ptr ok
  rw [←mode,←k] at objects apart
  have result := outcome im bound call objects apart
  rw [mode,k] at result
  have yes := (e.allows runtime hints sized).mpr ok
  change Vive.C.Mapped.evaluate e.wrapper.footprints _ heap _ = some true at yes
  refine ⟨_,?_,result⟩
  simp [receive,run,e.parsed runtime hints,Vive.C.Mapped.Owners.wrapper,yes]
  exact ⟨rfl,rfl⟩

theorem packet_iff :
    (∃ r bs, runHostObserved input name xs fuel policy = .ok (r,bs) ∧ Host.packet r = pk ∧ observed r = stats) ↔
    ∃ result, run e.product e.image.args header clang hints heap space caller alloc fuel = some result ∧
      Reply e.byValue e.image.count (e.wrapper.destinations heap) caller result pk stats := by
  obtain ⟨result,ran,h⟩ := correspondence runtime hints sized ok im inputs objects sync
  rw [h.replies,ran]
  simp

end ViveProofs.ABI.Mapped.Owners
