-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.ABI.Mapped.Host.Check
import ViveProofs.ABI.Mapped.Host.Outputs
import ViveProofs.ABI.Mapped.Bodies

/-!
# Public host observations and mapped C (VC-013)

Prepare the ordinary Reference host entry and check its worker group
against the public C unit emitted from the same input. Relate a list
of HostInput trees to their physical C objects. The binder constructs
the logical frame and all backing byte regions. Its reported words
and status agree with the C call at each worker instruction budget.
-/
namespace ViveProofs.ABI.Mapped.Host
open Vive.Core Native.MappedC.Bodies Reference Reference.Machine
open Vive.C.Mapped (Heap)
open Vive.C.Mapped.Body (Space)
open Vive.C.Scalar (Store Destinations TupleResult)
open Vive.Compiler.Rendered (Request)
open ViveProofs.HostEntry (Prepared Initial)
variable {input : Checked} {name : String} {req : Request}

abbrev Image (e : Export input name req issued_) := Vive.Compiler.Rendered.Host.Image e

def inspect (e : Export input name req issued_) : Result (Image e) :=
  Vive.Compiler.Rendered.Host.inspect e

structure Document (files : Vive.Source.Files) (name : String) (req : Request) where
  captured : Mapped.Document files name req
  image : Image captured.issued

def document (files : Vive.Source.Files) (name : String) (req : Request) : Result (Document files name req) := do
  let c ← Mapped.document files name req
  return ⟨c,← inspect c.issued⟩

def certifyGenerated (files : Vive.Source.Files) (name symbol : String) (style := false) :=
  document files name {symbol, options := {valueRoots := if style then [symbol] else []}}

structure Files (files : Vive.Source.Files) (spec name symbol : String) (style : Bool) where
  captured : Mapped.Files files spec name symbol style
  image : Image captured.issued

def certifyFiles (files : Vive.Source.Files) (spec name symbol : String) (style := false) :
    Result (Files files spec name symbol style) := do
  let c ← Mapped.certifyFiles files spec name symbol style
  return ⟨c,← inspect c.issued⟩

/-- If the Reference exhausts its fuel, the public C call is still
running. Otherwise both report the same reply and the caller receives
the original byte regions in declaration order. -/
inductive Corresponds (xs : List HostInput) (style : Bool) (k : Nat) (dst : Destinations) (caller : Store) :
    Result (RunReport × Array ByteArray) → TupleResult → Prop where
  | running : Corresponds xs style k dst caller (.error "value execution exhausted its instruction fuel") (.running active)
  | returned (clean : Clean r) (words : Tuple.Reply style k dst caller result (packet r)) :
      Corresponds xs style k dst caller (.ok (r,regions xs)) result

theorem Corresponds.replies (h : Corresponds xs style k dst caller res actual) :
    (∃ r bs, res = .ok (r,bs) ∧ packet r = pk) ↔ Tuple.Reply style k dst caller actual pk := by
  cases h with
  | running =>
    constructor
    · rintro ⟨_,_,eq,_⟩; cases eq
    · intro p; obtain ⟨_,_,eq⟩ := p.status; cases eq
  | returned _ has =>
    constructor
    · rintro ⟨_,_,eq,rfl⟩; cases eq; exact has
    · intro got; exact ⟨_,_,rfl,has.unique got⟩

variable {e : Export input name req issued_} (im : Image e)
variable {xs : List HostInput} {heap : Heap} {space : Space} {caller : Store} {policy : RunPolicy} {fuel : Nat}

def initial (base : Vive.Compiler.Rendered.Host.Head e) (space : Space) (heap : Heap) (xs : List HostInput) :=
  Inputs ⟨base.host.program.records,e.binding⟩ space (e.wrapper.cells heap) 0 base.host.proc.decl.args xs

def witnessInitial? (base : Vive.Compiler.Rendered.Host.Head e) (space : Space) (heap : Heap) (xs : List HostInput) :
    Option (PLift (initial base space heap xs)) :=
  inputs? ⟨base.host.program.records,e.binding⟩ space (e.wrapper.cells heap) 0 base.host.proc.decl.args xs

def Matches := initial im.toHead space heap xs

def witness? (space : Space) (heap : Heap) (xs : List HostInput) :
    Option (PLift (Matches (xs := xs) (heap := heap) (space := space) im)) :=
  witnessInitial? im.toHead space heap xs

theorem selected : im.worker.group.root.proc = im.host.proc :=
  Option.some.inj ((Inventory.contains im.worker.group.selected).1.symm.trans (Prepared.checked im.made).resolved)

theorem observed (head : Vive.Compiler.Rendered.Host.Head e) (bound : Initial head.host.program head.host.proc.decl xs args m)
    (instr : Tuple.Behavior style dst caller e.wrapper.arity e.image.count m
      (exec head.host.program policy fuel (frame head.host.proc args) [] m) actual) :
    Corresponds xs style e.image.count dst caller (runHostObserved input name xs fuel policy) actual := by
  have prep := Prepared.checked head.made
  have route : Scheduler.callable head.host.program head.host.proc args policy fuel m =
      exec head.host.program policy fuel (frame head.host.proc args) [] m := by
    simp [Scheduler.callable,head.ordinary]
  have finished (ok slots) (full : ok = true → Tuple.Complete e.wrapper.arity e.image.count slots)
      (done : exec head.host.program policy fuel (frame head.host.proc args) [] m = .ok (.returned ok slots,m)) :
      Corresponds xs style e.image.count dst caller (runHostObserved input name xs fuel policy) actual := by
    obtain ⟨r,out,clean,eq⟩ := reported_packet bound head.outputs full
    rw [prep.invokes.mpr ⟨_,_,_,_,bound,route.trans done,out⟩]
    exact .returned clean (instr.packet_iff.mpr ⟨ok,slots,done,full,eq⟩)
  cases instr with
  | running h => rw [prep.diagnostic bound (route.trans h)]; exact .running
  | refused h => exact finished false _ (by simp) h
  | returned h complete _ => exact finished true _ (fun _ => complete) h

variable (runtime : Vive.C.Views.Runtime.Checked clang header) (hints : Vive.C.Scalar.Helpers)
variable (sized : e.loans.Sized heap) (ok : e.loans.Admitted heap)
variable (repr_ : Matches (xs := xs) (heap := heap) (space := space) im)
variable (objects : ¬e.byValue → Tuple.Writable (e.wrapper.destinations heap) caller e.image.count)
include runtime im sized ok repr_ objects

theorem correspondence (fuel : Nat) :
    ∃ actual, Bodies.runStatus e.product e.image.args header clang hints heap space caller fuel = some actual ∧
      Corresponds xs e.byValue e.image.count (e.wrapper.destinations heap) caller
        (runHostObserved input name xs fuel policy) actual := by
  obtain ⟨args,mem,bound,size,slots⟩ := Inputs.bound repr_
  rw [← selected im] at size slots
  obtain ⟨r,ran,same⟩ := Bodies.invoke (policy := policy) e runtime hints im.worker sized ok size slots objects fuel
  rw [selected im] at same
  exact ⟨r,ran,observed im.toHead bound same⟩

/-- The ordinary Reference API produces a given packet exactly when
the issued public C wrapper delivers that packet in its chosen mode. -/
theorem packet_iff (fuel : Nat) :
    (∃ r bs, runHostObserved input name xs fuel policy = .ok (r,bs) ∧ packet r = answer) ↔
      ∃ result, Bodies.runStatus e.product e.image.args header clang hints heap space caller fuel = some result ∧
        Tuple.Reply e.byValue e.image.count (e.wrapper.destinations heap) caller result answer := by
  obtain ⟨actual,ran,h⟩ := correspondence (policy := policy) im runtime hints sized ok repr_ objects fuel
  rw [h.replies,ran]
  simp

end ViveProofs.ABI.Mapped.Host
