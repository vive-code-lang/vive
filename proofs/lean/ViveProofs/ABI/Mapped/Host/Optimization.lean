-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Rendered.Host.Optimization
import ViveProofs.ABI.Mapped.Host
import ViveProofs.ABI.Tuple.Observation

/-!
# Optimized host exports have the same finite status and success replies

The public host runner specializes the graph independently. Check an
optimization certificate from that graph to the one whose instructions
match the issued C labels. Optimization can change the instruction
budget. The host runner reports status and success words. Refusal
fields are handled separately by Bodies.declared_refusal.
-/
namespace ViveProofs.ABI.Mapped.Host
open Vive.Core Native.MappedC.Bodies Reference Reference.Machine
open Vive.C.Mapped (Heap)
open Vive.C.Mapped.Body (Space)
open Vive.C.Scalar (Store TupleResult)
open Vive.Compiler.Rendered (Request)
open Vive.Compiler.Rendered.Host (Head Certificate Optimized)
open ViveProofs.HostEntry (Prepared Initial)
open Renderer.Optimization (Completed completed_certificate)
variable {input : Checked} {name : String} {req : Request} {e : Export input name req issued_}
variable {xs : List HostInput} {heap : Heap} {space : Space} {caller : Store} {policy : RunPolicy}

def witnessFor? (c : Certificate e) (space : Space) (heap : Heap) (xs : List HostInput) :
    Option (PLift (initial c.head space heap xs)) :=
  witnessInitial? c.head space heap xs

private theorem ran (h : Head e) (bound : Initial h.host.program h.host.proc.decl xs args m)
    (call : runHostObserved input name xs fuel policy = .ok (r,bs)) :
    ∃ stop final, exec h.host.program policy fuel (frame h.host.proc args) [] m = .ok (stop,final) := by
  obtain ⟨_,_,stop,final,invoked,callable,_⟩ := (Prepared.checked h.made).invokes.mp call
  have use := (ViveProofs.HostEntry.bound h.made).mpr bound
  have made := (ViveProofs.HostEntry.bound h.made).mpr invoked
  cases made.symm.trans use
  exact ⟨stop,final,by simpa [Scheduler.callable,h.ordinary] using callable⟩

private theorem transfer (c : Optimized e) (bound : Initial c.host.program c.host.proc.decl xs args m) :
    Completed c.host.program c.host.proc policy args m result final ↔
      Completed c.target c.worker.group.root.proc policy args m result final := by
  have left := (Prepared.checked c.made).resolved
  have right := (Inventory.contains c.worker.group.selected).1
  obtain ⟨_,typed⟩ := c.typed
  exact completed_certificate c.checked left right (bound.typed c.forms typed left)

private theorem output (c : Optimized e) (bound : Initial c.host.program c.host.proc.decl xs args m)
    (src : exec c.host.program policy n (frame c.host.proc args) [] m = .ok (a,final))
    (dst : exec c.target policy k (frame c.worker.group.root.proc args) [] m = .ok (b,final))
    (same : Vive.Compiler.Optimization.observed c.host.proc.decl.args.length a =
      Vive.Compiler.Optimization.observed c.worker.group.root.proc.decl.args.length b)
    (actual : Tuple.Behavior e.byValue (e.wrapper.destinations heap) caller e.wrapper.arity e.image.count m
      (exec c.target policy k (frame c.worker.group.root.proc args) [] m) r) :
    Corresponds xs e.byValue e.image.count (e.wrapper.destinations heap) caller (runHostObserved input name xs n policy) r := by
  have room : c.worker.group.root.proc.decl.args.length = e.wrapper.arity + e.image.count :=
    c.worker.form.2.1.symm.trans (congrArg (e.wrapper.arity + ·) e.image.output)
  rw [c.params.2,room] at same
  exact observed c.toHead bound (actual.rebase src dst same)

variable (rt : Vive.C.Views.Runtime.Checked clang header) (hints : Vive.C.Scalar.Helpers)
variable (sized : e.loans.Sized heap) (ok : e.loans.Admitted heap)
variable (objects : ¬e.byValue → Tuple.Writable (e.wrapper.destinations heap) caller e.image.count)

def Reports (input : Checked) (name : String) (xs : List HostInput) (policy : RunPolicy) (answer : Option (List UInt64)) :=
  ∃ fuel r bs, runHostObserved input name xs fuel policy = .ok (r,bs) ∧ packet r = answer

def Delivers (e : Export input name req issued_) (header : String) (clang : Bool) (hints : Vive.C.Scalar.Helpers)
    (heap : Heap) (space : Space) (caller : Store) (answer : Option (List UInt64)) :=
  ∃ fuel result, Bodies.runStatus e.product e.image.args header clang hints heap space caller fuel = some result ∧
    Tuple.Reply e.byValue e.image.count (e.wrapper.destinations heap) caller result answer

/-- Each finite result of either runner has a corresponding result
of the other, with the original host regions and an initialized
packet on success. The C invocation is defined at every budget. -/
structure Equivalent (e : Export input name req issued_) (xs : List HostInput) (policy : RunPolicy) (header : String) (clang : Bool)
    (hints : Vive.C.Scalar.Helpers) (heap : Heap) (space : Space) (caller : Store) : Prop where
  safe : ∀ k, ∃ actual, Bodies.runStatus e.product e.image.args header clang hints heap space caller k = some actual ∧
    actual ≠ .undefined
  forward : ∀ n r bs, runHostObserved input name xs n policy = .ok (r,bs) →
    ∃ k result, Bodies.runStatus e.product e.image.args header clang hints heap space caller k = some result ∧
      Corresponds xs e.byValue e.image.count (e.wrapper.destinations heap) caller (runHostObserved input name xs n policy) result
  reverse : ∀ k ok fields store, Bodies.runStatus e.product e.image.args header clang hints heap space caller k =
    some (.returned ok fields store) → ∃ n, Corresponds xs e.byValue e.image.count (e.wrapper.destinations heap)
      caller (runHostObserved input name xs n policy) (.returned ok fields store)

theorem Equivalent.replies {hints : Vive.C.Scalar.Helpers} (h : Equivalent e xs policy header clang hints heap space caller) :
    Reports input name xs policy reply ↔ Delivers e header clang hints heap space caller reply := by
  constructor
  · rintro ⟨n,r,bs,ran,eq⟩
    obtain ⟨k,result,call,rel⟩ := h.forward n r bs ran
    exact ⟨k,result,call,rel.replies.mp ⟨r,bs,ran,eq⟩⟩
  · rintro ⟨k,result,actual,sent⟩
    obtain ⟨fields,store,rfl⟩ := sent.status
    obtain ⟨n,source⟩ := h.reverse k _ fields store actual
    exact ⟨n,source.replies.mpr sent⟩

private theorem returns (h : Corresponds xs style k dst caller source (.returned b fields store)) :
    ∃ report bytes, source = .ok (report,bytes) := by
  cases h
  exact ⟨_,_,rfl⟩

theorem Equivalent.continues {hints : Vive.C.Scalar.Helpers} (h : Equivalent e xs policy header clang hints heap space caller) :
    (∀ packet_, ¬Reports input name xs policy packet_) ↔
      ∀ k, ∃ active, Bodies.runStatus e.product e.image.args header clang hints heap space caller k = some (.running active) := by
  constructor
  · intro busy k
    obtain ⟨v,read,defined⟩ := h.safe k
    cases v with
    | undefined => contradiction
    | running x => exact ⟨x,read⟩
    | refused =>
      cases parsed : Mapped.parse e.product e.image.args header clang hints with
      | none => simp [Bodies.runStatus,parsed] at read
      | some pair =>
        obtain ⟨w,rt⟩ := pair
        cases run_ : w.runBody e.product.unit.definitions rt heap space caller k <;>
          simp [Bodies.runStatus,parsed,run_,Bodies.statusView,Vive.C.Mapped.Wrapper.refusal] at read
    | returned ok fs store =>
      obtain ⟨n,matched⟩ := h.reverse k ok fs store read
      obtain ⟨r,bs,run_⟩ := returns matched
      exact (busy (packet r) ⟨n,r,bs,run_,rfl⟩).elim
  · intro active pk out
    obtain ⟨k,r,read,done⟩ := h.replies.mp out
    obtain ⟨_,continues⟩ := active k
    obtain ⟨_,_,rfl⟩ := done.status
    cases read.symm.trans continues

private theorem safe (h : Corresponds xs style k dst caller source result) : result ≠ .undefined := by
  cases h with
  | running => intro bad; cases bad
  | returned _ has =>
    obtain ⟨_,_,rfl⟩ := has.status
    intro bad; cases bad

include rt sized ok objects

theorem optimized (c : Optimized e) (repr_ : initial c.toHead space heap xs) :
    Equivalent e xs policy header clang hints heap space caller := by
  obtain ⟨args,mem,bound,arity,cells⟩ := Inputs.bound repr_
  have fits := arity.trans c.params.2
  have code (fuel : Nat) := Bodies.invoke (policy := policy) e rt hints c.worker sized ok fits
    (transport arity c.params.1 cells) objects fuel
  constructor
  · intro k
    obtain ⟨r,run,h⟩ := code k
    exact ⟨r,run,h.defined⟩
  · intro n r bs received
    obtain ⟨source,final,done⟩ := ran c.toHead bound received
    obtain ⟨k,target,took,seen⟩ := (transfer c bound).mp ⟨n,source,done,rfl⟩
    obtain ⟨result,actual,h⟩ := code k
    exact ⟨k,result,actual,output c bound done took seen.symm h⟩
  · intro k flag fields store actual
    obtain ⟨_,call,h⟩ := code k
    have returned := Option.some.inj (call.symm.trans actual)
    obtain ⟨out,took⟩ := h.finite returned
    obtain ⟨n,source,done,seen⟩ := (transfer c bound).mpr ⟨k,out,took,rfl⟩
    rw [returned] at h
    exact ⟨n,output c bound done took seen h⟩

theorem equivalent (c : Certificate e) (repr_ : initial c.head space heap xs) :
    Equivalent e xs policy header clang hints heap space caller := by
  cases c with
  | direct im =>
    have run (fuel : Nat) := correspondence (policy := policy) im rt hints sized ok repr_ objects fuel
    constructor
    · intro n
      obtain ⟨r,issued,h⟩ := run n
      exact ⟨r,issued,safe h⟩
    · intro n _ _ _
      exact ⟨n,run n⟩
    · intro n _ _ _ actual
      obtain ⟨r,issued,h⟩ := run n
      cases Option.some.inj (issued.symm.trans actual)
      exact ⟨n,h⟩
  | optimized im => exact optimized rt hints sized ok objects im repr_

/-- A generated or application-mapped export answers a public host
request if and only if the Reference host runner reports that packet. -/
theorem answers_iff (c : Certificate e) (repr_ : initial c.head space heap xs) :
    Reports input name xs policy reply ↔ Delivers e header clang hints heap space caller reply :=
  (equivalent rt hints sized ok objects c repr_).replies

structure VerifiedFile (files : Vive.Source.Files) (name : String) (req : Request) where
  captured : Mapped.Document files name req
  proof : Certificate captured.issued

def verifyFiles (files : Vive.Source.Files) (name : String) (req : Request := {symbol := "vive_entry"}) :
    Result (VerifiedFile files name req) := do
  let doc ← Mapped.document files name req
  return ⟨doc,← Vive.Compiler.Rendered.Host.verify doc.issued⟩

end ViveProofs.ABI.Mapped.Host
