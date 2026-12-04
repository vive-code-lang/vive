-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Workers.Observation

/-! The private worker in an emitted unit and its selected source body are checked independently. For every admitted input they both terminate through the parsed C provider. Observations agree on the full C request, the boolean result, the live nominal values, and the resulting provider state. -/
namespace Vive.C.Sync.Workers

open Atomic (Allocator State Outcome)
open Core.Reference.Library.Dialogue (Replays)

def Plan : Role → Core.Checked → Core.CheckedProc → Type
  | .atomic op,p,q => Atomic.Public.Plan op p q
  | .token op,p,q => PLift (op.checked p q)

def source? (role : Role) (p : Core.Checked) (q : Core.CheckedProc) : Option (Plan role p q) :=
  match role with
  | .atomic op => Atomic.Public.select op p q
  | .token op => if h : op.checked p q then some ⟨h⟩ else none

structure Binding (p : Core.Checked) (q : Core.CheckedProc) (u : TranslationUnit) (sym : String) (r : Role) where
  names : Names
  arity : q.decl.args.length = (signature r names).length
  src : Plan r p q
  dst : Passed (Callback.Workers.linked u) sym r names

def types (w : Callback.Workers.Code) : Option Names :=
  w.modes.findSome? fun v => match v.shape with
    | .record label 1 => some ⟨label,""⟩
    | .box outer inner => some ⟨inner,outer⟩
    | _ => none

def connectWith (p : Core.Checked) (q : Core.CheckedProc) (u : TranslationUnit) (prog : Callback.Workers.Program)
    (parsed : prog = Callback.Workers.linked u) (sym : String) (r : Role) :
    Option (Binding p q u sym r) := do
  let src ← source? r p q
  let names ← types (←Callback.Workers.find prog sym)
  if h : q.decl.args.length = (signature r names).length ∧ Passed prog sym r names then
    some ⟨names,h.1,src,parsed ▸ h.2⟩
  else none

def connect (p : Core.Checked) (q : Core.CheckedProc) (u : TranslationUnit) :=
  connectWith p q u (Callback.Workers.linked u) rfl

def SourceRun (b : Binding p q u sym r) (text : String) (a : Allocator) (h : State)
    (policy : Core.RunPolicy) (m : Core.Reference.Memory) (x y z : UInt64) (out : Outcome) :=
  Replays (Atomic.driver text a) p policy q (input r b.names x y z) m h (result_ r b.names x y z out.reply) m (h.next out)

theorem Binding.source (b : Binding p q u sym r) (runtime : Atomic.Checked text)
    {a : Allocator} {h : State} (live : Atomic.Live h.heap) (ready : Atomic.Ready h.heap (r.request x y z (a h)))
    (ran : Atomic.run text h.heap (r.request x y z (a h)) = some out) : SourceRun b text a h policy m x y z out := by
  unfold SourceRun
  cases r with
  | atomic op =>
    let action := (Role.atomic op).request x y z (a h)
    have plan : Atomic.Public.Plan action.op p q := by rw [Role.operation]; exact b.src
    have run_ := Atomic.Public.replay (policy := policy) (mem := m) plan runtime (Role.atomic op).allocation ran
    rw [atomicInput (alloc := a h),atomicResult (alloc := a h)]
    exact replays (b.arity.trans (width _)) run_
  | token op =>
    obtain ⟨s,event,stop,offer,run_,_,rec,_⟩ := Cancel.receipted runtime b.src.down a h live ready policy m
    cases Option.some.inj (offer.symm.trans ran)
    rw [tokenInput,tokenResult rec]
    exact run_

def Equivalent (b : Binding p q u sym r) (text : String) (a : Allocator) (h : State)
    (policy : Core.RunPolicy) (m : Core.Reference.Memory) (x y z : UInt64) :=
  let call := r.request x y z (a h)
  ∃ out, Atomic.run text h.heap call = some out ∧
    Completed u sym r b.names text a h x y z out ∧ SourceRun b text a h policy m x y z out ∧
    Atomic.spec h.project call = some ((h.next out).project,out.reply) ∧ Atomic.Live out.heap

theorem Binding.equivalent (b : Binding p q u sym r) (runtime : Atomic.Checked text)
    (a : Allocator) (h : State) (live : Atomic.Live h.heap) (ready : Atomic.Ready h.heap (r.request x y z (a h)))
    (policy : Core.RunPolicy) (m : Core.Reference.Memory) : Equivalent b text a h policy m x y z := by
  obtain ⟨out,ran⟩ := runtime.total ready
  have eq := runtime.refines live ready
  rw [ran] at eq
  exact ⟨out,ran,b.dst.completed runtime ran,b.source runtime live ready ran,eq.symm,runtime.live live ready ran⟩

end Vive.C.Sync.Workers
