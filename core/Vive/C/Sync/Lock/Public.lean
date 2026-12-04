-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Lock.Ordinary
import Vive.C.Sync.Native.Export

/-! Read the emitted public wrapper, including its one input word, private output, cancellation mask and restoration. A worker result is copied to the caller only on success. Installation, input mapping and the staged result refer to the same private worker as the interaction proof. -/
namespace Vive.C.Sync.Lock

open Callback.Workers (Program)
open Native (published Receipt)
variable {c : Config}

def suggest (p : Core.Checked) (q : Core.CheckedProc) : Option Config := do
  let [seed,ok,no] := q.code.toList.filterMap (fun ins => match ins with
    | .step (.set _ (.lit n)) .. => some n
    | _ => none) | none
  let [cap] := p.procs.flatMap (fun f => f.code.toList.filterMap (fun ins => match ins with
    | .step (.cmp .lt _ (.lit n)) .. => some n
    | _ => none)) | none
  return ⟨seed,cap,ok,no⟩

def target (u : TranslationUnit) (entry : String) := u.definitions.findSome? (Native.masked 1 entry)

structure Published where
  value : Receipt
  journal : List (Event UInt64)
  heap : Heap
  effects : List Effect

def deliver (old : Option UInt64) (out : Outcome) : Option Published := do
  let receipt ← Native.publish old {out.value with slots := out.value.slots.tail}
  return ⟨receipt,out.journal,out.heap,out.effects⟩

private theorem delivery :
    deliver old ⟨returned n val,xs,h,es⟩ = some ⟨published old val,xs,h,es⟩ := by cases val <;> rfl

def invoke (u : TranslationUnit) (entry header text : String) (n : UInt64) (old : Option UInt64)
    (service : Service) (h : Heap) (fuel : Nat) := do
  let worker ← target u entry
  let out ← execute (program u) worker header text modes (args n) service h fuel
  deliver old out

structure Image (u : TranslationUnit) (entry sym : String) (c : Config) : Prop where
  wrapper : target u entry = some sym
  validated : Plan (program u) sym c

instance : Decidable (Image u entry sym c) :=
  decidable_of_iff' (target u entry = some sym ∧ Plan (program u) sym c) ⟨fun i => ⟨i.wrapper,i.validated⟩,fun ⟨a,b⟩ => ⟨a,b⟩⟩

theorem Image.completes (i : Image u entry sym c) (lib : Library header text) (ready : Ready h x k)
    (choices : offers h actor service 0 ((values c n x).events k)) (budget : ((values c n x).events k).length ≤ fuel) :
    ∃ es, Issued header text service 0 h ((values c n x).events k) h es ∧
      invoke u entry header text n old service h fuel = some ⟨published old ((values c n x).answer k),(values c n x).events k,h,es⟩ := by
  obtain ⟨es,trace,got⟩ := i.validated.completes lib ready choices budget
  exact ⟨es,trace,by simp [invoke,i.wrapper,got,delivery]⟩

theorem Image.ordinary (i : Image u entry sym c) (lib : Library header text) (valid : Choices.valid h e) (n : UInt64) :
    ∃ es, invoke u entry header text n old e.usual h 15 =
      some ⟨published old (e.answer c n),(values c n e.keys).events e.path,h,es⟩ := by
  obtain ⟨es,done_⟩ := i.validated.ordinary lib valid n
  exact ⟨es,by simp [invoke,i.wrapper,done_,delivery]⟩

end Vive.C.Sync.Lock
