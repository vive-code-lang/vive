-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.ABI.Tuple.Packet
import Vive.Compiler.ValueABI.Rendered.Artifact

/-!
# From the resolved value program to its public C function

The lexical and C readers identify the same selected procedure. Its
physical frame determines the arity and result width seen by both.
The source and C interpreters can require different budgets.
-/
namespace ViveProofs.ABI.Tuple
open Vive.C.Scalar
open Vive.Core Reference Reference.Machine
open Vive.Compiler.Correspondence
open Vive.Compiler.ValueABI (Signature entryArgs words)
open Vive.Compiler.ValueABI.Rendered (Artifact Schema)
open Vive.Compiler.Optimization (observed)
open Renderer.Optimization (Completed)
variable {sig : Schema}

theorem argument_values (xs : List UInt64) : args (words xs) xs.length = xs.map transport := by
  apply List.ext_getElem (by simp [args])
  intro i _ h
  have inside : i < xs.length := by simpa using h
  simp [args,words,inside,transport]

private theorem defined (p : Behavior style dst caller n k m source actual) : actual ≠ .undefined := by
  cases p with
  | returned _ _ sent => cases sent <;> simp
  | _ => simp [declined]

def Returned (c : Artifact sig graph target style action mode) (xs : List UInt64) (dst : Destinations) (caller : Store)
    (value : Option Lexical.Packet) :=
  ∃ fuel, Reply style sig.width dst caller (run c.call (words xs) dst caller fuel) value

variable (c : Artifact sig graph target style action mode) (l : Lexical.Validation p graph names root target form)

theorem invocation (count : xs.length = sig.arity) :
    run c.call (words xs) dst caller fuel =
      runTuple c.call.text c.call.body.image.definition.text (xs.map transport) dst caller fuel c.call.product.unit.definitions := by
  simp only [run,←count,argument_values]

theorem selected_proc : c.origin.proc = l.entry.proc := Option.some.inj (c.origin.selected.symm.trans l.selected)

include c in
theorem counts : sig.arity = l.entry.profile.arity ∧ sig.width = l.entry.profile.result.width := by
  have abi := word_frame_abi c.origin.physical
  rw [selected_proc c l] at abi
  have out := abi.width.symm.trans l.width
  have left := abi.arity
  have right : l.entry.proc.decl.args.length = l.entry.profile.arity + l.entry.profile.result.width := l.entry.valid.arity
  omega

private theorem start_eq (count : xs.length = sig.arity) :
    frame c.origin.proc (sig.args (words xs)) = Lexical.start l.entry.proc xs l.entry.profile.result.width := by
  simp only [Lexical.start,selected_proc c l,Schema.args,← count,incoming,(counts c l).2]

variable {xs : List UInt64} (len : xs.length = sig.arity) (ranges : DestinationsOK c.call.public_.adapter dst)
  (objects : Objects c.call.public_.adapter dst caller)
include l len ranges objects

theorem lexical_to_c (produced : p.produces root xs value) : Returned c xs dst caller value := by
  obtain ⟨fuel,slots,ran,emit⟩ := (l.emits_iff (policy := {}) (mem := {}) (len.trans (counts c l).1)).mp produced
  rw [← start_eq c l len] at ran
  let result := observed (sig.arity+sig.width) (.returned value.isSome slots)
  have source : Completed graph c.origin.proc {} (sig.args (words xs)) {} result {} :=
    ⟨fuel,_,ran,by rw [c.origin.physical.1]⟩
  obtain ⟨_,budget,rec⟩ := delayed_receipt c.origin c.call.body (direct_within c.call objects ranges) source
  rw [len,← (counts c l).2] at emit
  exact ⟨budget,reply emit rec⟩

/-- Every terminating C call recovers a finite computation of the
resolved source and publishes exactly its result. -/
theorem c_to_lexical (finished : run c.call (words xs) dst caller fuel = .returned ok fields store) :
    ∃ value, p.produces root xs value ∧ Reply style sig.width dst caller (.returned ok fields store) value := by
  obtain ⟨_,_,_,ok_⟩ := direct_within (policy := {}) (m := {}) (w := words xs) c.call objects ranges fuel
  obtain ⟨_,⟨_,out,ran,rfl⟩,rec⟩ := receipt_reference c.origin c.call.body ok_ finished
  change exec graph _ _ (frame c.origin.proc (sig.args (words xs))) [] _ = _ at ran
  rw [start_eq c l len] at ran
  have done := Provider.Execution.of_exec (host := ()) (oracle := Provider.closed) ran
  obtain ⟨value,slots,src,published,eq,_⟩ := l.observe (len.trans (counts c l).1) done
  rw [eq,c.origin.physical.1] at rec
  have emit := published.1
  rw [len,← (counts c l).2] at emit
  exact ⟨value,src,reply emit rec⟩

theorem lexical_iff : p.produces root xs value ↔ Returned c xs dst caller value := by
  constructor
  · exact lexical_to_c c l len ranges objects
  · rintro ⟨fuel,actual⟩
    obtain ⟨_,_,done⟩ := actual.status
    obtain ⟨_,src,reply_⟩ := c_to_lexical c l len ranges objects done
    rw [done] at actual
    rwa [reply_.unique actual] at src

theorem continues_iff : (∀ value, ¬p.produces root xs value) ↔
    ∀ fuel, ∃ st, run c.call (words xs) dst caller fuel = .running st := by
  constructor
  · intro absent fuel
    cases at_ : run c.call (words xs) dst caller fuel with
    | undefined =>
      obtain ⟨_,_,_,ok⟩ := direct_within (policy := {}) (m := {}) (w := words xs) c.call objects ranges fuel
      exact (defined ok at_).elim
    | running st => exact ⟨st,rfl⟩
    | returned flag fields store =>
      obtain ⟨v,source,_⟩ := c_to_lexical c l len ranges objects at_
      exact (absent v source).elim
  · intro pending v source
    obtain ⟨fuel,sent⟩ := lexical_to_c c l len ranges objects source
    obtain ⟨_,_,done⟩ := sent.status
    obtain ⟨_,still⟩ := pending fuel
    cases done.symm.trans still

omit l len ranges objects in
theorem canonical_packet {sig : Signature env fn} (c : Artifact sig graph target style action mode)
    (ranges : DestinationsOK c.call.public_.adapter dst) (objects : Objects c.call.public_.adapter dst caller)
    (result : Vive.Compiler.ValueABI.Results.Returns graph sig c.origin.proc)
    (done : Returned c xs dst caller (some packet)) : ∃ v, Vive.Compiler.ValueABI.Encoding sig.output v packet := by
  obtain ⟨fuel,sent⟩ := done
  obtain ⟨_,_,finished⟩ := sent.status
  obtain ⟨_,_,_,ok_⟩ := direct_within (policy := {}) (m := {}) (w := words xs) c.call objects ranges fuel
  obtain ⟨_,run,rec⟩ := receipt_reference c.origin c.call.body ok_ finished
  obtain ⟨value,raw,encoded,delivered⟩ := canonical_receipt (result _) c.origin.physical.1 run rec
  have same := sent.unique (right := some raw) ⟨encoded.size,finished.symm ▸ delivered⟩
  cases Option.some.inj same
  exact ⟨value,encoded⟩

end ViveProofs.ABI.Tuple
