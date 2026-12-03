-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Lexical.Certificate

namespace ViveProofs.Scheduling.Lexical
open Vive.Core Reference

open Vive.Compiler.Correspondence.Lexical (resultWidth Packet Encoding)
open Vive.Compiler.Correspondence.Lexical.Borrowed (Actuals aligned returned output)
open ViveProofs.Concurrency
open Vive.Runtime.Service (RunOptions)

/-- A concrete schedule returns the parent result words and
    descriptors, and the final memory of the worker group. -/
def emits (p : Checked) (q : CheckedProc) (cfg : RunOptions) (policy : RunPolicy) (xs : Actuals) (mem : Memory)
    (value : Option Packet) (final : Memory) (layout := Encoding.packet) :=
  aligned q xs ∧ ∃ ticks slots held banks w,
    (entry p q cfg policy xs mem).run ticks = .ok (.returned (.returned (layout.flag value) slots) held banks,w) ∧
      w.memory = final ∧ layout.exposed xs.length (resultWidth q) value slots ∧ returned xs slots

namespace Certificate
variable (c : Certificate src p name target denials nominal layout)

/-- The source semantics includes capture, admission, await,
    ordinary refusal, returned constructors and the continuation. -/
theorem emits_iff (args : c.input xs mem) :
    (src.serial policy denials).produces name xs mem value final ↔ emits p c.proc cfg policy xs mem value final layout := by
  rw [serial_iff c.lexical (requirements.mp args).1]
  constructor
  · rintro ⟨aligned_,fuel,slots,run,out⟩
    obtain ⟨ticks,held,banks,world,done,memory⟩ := (c.equivalent (cfg := cfg) args).mp ⟨fuel,run⟩
    exact ⟨aligned_,ticks,slots,held,banks,world,done,memory,out⟩
  · rintro ⟨aligned_,ticks,slots,held,banks,w,run,memory,out⟩
    obtain ⟨fuel,done⟩ := (c.equivalent args).mpr ⟨ticks,held,banks,w,run,memory⟩
    exact ⟨aligned_,fuel,slots,done,out⟩

theorem backward (args : c.input xs mem) (align : aligned c.proc xs)
    (run : (entry p c.proc cfg policy xs mem).run ticks = .ok (.returned stop held banks,w)) :
    ∃ value slots, (src.serial policy denials).produces name xs mem value w.memory ∧
      stop = .returned (layout.flag value) slots ∧ output c.lexical.entry.profile xs value slots := by
  obtain ⟨_,done⟩ := (c.equivalent args).mpr ⟨ticks,held,banks,w,run,rfl⟩
  obtain ⟨v,slots,produced,_,st,values⟩ := serial_back c.lexical (requirements.mp args).1 align
    (Provider.Execution.of_exec (oracle := Provider.closed) (host := ()) done)
  exact ⟨v,slots,produced,st,values⟩

/-- One source result fixes the exact number of scheduled turns
    required in every interleaving. All sufficient selector
    sequences return the same frame and final memory. -/
theorem duration (args : c.input xs mem) (yes : (src.serial policy denials).produces name xs mem value final) :
    let call := entry p c.proc cfg policy xs mem
    ∃ n slots, layout.exposed xs.length (resultWidth c.proc) value slots ∧ returned xs slots ∧
      ∀ ticks, (∀ {stop held banks w}, call.run ticks = .ok (.returned stop held banks,w) → n ≤ ticks.length) ∧
        (n ≤ ticks.length → ∃ held banks w, call.run ticks = .ok (.returned (.returned (layout.flag value) slots) held banks,w) ∧
          w.memory = final) := by
  obtain ⟨_,ticks,slots,_,_,_,run,rfl,output_,restored⟩ := (c.emits_iff (cfg := cfg) args).mp yes
  have conn := c.connection (cfg := cfg) (policy := policy) args
  exact ⟨_,slots,output_,restored,fun _ => ⟨fun first => (conn.result run first).1 rfl,conn.run run⟩⟩

end Certificate

end ViveProofs.Scheduling.Lexical
