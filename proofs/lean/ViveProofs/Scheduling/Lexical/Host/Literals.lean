-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Lexical.Host.Observed
import ViveProofs.Scheduling.Lexical.Host.Relocation.Start
import ViveProofs.Scheduling.Lexical.Host.Relocation.Evaluation

namespace ViveProofs.Scheduling.Lexical.Host
open Vive.Core Reference

open Vive.Compiler.Correspondence.Lexical
open Relocation (prepend actual)

private theorem report_pool (d : Proc) (bs : Array ByteArray) (v : Option Packet) (m : Memory) :
    report d bs.size v ((prepend bs).mem m) = report d 0 v m := by
  simp [report,prepend,Nat.add_sub_cancel_left]

/-- The lexical evaluator observes exactly the same replies and
    host bytes when external regions start at index zero. -/
theorem literal_pool (program : Result Borrowed.Program) (pool : Array (Array UInt8)) :
    evaluate program name header pool inputs n policy = evaluate program name header #[] inputs n policy := by
  let x := prepend (pool.map ByteArray.mk)
  unfold evaluate
  cases program.toOption with
  | none => rfl
  | some p =>
    simp only [bind,Option.some_bind]
    cases p.find name with
    | none => rfl
    | some d =>
      simp only [Option.some_bind]
      rw [Relocation.host_start pool]
      cases start #[] d.decl.params inputs with
      | none => rfl
      | some init =>
        obtain ⟨vs,m⟩ := init
        simp only [Option.map,Prod.map,Option.some_bind]
        rw [Relocation.evaluates x (p.serial policy) n name vs m]
        cases (p.serial policy).evaluate n name vs m with
        | none => rfl
        | some pair =>
          obtain ⟨log,v,fin⟩ := pair
          change some (report header pool.size v (x.mem fin)) = some (report header 0 v fin)
          simpa [x] using report_pool header (pool.map ByteArray.mk) v fin

end ViveProofs.Scheduling.Lexical.Host
