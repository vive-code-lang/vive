-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.External.Reflection

namespace ViveProofs.Scheduling.Admission.Dynamic.External
open Vive.Core Reference

open Machine (Frame Continuation Stop Next)
open ViveProofs.Concurrency.Serial (Known)

variable {p : Checked} {pol : RunPolicy} {f : Frame} {driver : Provider.Oracle σ}
open Vive.Compiler.Correspondence.Lexical (Packet HostFrame emitted resultWidth)
open Vive.Compiler.Correspondence.Lexical.Borrowed (Program Actuals aligned returned)
open Vive.Compiler.Correspondence.Lexical.Task (answer)

abbrev Run (p : Checked) (pol : RunPolicy) (driver : Provider.Oracle σ) := Traversal (Step p pol driver)

theorem forward : Extends (Step p pol driver) p pol (supply p pol driver) :=
  ⟨fun seen h => h.known seen,fun mem h => h.offered mem⟩

theorem Run.offered (r : Run p pol driver f ks x n result_ z) (known : Known p f ks) :
    Provider.Execution (Virtual.graph p) pol (supply p pol driver) ((Virtual.map p).frame f) ((Virtual.map p).stack ks)
      x.1 x.2 result_ z.1 z.2 := r.transfer forward known

theorem run_iff (known : Known p f ks) :
    (∃ n, Run p pol driver f ks x n result_ z) ↔
      Provider.Execution (Virtual.graph p) pol (supply p pol driver) ((Virtual.map p).frame f) ((Virtual.map p).stack ks)
        x.1 x.2 result_ z.1 z.2 :=
  traversal_iff forward reflected known

abbrev program (src : Vive.Compiler.Correspondence.Lexical.Borrowed.Program) (pol : RunPolicy) (key : String) (driver : Provider.Oracle σ) :=
  (src.serial pol).on (.host true (offered key pol driver) (some key))

theorem available (h : HostFrame.conforms p driver) :
    Vive.Compiler.Correspondence.Lexical.Launch.supplies (Virtual.graph p) (some (Virtual.symbol p))
      (true → HostFrame.conforms (Virtual.graph p) (supply p pol driver)) :=
  ⟨⟨_,Virtual.active p,rfl⟩,fun _ => conforms h⟩

/-- Lexical calls to native procedures transfer their replies,
    memory and host states. Only launch requests draw a bit.
    Provider availability and determinism are independent. -/
theorem serial_iff (c : Sequential src p name target nominal true) (ok : c.valid xs) (h : HostFrame.conforms p driver) :
    (program src pol (Virtual.symbol p) driver).produces name xs x v z ↔
      aligned c.proc xs ∧ ∃ slots n, Run p pol driver (entry c.proc xs) [] x n (.returned v.isSome slots) z ∧
        emitted xs.length (resultWidth c.proc) v slots ∧ returned xs slots := by
  have source_ : (program src pol (Virtual.symbol p) driver).produces name xs x v z ↔
      Vive.Compiler.Correspondence.Lexical.Borrowed.executes (Virtual.graph p) (Virtual.worker p c.proc)
        pol (supply p pol driver) xs x v z := by
    rw [←c.worker]
    exact (c.lexical.entry.serial pol).allowed_iff (c.lexical.closed.serial pol) (available h) rfl (c.fits ok)
  exact source_.trans (executes_iff forward reflected c.selected)

end ViveProofs.Scheduling.Admission.Dynamic.External
