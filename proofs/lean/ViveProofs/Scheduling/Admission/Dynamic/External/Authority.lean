-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.External.Source
import ViveProofs.Scheduling.Admission.Dynamic.External.Agreement

namespace ViveProofs.Scheduling.Admission.Dynamic.External
open Vive.Core Reference

open Vive.Compiler.Correspondence
open Lexical.SmallStep (Inputs dispatch permission)
open Lexical (Packet HostFrame emitted resultWidth)
open Lexical.Borrowed (aligned returned)

variable {driver : Provider.Oracle σ} (c : Sequential src p name target nominal true) (ok : c.valid xs)
  (fit : aligned c.proc xs) (h : HostFrame.conforms p driver)

theorem inputs (c : Sequential src p name target nominal enabled) (ok : c.valid xs) (fit : aligned c.proc xs) :
    Inputs c.lexical xs := ⟨by rw [c.worker]; exact fit,ok⟩

abbrev initial (src : Lexical.Borrowed.Program) := Lexical.SmallStep.start src

theorem shaped {ch : Lexical.Borrowed.Channel} {x z : ch.carrier} (v : ((src.serial pol).on ch).produces name xs x val z) : aligned c.proc xs := by
  obtain ⟨fn,_,_,_,look,read,_⟩ := Lexical.Borrowed.Program.produces_iff.mp v
  change src name = some fn at look
  cases Option.some.inj (c.lexical.entry.body.symm.trans look)
  have given := c.lexical.entry.valid.carriers.aligned.mp (Option.isSome_iff_exists.mpr ⟨_,read⟩)
  rw [c.worker] at given
  exact given

abbrev family (c : Sequential src p name target nominal true) (pol : RunPolicy) := c.lexical.family.serial pol

include c ok fit h

theorem authority {x : Store σ} (path : Lexical.SmallStep.Path (dispatch (program src pol (Virtual.symbol p) driver))
    (initial src name xs) x dest y) :
    Lexical.SmallStep.Safe (permission (family c pol)) (Lexical.SmallStep.answersOf (family c pol) (supply p pol driver)) dest y :=
  Lexical.SmallStep.prefix_safe (c.lexical.closed.serial pol) (c.lexical.entry.serial pol)
    (available (pol := pol) h) rfl (inputs c ok fit).fits (inputs c ok fit).1 path

/-- Every reachable state of the reserved-supplier interpreter
    has precisely the successors of the original lexical source. -/
theorem coupled {x : Store σ} :
    Agreement.EqualFrom (dispatch (program src pol (Virtual.symbol p) driver)) (dispatch (ch := channel driver) (source src pol driver))
      (initial src name xs) x := by
  let cert := c.lexical
  let family := cert.family.serial pol
  have hidden : family.reserved = some (Virtual.symbol p) := c.hidden
  have law : Agreement.Same (permission family) (dispatch (program src pol (Virtual.symbol p) driver))
      (dispatch (ch := channel driver) (source src pol driver)) := fun ok => agrees (offers hidden ok)
  intro code w dest y path
  have valid := authority c ok fit h path
  exact ⟨Agreement.tick law valid,Agreement.tick (fun yes => (law yes).symm) valid⟩

omit fit in
theorem produces {x z : Store σ} :
    (program src pol (Virtual.symbol p) driver).produces name xs x val z ↔ (source src pol driver).produces name xs x val z := by
  have all (given : aligned c.proc xs) :
      (program src pol (Virtual.symbol p) driver).produces name xs x val z ↔ (source src pol driver).produces name xs x val z := by
    rw [←Lexical.SmallStep.returns_iff,←Lexical.SmallStep.returns_iff]
    exact Agreement.paths (coupled c ok given h)
  exact ⟨fun r => (all (shaped c r)).mp r,fun r => (all (shaped c r)).mpr r⟩

omit fit in
/-- A complete lexical result, including the final external
    state and grant cursor, agrees with the original serial
    graph. The supplier only sees calls to its own leaves. -/
theorem result_iff {x z : Store σ} :
    (source src pol driver).produces name xs x v z ↔
      aligned c.proc xs ∧ ∃ slots n, Run p pol driver (entry c.proc xs) [] x n (.returned v.isSome slots) z ∧
        emitted xs.length (resultWidth c.proc) v slots ∧ returned xs slots :=
  (produces c ok h).symm.trans (serial_iff c ok h)

end ViveProofs.Scheduling.Admission.Dynamic.External
