-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Expressions.History.Maps
import ViveProofs.Expressions.History.Source

/-! The sequence of concrete native replies from one infinite
    lexical execution gives a deterministic replay. -/
namespace ViveProofs.Expressions.Progress.Source
open Vive.Core Reference Vive.Compiler.Correspondence
open Region.Reference (World)
open Lexical.SmallStep (Diverges)
variable {enabled : Bool} {arbiter : Option String} {oracle : Provider.Oracle σ} {p : Lexical.Borrowed.Program}

private abbrev run (enabled : Bool) (arbiter : Option String) (p : Lexical.Borrowed.Program) (o : Provider.Oracle σ) := p.on (.host enabled o arbiter)
private def lift (a : World σ) (i : Nat) : World (σ × Nat) := (a.1,a.2,i)

theorem recorded : Diverges (run enabled arbiter p oracle) key xs a ↔ ∃ plan, Diverges (run enabled arbiter p (resolve oracle plan)) key xs (lift a 0) :=
  History.Source.diverges.symm.trans ((History.Source.process p enabled arbiter).replies_only.trans
    (exists_congr fun _ => History.Source.diverges))

end ViveProofs.Expressions.Progress.Source
