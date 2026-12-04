-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Expressions.History.Physical
import ViveProofs.Expressions.History.Source
import ViveProofs.Expressions.History.Match
import ViveProofs.Expressions.Progress.Program

/-! A serial lexical invocation and its selected worker have the same
    complete native histories on infinite runs. For any particular
    run there is a matching run on the other side. Every response,
    prepared call and surrounding host state occurs at the same
    position in their ordered receipt sequences. -/
namespace ViveProofs.Expressions.History
open Vive.Core Reference Vive.Compiler.Correspondence
open Progress (Tape count bump Allowed Records)
open Vive.Analysis (Infinite)

open Lexical.Borrowed (Actuals)
open Region.Reference (World)
open Progress (entry)

abbrev Source.steps (p : Lexical.Borrowed.Program) (en : Bool) (k : Option String) (o : Provider.Oracle σ) :=
  (Source.process p en k).labelled o

abbrev Physical.steps (g : Checked) (policy : RunPolicy) (o : Provider.Oracle σ) := (Physical.process g policy).labelled o

def Source.initial (p : Lexical.Borrowed.Program) (name : String) (xs : Actuals) (w : World σ) :=
  ((Lexical.SmallStep.start p name xs,w.1),w.2)

def Physical.initial (q : CheckedProc) (xs : Actuals) (w : World σ) :=
  (Physical.body (entry q xs w.1 w.2),w.2)

variable {enabled nominal : Bool} {policy : RunPolicy} {oracle : Provider.Oracle σ} {w : World σ}
  (c : Lexical.Borrowed.Certificate p g name target denials enabled nominal format arbiter)
  (input : Lexical.SmallStep.Inputs c xs) (native : Lexical.Launch.supplies g arbiter (enabled → Lexical.HostFrame.conforms g oracle))
include c input native

theorem selected : Source.history (p.serial policy denials) enabled arbiter oracle name xs w t ↔
    Physical.history g policy oracle (entry c.entry.proc xs w.1 w.2) t := by
  rw [Source.precise,Physical.precise]
  apply Minimal.transfer
  intro k
  exact Progress.deterministic (oracle := replay oracle k) c input (valid native) functional

theorem forward :
    Reproduces (Source.steps (p.serial policy denials) enabled arbiter oracle) (Source.initial p name xs w)
      (Physical.steps g policy oracle) (Physical.initial c.entry.proc xs w) :=
  reuse (fun _ => (selected c input native).mp)

theorem backward :
    Reproduces (Physical.steps g policy oracle) (Physical.initial c.entry.proc xs w)
      (Source.steps (p.serial policy denials) enabled arbiter oracle) (Source.initial p name xs w) :=
  reuse (fun _ => (selected c input native).mpr)

end ViveProofs.Expressions.History
