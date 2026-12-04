-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Expressions.Execution
import ViveProofs.Expressions.Progress.Local
import ViveProofs.Expressions.Progress.Relink
import ViveProofs.Expressions.Progress.Nondeterminism

/-! A lexical program read from retained documents diverges precisely
    when the corresponding selected worker executes infinitely many
    instructions. This includes calls that never return. -/
namespace ViveProofs.Expressions.Progress
open Vive.Core Reference Vive.Compiler.Correspondence
open Lexical.Borrowed (Actuals)
open ViveProofs.Divergence (Diverges)

def Compiled (built : Result Checked) (target : String) (policy : RunPolicy) (oracle : Provider.Oracle σ)
    (xs : Actuals) (mem : Memory) (host : σ) :=
  ∃ input g names proc, built = .ok input ∧ input.prepareRoots target = .ok (g,names) ∧
    g.findProc? target = some proc ∧ Diverges g policy oracle (entry proc xs mem host)

def Hosted (source : Result Lexical.Borrowed.Program) (name : String) (policy : RunPolicy) (oracle : Provider.Oracle σ)
    (xs : Actuals) (mem : Memory) (host : σ) :=
  ∃ p, source = .ok p ∧ Lexical.SmallStep.Diverges ((p.serial policy).on (.host true oracle)) name xs (mem,host)

variable {α : Type} {meaning : α → Lexical.Borrowed.Program} {src : Result α} {nominal enabled : Bool} {oracle : Provider.Oracle σ}
    {format : α → Lexical.Encoding}

private theorem selected (c : Views.Translation meaning src built name target enabled nominal format) :
    Compiled built target policy oracle xs mem host ↔ Diverges c.graph policy oracle (entry c.lexical.entry.proc xs mem host) := by
  simp [-Checked.findProc?_eq,Compiled,c.built,c.selected,c.lexical.selected]

theorem compiled_iff (c : Views.Translation meaning src built name target false nominal format)
    (input : Execution.Accepted (src.map meaning) name xs nominal) :
    Execution.Unending (src.map meaning) name xs policy mem ↔ Compiled built target policy oracle xs mem host := by
  rw [selected c]
  simpa [Execution.Unending,c.original] using
    provider_iff (oracle := oracle) (host := host) (mem := mem) (policy := policy) ((Execution.accepted_iff c).mp input)

theorem hosted_iff (c : Views.Translation meaning src built name target true nominal format)
    (input : Execution.Accepted (src.map meaning) name xs nominal)
    (service : Lexical.HostFrame.conforms c.graph oracle) :
    Hosted (src.map meaning) name policy oracle xs mem host ↔ Compiled built target policy oracle xs mem host := by
  rw [selected c]
  simpa [Hosted,c.original] using may_iff (mem := mem) (state := host) (policy := policy)
    c.lexical ((Execution.accepted_iff c).mp input) (fun _ => service)

end ViveProofs.Expressions.Progress
