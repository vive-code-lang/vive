-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.BankLifetime.Rules
import Vive.Core.IR.ControlFlow

namespace Vive.Core.Reference.BankLifetime
namespace Unsaved

variable {q : CheckedProc} {i : Nat}

/-- Without an earlier save, a restore takes the refusal edge. -/
def successors : Instr → List Nat
  | .step (.bank (.restore ..)) _ n => [n]
  | ins => ins.successors

def visits (q : CheckedProc) := (Vive.ControlFlow.reachable q.code.size fun i => successors q.code[i]!).toOption.getD #[]

def includes (size : Nat) (seen : Array Bool) (i : Nat) := i < size && seen[i]!
abbrev here (q : CheckedProc) := includes q.code.size (visits q)

def simple : Op → Bool
  | .drop .. | .choice => true
  | op => ordinary op || (destinations op).isSome

def permitted (size : Nat) (seen : Array Bool) (y n : Nat) : Op → Bool
  | .bank (.restore ..) => includes size seen n
  | op => simple op && includes size seen y && includes size seen n

def permits (size : Nat) (seen : Array Bool) : Instr → Bool
  | .step op y n => permitted size seen y n op
  | .jump y => includes size seen y
  | .ret _ | .fault => true

def routes (q : CheckedProc) (seen : Array Bool) :=
  includes q.code.size seen 0 ∧ ∀ i : Fin q.code.size, seen[i.val]! → permits q.code.size seen q.code[i.val]
instance (q seen) : Decidable (routes q seen) := by unfold routes; infer_instance

/-- Reachable instructions cannot issue banks or save words. Checking
    a graph with restore refusal edges can rule out an allocation even
    when the literal body contains an issuer. -/
abbrev BeforeSave (q : CheckedProc) := routes q (visits q)

theorem BeforeSave.at (h : BeforeSave q) (loc : here q i) (site : q.code[i]? = some ins) :
    permits q.code.size (visits q) ins := by
  obtain ⟨inside,rfl⟩ := Array.getElem?_eq_some_iff.mp site
  exact h.2 ⟨i,inside⟩ (Bool.and_eq_true_iff.mp loc).2

end Unsaved

end Vive.Core.Reference.BankLifetime
