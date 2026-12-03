-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Denials
import Vive.Compiler.Correspondence.Lexical.Borrowed.Permissions
import Vive.Compiler.Correspondence.Regions.Interpretation

/-! Stateful lexical executions thread the byte memory through each
    completed request. A call resolves its source name, binds its actual
    views and recurses. Finite trees admit an arbitrary nesting depth. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core.Reference
namespace Borrowed

structure Definition where
  decl : Declaration
  resolve : String → Option String

abbrev Admission := String → String → Bool

structure Program where
  find : String → Option Definition
  grant : Admission := fun _ _ => true

instance : CoeFun Program (fun _ => String → Option Definition) := ⟨Program.find⟩

def Program.scheduled (p : Program) (admit : Admission) := {p with grant := admit}

def Program.serial (p : Program) (policy : Core.RunPolicy) (denials : Denials := []) := p.scheduled (denials.allow policy)

def Program.agrees (p : Program) (policy : Core.RunPolicy) (denials : Denials := []) := p.grant = denials.allow policy

abbrev Behavior := String → Actuals → Memory → Option Packet → Memory → Prop
def includes (a b : Behavior) := ∀ {n args m r s}, a n args m r s → b n args m r s

namespace Program

def reply (p : Program) (calls : Behavior) (fn : Definition) (env : Roots) : Region.Meaning Event Memory :=
  fun e m s =>
    match e.request with
    | .launch g n => e.answer = Task.answer (p.grant g n) ∧ s = m
    | .access name k => fn.decl.params.access name k ∧ ∃ d, env name = some d ∧ k.apply d m e.args = (e.answer,s)
    | .procedure name loans => ∃ key defn args, fn.resolve name = some key ∧ p key = some defn ∧
        fn.decl.params.lends defn.decl.params loans ∧ defn.decl.params.supply env loans e.args = some args ∧ calls key args m e.answer s

def activation (p : Program) (calls : Behavior) : Behavior := fun name args mem out final =>
  ∃ fn words roots log, p name = some fn ∧ fn.decl.params.read args = some (words,roots) ∧
    fn.decl.body.yields words log out ∧ Region.Trace (p.reply calls fn roots) mem log final

def tree (p : Program) : Nat → Behavior
  | 0 => fun _ _ _ _ _ => False
  | n+1 => p.activation (p.tree n)

def produces (p : Program) : Behavior := fun name args mem out final => ∃ n, p.tree n name args mem out final

theorem forward {p : Program} (h : includes c d) : Region.Refines (p.reply c f env) (p.reply d f env) := by
  intro e m s r
  cases e with
  | mk key ws out =>
    cases key with
    | launch | access => exact r
    | procedure =>
      obtain ⟨_,_,_,n,v,allowed,w,run⟩ := r
      exact ⟨_,_,_,n,v,allowed,w,h run⟩

theorem lift {p : Program} (h : includes c d) : includes (p.activation c) (p.activation d) := by
  rintro _ _ _ _ _ ⟨_,_,_,_,f,args,body,replies⟩
  exact ⟨_,_,_,_,f,args,body,replies.refine (forward h)⟩

theorem deeper {p : Program} (size : n ≤ k) : includes (p.tree n) (p.tree k) := by
  induction n generalizing k with
  | zero => intro _ _ _ _ _ h; cases h
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k => exact lift (ih (Nat.le_of_succ_le_succ size))

private theorem one {p : Program} (a : p.reply p.produces f env e m s) : ∃ n, p.reply (p.tree n) f env e m s := by
  cases e with
  | mk req ws out =>
    cases req with
    | launch | access => exact ⟨0,a⟩
    | procedure =>
      obtain ⟨_,_,_,x,y,allowed,w,n,ran⟩ := a
      exact ⟨n,_,_,_,x,y,allowed,w,ran⟩

private theorem every {p : Program} (a : Region.Trace (p.reply p.produces f env) m log s) :
    ∃ n, Region.Trace (p.reply (p.tree n) f env) m log s := by
  induction a with
  | nil => exact ⟨0,.nil⟩
  | cons x _ ih =>
    obtain ⟨n,h⟩ := one x
    obtain ⟨k,h'⟩ := ih
    exact ⟨max n k,.cons (forward (deeper (Nat.le_max_left n k)) h)
      (h'.refine (forward (deeper (Nat.le_max_right n k))))⟩

/-- A result exists exactly when one activation with its recursively
    answered requests produces that value and final byte memory. -/
theorem produces_iff {p : Program} : p.produces name xs m out s ↔ p.activation p.produces name xs m out s := by
  constructor
  · rintro ⟨_|n,r⟩
    · cases r
    · exact lift (p := p) (c := p.tree n) (d := p.produces) (fun a => ⟨n,a⟩) r
  · rintro ⟨_,_,_,_,fn,args,body,replies⟩
    obtain ⟨n,seen⟩ := every replies
    exact ⟨n+1,_,_,_,_,fn,args,body,seen⟩

end Program
end Borrowed

end Vive.Compiler.Correspondence.Lexical
