-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Exact.Paths.Walk
import Vive.Core.Reference.Provider.Interruption.Reply

/-!
# Origins of a fault or a blocked lexical invocation

An interruption has a finite prefix of replies and pending calls.
Its origin records the active invocation, prior replies, request
and operands. An opaque procedure supplies its own fault or
blocked state. A primitive comparison or exchange needs valid
operands to take another step. The memory at a supplied fault
includes the supplier's own cleanup.
-/
namespace Vive.Compiler.Correspondence.Lexical.Owned.Exact.Interruption

open Core Reference Marked
open Paths (Location Focus Event Walk Active Move)
open Provider (Incident Blocked Interrupted Interrupts)

variable {g : Checked} {ctx : Session g σ} {p : Program} {policy : RunPolicy} {oracle : Provider.Oracle σ}

abbrev Failures (σ : Type) := String → Slots → Memory → σ → Incident → Memory → σ → Prop

structure Origin (σ : Type) where
  focus : Focus σ
  target : Target
  actual : Slots
  cause : Incident
  mem : Memory
  host : σ

inductive Reason (p : Program) (issues : Failures σ) (a : Focus σ) : Origin σ → Prop where
  | call (query : a.next p (.request (.procedure name) xs)) (outside : p.definition name = none)
      (issue : issues name xs a.mem a.host cause n k) : Reason p issues a ⟨a,.procedure name,xs,cause,n,k⟩
  | item (query : a.next p (.request (.item i) #[x,y])) (bad : Exchange.replace i x y = none) :
      Reason p issues a ⟨a,.item i,#[x,y],.blocked,a.mem,a.host⟩
  | text (query : a.next p (.request .textEq #[x,y])) (bad : equalText a.mem x y = none) :
      Reason p issues a ⟨a,.textEq,#[x,y],.blocked,a.mem,a.host⟩

def Reaches (p : Program) (supply : Supply σ) (issues : Failures σ) (a : Focus σ) (events : List (Event σ)) (b : Origin σ) :=
  Walk (Move p supply) a events b.focus ∧ Reason p issues b.focus b

@[simp] theorem Reason.focus (issue : Reason p issues a b) : b.focus = a := by
  cases issue <;> rfl

theorem Reason.here (issue : Reason p issues a b) : Reaches p supply issues a [] b := by
  rw [Reaches,issue.focus]
  exact ⟨.here,issue⟩

theorem Reaches.cons (step : Move p supply a label b) (tail : Reaches p supply issues b events c) :
    Reaches p supply issues a (label :: events) c :=
  ⟨.cons step tail.1,tail.2⟩

inductive SupplyFailure (g : Checked) (policy : RunPolicy) (oracle : Provider.Oracle σ)
    (name : String) (xs : Slots) (m : Memory) (h : σ) : Incident → Memory → σ → Prop where
  | worker (found : Machine.findProc g name = .ok q) (local_ : q.decl.nativeLeaf.isSome = false)
      (run : Interrupted g policy oracle (Machine.frame q xs) [] m h cause n k) :
      SupplyFailure g policy oracle name xs m h cause n k
  | native (found : Machine.findProc g name = .ok q) (leaf : q.decl.nativeLeaf = some fn)
      (absent : ∀ out k, ¬ oracle fn xs m h out k) : SupplyFailure g policy oracle name xs m h .blocked m h

def Observed (p : Program) (ctx : Session g σ) :=
  Reaches p (p.environment ctx) (SupplyFailure g ctx.policy ctx.oracle)

end Vive.Compiler.Correspondence.Lexical.Owned.Exact.Interruption
