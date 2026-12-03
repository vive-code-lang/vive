-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Exact.Interruption.Realization

/-!
# The next action of a finite interrupted invocation

At a prepared call, the actual response resumes the caller or
the execution remains in the callee. In either case the pending
continuation is shorter. A blocked native request occurs at its
original operands, memory and host state.
-/
namespace Vive.Compiler.Correspondence.Lexical.Owned.Exact.Interruption

open Core Reference Marked
open Paths (Location Focus Event Walk Active Move)
open Provider (Incident Blocked Interrupted Interrupts)

variable {g : Checked} {ctx : Session g σ} {p : Program} {policy : RunPolicy} {oracle : Provider.Oracle σ}

def Found (p : Program) (ctx : Session g σ) (a : Location σ) (cause : Incident) (n : Memory) (k : σ) :=
  ∃ origin ks, At p ctx a origin ks ∧ origin.cause = cause ∧ origin.final ks = n ∧ origin.host = k

def Later (p : Program) (ctx : Session g σ) (a : Location σ) (fuel : Nat) (cause : Incident) (n : Memory) (k : σ) :=
  ∃ event b j mem, Paths.Action ctx a event b ∧ event.visible p ∧ j < fuel ∧ Remaining ctx j b cause mem k ∧
    cause.settle (suspended a event) mem = n

def Choice (p : Program) (ctx : Session g σ) (a : Location σ) (fuel : Nat) (cause : Incident) (n : Memory) (k : σ) :=
  Found p ctx a cause n k ∨ Later p ctx a fuel cause n k

theorem call {a : Location σ} (site : a.proc.code[a.pc]? = some (.step (.call name ts args ws) y z))
    (prep : prepareCall a.slots args ws = .ok (some (xs,parents)))
    (found : Machine.findProc g name = .ok q) (family : Family p g)
    (run : Remaining ctx fuel a cause n k) : Choice p ctx a fuel cause n k := by
  let saved := Provider.save a.frame args parents y z
  cases leaf : q.decl.nativeLeaf with
  | some fn =>
    rcases Interrupts.native run site prep found leaf with ⟨none_,rfl,rfl,rfl⟩ | ⟨out,next,j,reply,lt,rest⟩
    · exact .inl ⟨_,_,.native site prep found leaf (family.outside found leaf) none_,rfl,rfl,rfl⟩
    · exact .inr ⟨_,_,j,n,.reply site prep (.native found leaf reply),rfl,lt,rest,cause.settle_nil _⟩
  | none =>
    have local_ : q.decl.nativeLeaf.isSome = false := by simp [leaf]
    obtain ⟨j,lower,inner⟩ := Interrupts.ordinary run (Marked.stepCall site prep found local_)
    rcases Interrupts.split (ks := []) (saved := saved) inner with ⟨mem,issue,done⟩ | ⟨bit,out,mem,next,short,ret,lt,suffix⟩
    · cases has : p.definition name with
      | none => exact .inl ⟨_,_,.worker site prep found local_ has ⟨j,issue⟩,rfl,done.symm,rfl⟩
      | some d =>
        refine .inr ⟨_,_,j,mem,.enter site prep found local_,by simp [Paths.Event.visible,has],lower,issue,?_⟩
        rw [suspended_enter site prep]
        exact done.symm
    · obtain ⟨_,seen⟩ := Marked.History.ofExecution ret
      obtain ⟨_,details⟩ := recorded seen
      exact .inr ⟨_,_,short,n,.reply site prep (.worker found local_ ⟨_,_,details⟩),rfl,by omega,suffix,cause.settle_nil _⟩

theorem operated {a : Location σ} (site : a.proc.code[a.pc]? = some (.step op y z))
    (ran : runOp ctx.policy a.slots a.mem op = .ok e) (event : Marked.effects a.proc op a.slots e = [r])
    (run : Remaining ctx fuel a cause n k) : Choice p ctx a fuel cause n k := by
  obtain ⟨j,lower,rest⟩ := Interrupts.ordinary run (Marked.stepOp site ran)
  exact .inr ⟨_,_,j,n,.op site ran event,rfl,lower,rest,cause.settle_nil _⟩

theorem choose {a : Location σ} (site : Boundary p a.name ctx a.proc a.pc a.slots a.mem point) (family : Family p g)
    (run : Remaining ctx fuel a cause n k) : Choice p ctx a fuel cause n k := by
  cases site with
  | ret fetch =>
    rename_i bit
    have done : Machine.advance g ctx.policy a.frame [] a.mem = .ok (.stop (.returned bit a.slots) a.mem) := by
      simp [Machine.advance,Location.frame,fetch,pure,Except.pure]
    exact (Interrupts.noReturn run done).elim
  | call site prep found => exact call site prep found family run
  | release site ran _ _ event _ => exact operated site ran event run
  | @item x i y _ _ site diff =>
    cases eq : Exchange.replace i a.slots[x]! a.slots[y]! with
    | some _ =>
      obtain ⟨e,ok,_⟩ := Exchange.run_of_replace (m := a.mem) (policy := ctx.policy) diff eq
      exact operated site ok rfl run
    | none =>
      obtain ⟨rfl,rfl,rfl⟩ := Interrupts.wait run (badItem site diff eq)
      exact .inl ⟨_,_,.item site diff eq,rfl,rfl,rfl⟩
  | @text x y _ _ site =>
    cases eq : equalText a.mem a.slots[x]! a.slots[y]! with
    | some _ => exact operated site (compareTextRun eq) rfl run
    | none =>
      obtain ⟨rfl,rfl,rfl⟩ := Interrupts.wait run (badText site eq)
      exact .inl ⟨_,_,.text site eq,rfl,rfl,rfl⟩

end Vive.Compiler.Correspondence.Lexical.Owned.Exact.Interruption
