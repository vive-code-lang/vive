-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.Banks.Frames

/-! A pair of active frames, or a parked caller and its two running
workers. The bank marks at each pending return follow its formals. -/
namespace Vive.Compiler.Optimization.Banks
open Core Reference Scheduler

/-- Each joined worker returns the bank marks and a status admitted by its method. -/
def due (worker : Bool) (b : CheckedProc) : Option String :=
  if worker then some b.decl.name else none

inductive Chain (env : Methods) (policy : RunPolicy) : Option String → Bool → Context → Context → Prop where
  | root {a b : CheckedProc} (body : Body a b ⟨env,worker⟩) :
      Chain env policy (due worker b) worker a b
  | push {a b : Context} {c d : CheckedProc} (prev : Chain env policy base inner a b)
      (prior : Match env policy a.proc b.proc pc mask s ls rs)
      (site : b.proc.code[pc]? = some (.step (.call name types args []) y n))
      (body : Body c d ⟨env,true⟩) (ret : Allowed env d name) (back : Outward args (env.bound d) (env.bound b.proc)) :
      Chain env policy base true (a.call c pc s args y n cut kept ls tail) (b.call d pc s args y n cut kept rs tail)

theorem Chain.code (path : Chain env policy base inner a b) : Body a.proc b.proc ⟨env,inner⟩ := by
  cases path <;> assumption

def Fulfilled (env : Methods) (quota : Option String) (ok : Bool) (rows : Rows) :=
  ∀ name, quota = some name → Empty (keys rows) (env.mark name) ∧ env.mayReturn name ok

def parked (a : Context) (pc : Nat) (s : Slots) (h : Standard.Local) (ls : Rows) (fork : Parallel.Site) :=
  atFrame a pc (moveArgs s (fork.left.slots ++ fork.right.slots)) h ls

inductive Tree (env : Methods) (policy : RunPolicy) : Option String → Task → Task → Prop where
  | done (banks : keys l = keys r) (paid : Fulfilled env quota ok l) :
      Tree env policy quota (.returned (.returned ok s) h l) (.returned (.returned ok s) h r)
  | next (path : Chain env policy quota inner a b) (live : Match env policy a.proc b.proc pc full s l r) :
      Tree env policy quota (.active (atFrame a pc s h l)) (.active (atFrame b pc s h r))
  | fork (fixed : env.fixed = true) (path : Chain env policy quota inner a b)
      (prior : Match env policy a.proc b.proc pc full s ls rs)
      (site : Parallel.site b.proc pc = .ok arms) (binds : Arms env b.proc pc full arms) (same : Siblings env original arms)
      (left : Tree env policy (some arms.left.name) l l')
      (right : Tree env policy (some arms.right.name) r r') :
      Tree env policy quota (.joining (parked a pc s h ls arms) original cut l r) (.joining (parked b pc s h rs arms) arms cut l' r')

inductive Couple (env : Methods) (policy : RunPolicy) (quota : Option String) : Process → Process → Prop where
  | error : Couple env policy quota none none
  | tree (pair : Tree env policy quota a b) : Couple env policy quota (some (a,w)) (some (b,w))

def Whole (env : Methods) (policy : RunPolicy) : Rel :=
  fun i j x y => (env.fixed = true → i = j) ∧ Couple env policy none x y

theorem Chain.matching (path : Chain env policy base inner a b) (work : Related env policy a b left right) :
    Couple env policy base left right := by
  cases work
  · exact .error
  · exact .tree (.next path (by assumption))

theorem Whole.result (paired : Whole env policy i j before after) : observe Banks.result before = observe Banks.result after := by
  cases paired.2 with
  | error => rfl
  | tree pair =>
    cases pair with
    | next | fork => rfl
    | done eq _ => exact congrArg some (receipts eq)

theorem Certificate.initial (ok_ : Certificate p q root) (arity : input.size = ok_.before.decl.args.length) :
    Whole ok_.methods policy 0 0 (some (boot ok_.before input prior mem 17)) (some (boot ok_.after input prior mem 17)) :=
  ⟨fun _ => rfl,(Chain.root ok_.accepted).matching (start ok_.accepted ok_.vacant arity)⟩

end Vive.Compiler.Optimization.Banks
