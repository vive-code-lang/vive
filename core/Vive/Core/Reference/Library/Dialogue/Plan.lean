-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Dialogue.Ending
import Vive.Core.Reference.Library.Adapter.Reader

/-! A symbolic dialogue is an exact description of executions under
    supplied replies. Transparent local calls push a saved frame. An
    observed callback binds its reply in every older frame. -/
namespace Vive.Core.Reference.Library.Dialogue

open Machine (Stop advance)
open Adapter (Template)
open Provider (Execution)

structure Saved where
  proc : CheckedProc
  pc : Nat
  cells : Cells
  args : List Nat
  yes : Nat
  no : Nat

def Saved.prior (k : Saved) := {k with cells := shifted k.cells}
def Saved.next (k : Saved) (ok : Bool) := if ok then k.yes else k.no
def Saved.receive (k : Saved) (out : Cells) := k.cells.restore k.args out

abbrev site (q : CheckedProc) (pc : Nat) (s : Cells) := Adapter.site world q pc s

def Saved.actual (e : Env) (k : Saved) : Machine.Continuation :=
  (site k.proc k.pc k.cells e).save k.args [] k.yes k.no

abbrev Env.stack (e : Env) (ks : List Saved) := ks.map (Saved.actual e)

theorem Env.older (e : Env) : (e.bind out m).stack (ks.map Saved.prior) = e.stack ks := by
  have kept (k : Saved) : k.prior.actual (e.bind out m) = k.actual e := by
    unfold Saved.actual Saved.prior site Adapter.site
    change Machine.Frame.save ⟨_,_,(e.bind out m).slots (Dialogue.shifted k.cells)⟩ _ _ _ _ = _
    rw [Env.shifted]
  simp only [stack,List.map_map,Function.comp_def,kept]

/-- The interpreter and the script admit exactly the same complete
    outcomes from this concrete frame and its saved continuations. -/
structure Plan (p : Checked) (q : CheckedProc) (pc : Nat) (s : Cells) (ks : List Saved)
    (ending : Ending := returned) where
  script : Script
  follows : ∀ {σ : Type} {oracle : Provider.Oracle σ} {e : Env} {host stop mem final},
    Supplied p oracle script e host →
    (Execution p e.policy oracle (site q pc s e) (e.stack ks) e.mem host stop mem final ↔
      Then ending p oracle script e host stop mem final)

variable {q : CheckedProc} {s : Cells} {ending : Ending}

/-- Both dialogue readers follow the same condition and its selected edge. -/
structure Decision (op : Op) (s : Cells) where
  condition : Condition
  taken : Bool
  run : ∀ e, runOp e.policy ((world e).slots s) e.mem op =
    .ok ⟨if condition.holds e then taken else !taken,(world e).slots s,e.mem⟩

def Decision.order (d : Decision op s) (branch : Condition → α → α → α) (yes no : α) :=
  branch d.condition (if d.taken then yes else no) (if d.taken then no else yes)

def Decision.compare (f : IR.Cmp) (left : s.number? a = some lhs) (right : s.number? b = some rhs) :
    Decision (.cmp f a b) s :=
  let emit (c : Condition) (z : Bool) (test : ∀ e, f.eval ((world e).number lhs) ((world e).number rhs) =
      if c.holds e then z else !z) : Decision (.cmp f a b) s :=
    ⟨c,z,fun e => by
      simp only [runOp,Adapter.Env.arg _ left,Adapter.Env.arg _ right,test,bind,Except.bind,pure,Except.pure]⟩
  match Adapter.wordTest? f lhs rhs with
  | none => emit ⟨f,lhs,rhs⟩ true (fun e => by simp [Condition.holds])
  | some z =>
    if h : z.limit = 0 then
      emit ⟨.eq,z.operand,.lit 0⟩ z.edge (fun e => by
        rw [z.sound,h]
        simp [Condition.holds,IR.Cmp.eval,Adapter.Env.number,UInt64.le_iff_toNat_le,←UInt64.toNat_inj])
    else emit ⟨.lt,.lit z.limit,z.operand⟩ (!z.edge) (fun e => by
      rw [z.sound]
      change _ = if decide (z.limit < (world e).number z.operand) then !z.edge else !!z.edge
      simp only [decide_eq_true_eq,Bool.not_not]
      simp only [UInt64.lt_iff_toNat_lt,UInt64.le_iff_toNat_le,←Nat.not_lt];split <;> simp_all)

namespace Plan

theorem sound (plan : Plan p q pc s ks) (supplied : Supplied p oracle plan.script e host) :
    Execution p e.policy oracle (site q pc s e) (e.stack ks) e.mem host stop mem final ↔
      Runs p oracle plan.script e host stop mem final :=
  (plan.follows supplied).trans Then.direct

def done (loc : q.code[pc]? = some (.ret ok)) : Plan p q pc s [] where
  script := .done ok s
  follows := by
    intro _ _ e _ _ _ _ _
    have run : advance p e.policy (site q pc s e) (e.stack []) e.mem = .ok (.stop (.returned ok (e.slots s)) e.mem) := by
      simp [advance,site,Adapter.site,loc,Env.stack,pure,Except.pure]
    rw [Execution.after run,Then.done]; rfl

def before {target : CheckedProc} (rest : Plan p target j t tail ending)
    (run : ∀ (e : Env), advance p e.policy (site q pc s e) (e.stack stack) e.mem =
      .ok (.next (site target j t e) (e.stack tail) e.mem)) : Plan p q pc s stack ending where
  script := rest.script
  follows := fun h => (Execution.after (run _)).trans (rest.follows h)

def jump (loc : q.code[pc]? = some (.jump j)) (rest : Plan p q j s stack ending) : Plan p q pc s stack ending :=
  rest.before fun e => by simp [advance,site,Adapter.site,loc,pure,Except.pure]

def step (loc : q.code[pc]? = some (.step op y n)) (effect : Adapter.Effect world op s 0)
    (rest : Plan p q (if effect.ok then y else n) effect.out stack ending) : Plan p q pc s stack ending :=
  rest.before fun e => Library.advance_step loc (effect.sound e)

def choose (loc : q.code[pc]? = some (.step op y n)) (d : Decision op s)
    (yes : Plan p q y s stack ending) (no : Plan p q n s stack ending) : Plan p q pc s stack ending where
  script := d.order Script.branch yes.script no.script
  follows := by
    intro σ oracle e host out mem last supplied
    obtain ⟨c,z,run⟩ := d
    have one : advance p e.policy (site q pc s e) (e.stack stack) e.mem =
        .ok (.next (site q (if (if c.holds e then z else !z) then y else n) s e) (e.stack stack) e.mem) :=
      Library.advance_step loc (run e)
    rw [Execution.after one,Decision.order,Then.branch]
    cases z <;> cases choice : c.holds e <;>
      simp only [Decision.order,Supplied,choice,Bool.false_eq_true,↓reduceIte,Bool.not_true,Bool.not_false] at supplied ⊢
    all_goals first | exact no.follows supplied | exact yes.follows supplied

def branch (loc : q.code[pc]? = some (.step (.cmp f a b) y n))
    (left : s.number? a = some lhs) (right : s.number? b = some rhs)
    (yes : Plan p q y s stack ending) (no : Plan p q n s stack ending) : Plan p q pc s stack ending :=
  choose loc (.compare f left right) yes no

def launch : Condition := ⟨.eq,.ref .admitted,.lit 1⟩

theorem launched : launch.holds e = e.policy.admitParallel := by
  change ((if e.policy.admitParallel then 1 else 0 : UInt64) == 1) = _
  cases e.policy.admitParallel <;> rfl

def workers (loc : q.code[pc]? = some (.step .joinStart y n))
    (yes : Plan p q y s stack ending) (no : Plan p q n s stack ending) : Plan p q pc s stack ending :=
  choose loc ⟨launch,true,fun e => by rw [launched]; simp; rfl⟩ yes no

def resume (loc : q.code[pc]? = some (.ret ok))
    (rest : Plan p k.proc (k.next ok) (k.receive s) stack ending) : Plan p q pc s (k::stack) ending :=
  rest.before fun e => by
    have rep : e.slots (k.receive s) = restoreArgs (moveArgs (e.slots k.cells) k.args) k.args (e.slots s) :=
      (world e).restore_slots k.cells s k.args (fun _ _ => rfl)
    simp [advance,site,Adapter.site,loc,Env.stack,Saved.actual,Saved.next,Machine.Frame.save,restoreParents,pure,Except.pure]
    exact rep.symm

end Plan

theorem prepared (e : Env) (s : Cells) (args : List Nat) :
    prepareCall (e.slots s) args [] = .ok (some (e.slots (s.gather args),[])) := by
  rw [prepare_empty]
  exact congrArg (fun slots => Except.ok (some (slots,[]))) ((world e).args s args).symm

def Plan.enter (loc : q.code[pc]? = some (.step (.call name types args []) y n))
    (found : Machine.findProc p name = .ok callee) (ordinary : callee.decl.nativeLeaf.isSome = false)
    (vacant : VacantLocals callee count)
    (rest : Plan p callee 0 ((s.gather args).enter count) (⟨q,pc,s,args,y,n⟩::stack) ending) :
    Plan p q pc s stack ending :=
  rest.before fun e => by
    have pre := prepared e s args
    have slots := (world e).enter (s.gather args) vacant
    simp [advance,site,Adapter.site,loc,Env.stack,Saved.actual,Machine.Frame.save,pre,found,ordinary,
      Machine.frame,slots,bind,Except.bind,pure,Except.pure]

end Vive.Core.Reference.Library.Dialogue
