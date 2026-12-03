-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Locking.Check
import Vive.Core.Reference.ParallelReturn

/-! # Closure facts for recursive workers and their instructions

    The lock table is checked independently of how it was
    obtained. Every recorded point justifies the required call,
    refusal, return and join continuations. -/
namespace ViveProofs.Concurrency.Locking
open Vive.Core Reference Interleaving
open Scheduler (Activation Task World)
open Vive.Runtime.Service (RunOptions)
open Hosted (Driver)

def Has (tab : Table) (result : Result (List Fact)) :=
  ∃ edges, result = .ok edges ∧ ∀ f ∈ edges, tab.contains f = true

@[simp] theorem Has.ok {tab} {edges : List Fact} : Has tab (.ok edges) ↔ ∀ f ∈ edges, tab.contains f = true := by
  simp [Has]

@[simp] theorem Has.error {tab} : ¬Has tab (.error why) := by simp [Has]

theorem closed.has (valid : closed p tab) (hit : tab.contains f) : Has tab (infer p tab f) := by
  have seen := List.all_eq_true.mp valid f (_root_.Std.HashSet.mem_toList.mpr hit)
  cases res : infer p tab f <;> simp only [res,Except.toOption,Option.any] at seen
  · contradiction
  · exact ⟨_,rfl,List.all_eq_true.mp seen⟩

abbrev Worker (tab : Table) (name : String) := tab.contains (.worker name) = true
abbrev Site (tab : Table) (name : String) (entry : Bool) (pc : Nat) (held : Bool) := tab.contains (.site name entry pc held) = true
abbrev Exit (tab : Table) (name : String) (entry ok held : Bool) := tab.contains (.returns name entry ok held) = true

theorem Worker.begin (worker : Worker tab name) (valid : closed p tab) :
    Site tab name false 0 false ∧ ∀ tag held, Exit tab name false tag held → held = false := by
  have h := closed.has valid worker
  simp only [infer] at h
  split at h
  · exact (Has.error h).elim
  rename_i possible
  refine ⟨Has.ok.mp h _ (by simp),?_⟩
  intro tag held ret
  cases held
  · rfl
  · cases tag <;> simp_all [Exit]

abbrev Rule p tab q start pc held ins := Has tab (instruction p tab q start pc held ins)

variable {q : CheckedProc} {tab : Table} {p : Checked}

theorem Site.at (h : Site tab q.decl.name start pc held) (valid : closed p tab)
    (found : p.procedure q.decl.name = .ok q) (seen : q.code[pc]? = some ins) : Rule p tab q start pc held ins := by
  have ok := closed.has valid h
  simpa only [infer,found,seen,bind,Except.bind] using ok

theorem Rule.jump (ok : Rule p tab q start pc held (.jump next)) : Site tab q.decl.name start next held :=
  Has.ok.mp ok _ (by simp)

theorem Rule.ret (ok : Rule p tab q start pc held (.ret tag)) : Exit tab q.decl.name start tag held :=
  Has.ok.mp ok _ (by simp)

theorem Rule.fault (ok : Rule p tab q start pc held .fault) : held = false := by
  cases held
  · rfl
  · exact (Has.error ok).elim

def simple (op : Op) := !(op matches .joinStart | .call ..)

theorem Rule.next (ok : Rule p tab q start pc held (.step op y n)) (plain : simple op) (status : Bool) :
    Site tab q.decl.name start (if status then y else n) held := by
  have h : Has tab (.ok [Fact.site q.decl.name start y held,Fact.site q.decl.name start n held]) := by
    unfold Rule instruction at ok
    dsimp only at ok
    split at ok <;> simp_all [simple,pure,Except.pure]
  cases status <;> apply Has.ok.mp h <;> simp

structure Forked (tab : Table) (q : CheckedProc) (start : Bool) (f : Parallel.Site) : Prop where
  left : Worker tab f.left.name
  right : Worker tab f.right.name
  serial : Site tab q.decl.name start f.leftPC false
  declined : Site tab q.decl.name start f.unstarted false
  resume : ∀ l r, Site tab q.decl.name start (f.continuation l r) false

theorem Rule.gate (h : Rule p tab q start pc held (.step .joinStart y n)) :
    held = false ∧ ∃ f, Parallel.site q pc = .ok f ∧ Forked tab q start f := by
  cases held
  · unfold Rule instruction at h
    cases gate : Parallel.site q pc <;>
      simp only [gate,Bool.false_eq_true,↓reduceIte,bind,Except.bind,pure,Except.pure] at h
    · exact (Has.error h).elim
    rename_i f
    have mem := Has.ok.mp h
    refine ⟨rfl,f,rfl,⟨mem _ (by simp [fork]),mem _ (by simp [fork]),mem _ (by simp [fork]),mem _ (by simp [fork]),?_⟩⟩
    intro l r
    cases l <;> cases r <;> apply mem <;> simp [fork,Parallel.Site.continuation]
  · exact (Has.error h).elim

def primitive (op : Op) := !(op matches .call ..)

theorem Rule.advance (rule : Rule p tab q start pc held (.step op y n)) (at_ : q.code[pc]? = some (.step op y n))
    (local_ : primitive op) (tag : Bool) : Site tab q.decl.name start (if tag then y else n) held := by
  by_cases gate : op = Op.joinStart
  · subst op
    obtain ⟨rfl,f,site,links⟩ := rule.gate
    cases at_.symm.trans (ParallelReturn.site_calls _ _ _ site).2.1
    cases tag <;> first | exact links.declined | exact links.serial
  apply rule.next _ tag
  unfold simple
  split <;> first | contradiction | rfl

end ViveProofs.Concurrency.Locking
