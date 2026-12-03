-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.BankLifetime.Tree
import Vive.Core.Reference.Interleaving.History
import Vive.Core.Reference.Interleaving.HostControl

namespace Vive.Core.Reference.BankLifetime
namespace Linked

open Scheduler (Task Activation Saved World)
open Machine (Continuation)
open Interleaving.Schedule (bounds)

def Invocation (p : Checked) (caller : CheckedProc) (name : String) (ids : List Nat) :=
  Passable caller.decl.slots.length ids ∧
    (p.findProc? name).map (fun q => q.decl.args.length) = some ids.length

instance (p caller name ids) : Decidable (Invocation p caller name ids) := by unfold Invocation; infer_instance

abbrev Classifier := CheckedProc → Op → Bool
def defaultRule : Classifier := fun q => direct q.decl q.decl.slots.length

def accepts (p : Checked) (q : CheckedProc) (op : Op) (rule : Classifier := defaultRule) : Bool :=
  match op with
  | .joinStart => true
  | .call name _ ids _ => decide (Invocation p q name ids)
  | op => rule q op

def allows (p : Checked) (q : CheckedProc) (ins : Instr) (rule : Classifier := defaultRule) :=
  bounds q.code.size ins && match ins with
    | .step op .. => accepts p q op rule
    | _ => true

def Body (p : Checked) (q : CheckedProc) (rule : Classifier := defaultRule) : Prop :=
  (q.code.size > 0 ∨ q.decl.nativeLeaf.isSome) ∧ ∀ pc : Fin q.code.size, allows p q q.code[pc.val] rule = true

instance (p q rule) : Decidable (Body p q rule) := by unfold Body; infer_instance

/-- The finite program only transfers direct word-array owners through
    calls, joins, moves and the accepted bank operations. -/
def Covered (p : Checked) (rule : Classifier := defaultRule) := ∀ q ∈ p.procs, Body p q rule
instance (p rule) : Decidable (Covered p rule) := by unfold Covered; infer_instance

variable {rule : Classifier} {i : Nat} {args : Slots} {p : Checked} {q : CheckedProc} {a b : Activation}

theorem Covered.found (h : Covered p rule) (selected : p.findProc? name = some q) : Body p q rule :=
  h q (List.mem_of_find?_eq_some (Checked.findProc?_eq p name ▸ selected))

theorem Body.at (h : Body p q rule) (site : q.code[i]? = some ins) : allows p q ins rule := by
  obtain ⟨inside,rfl⟩ := Array.getElem?_eq_some_iff.mp site
  exact h.2 ⟨i,inside⟩

theorem Invocation.arity (h : Invocation p q name ids) (selected : Machine.findProc p name = .ok callee) :
    ids.length = callee.decl.args.length := by
  have width := h.2
  rw [Interleaving.Hosted.found selected] at width
  exact Option.some.inj width.symm

def Edges (q : CheckedProc) (y n : Nat) := y < q.code.size ∧ n < q.code.size

theorem Edges.within (h : Edges q y n) (tag : Bool) : (if tag then y else n) < q.code.size := by
  cases tag <;> first | exact h.2 | exact h.1

theorem Body.edges (h : Body p q rule) (site : q.code[i]? = some (.step op y n)) :
    Edges q y n ∧ accepts p q op rule := by
  simpa only [allows,bounds,Edges,Bool.and_eq_true,decide_eq_true_eq] using h.at site

theorem Body.calls (h : Body p q rule) (site : q.code[i]? = some (.step (.call name ts ids ws) y n)) :
    Invocation p q name ids := of_decide_eq_true (h.edges site).2

structure Workers (p : Checked) (q : CheckedProc) (site : Parallel.Site) : Prop where
  left : Invocation p q site.left.name site.left.slots
  right : Invocation p q site.right.name site.right.slots
  exit : ∀ l r, site.continuation l r < q.code.size

theorem Body.workers (h : Body p q rule) (taken : Parallel.site q pc = .ok site) : Workers p q site := by
  obtain ⟨_,_,⟨_,l⟩,⟨_,y,n⟩⟩ := ParallelReturn.site_calls _ _ _ taken
  refine ⟨h.calls l,h.calls y,?_⟩
  intro lt rt
  cases lt
  · exact (h.edges n).1.within rt
  · exact (h.edges y).1.within rt

inductive Callers (p : Checked) (rule : Classifier) (prefixSize : Nat) : Nat → List Continuation → List Saved → Prop
  | root (room : prefixSize ≤ need) : Callers p rule prefixSize need [] []
  | saved {k : Continuation} {s : Saved} (proc : Body p k.caller.proc rule)
      (size : s.banks.size = k.caller.proc.decl.slots.length)
      (edge : Edges k.caller.proc k.yes k.no) (unique : k.args.Nodup) (match_ : s.actuals = k.args)
      (enough : k.args.length ≤ need) (rest : Callers p rule prefixSize s.banks.size ks ss) :
      Callers p rule prefixSize need (k::ks) (s::ss)

structure Active (p : Checked) (prefixSize : Nat) (a : Activation) (rule : Classifier := defaultRule) : Prop where
  code : Body p a.frame.proc rule
  size : a.banks.size = a.frame.proc.decl.slots.length
  pc : a.frame.proc.code.size > 0 → a.frame.pc < a.frame.proc.code.size
  stack : Callers p rule prefixSize a.banks.size a.stack a.saved

inductive Tree (p : Checked) (rule : Classifier) : Nat → Task → Prop
  | live (body : Active p need v rule) : Tree p rule need (.active v)
  | returned {banks : Array System.Row} (room : need ≤ banks.size) : Tree p rule need (.returned (.returned ok slots) held banks)
  | fault : Tree p rule need (.returned (.fault msg) held banks)
  | fork {site : Parallel.Site} (body : Active p need v rule) (resume : ∀ l r, site.continuation l r < v.frame.proc.code.size)
      (left : Tree p rule site.left.slots.length l) (right : Tree p rule site.right.slots.length r) :
      Tree p rule need (.joining v site cut l r)

abbrev Admitted (p : Checked) (need : Nat) (t : Task) (rule : Classifier := defaultRule) := Tree p rule need t

theorem Active.here (h : Active p need a rule) (proc : b.frame.proc = a.frame.proc) (pc : b.frame.pc < a.frame.proc.code.size)
    (size : b.banks.size = a.banks.size) (stack : b.stack = a.stack) (saved : b.saved = a.saved) :
    Active p need b rule :=
  ⟨by rw [proc]; exact h.code,by rw [proc,size]; exact h.size,fun _ => by rwa [proc],by rw [size,stack,saved]; exact h.stack⟩

theorem Active.raw (h : Active p need a rule) (edge : Edges a.frame.proc y n) (ran : Advances a w y n t z) :
    Admitted p need t rule ∧ Transition (.active a) w t z := by
  refine ⟨?_,ran.transition⟩
  cases ran with
  | wait => exact .live h
  | next next proc stack saved size _ _ =>
    exact .live (h.here proc (next.elim (fun eq => eq.symm ▸ edge.1) (fun eq => eq.symm ▸ edge.2)) size stack saved)

theorem Covered.start (h : Covered p rule) (selected : p.findProc? name = some q) (arity : args.size = q.decl.args.length) :
    Admitted p args.size (.active (BankLifetime.start base q args grants)) rule := by
  have proc := h.found selected
  refine .live ⟨proc,?_,fun h => h,.root ?_⟩
  · simp [width,arity,Proc.slots,start,Machine.frame,Scheduler.privateBanks,System.initial]
  · simp [Scheduler.privateBanks,System.initial]

end Linked

end Vive.Core.Reference.BankLifetime
