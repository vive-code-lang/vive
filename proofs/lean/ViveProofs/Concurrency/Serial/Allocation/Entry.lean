-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Interference.Action
import Vive.Core.Reference.BankLifetime.Private

/-! The stock scheduler can decline an owner allocation at the last
    epoch of a bank. A private bank introduced upon entering the
    frame has epoch zero. Non-introducing reserve operations share
    the serial allocator decision at every epoch. -/
namespace ViveProofs.Concurrency.Serial.Allocation
open Vive.Core Reference
open Scheduler (Activation Task World)

private instance : Inhabited Vive.System.Row := ⟨Vive.System.Row.empty 0⟩

def issue (q : CheckedProc) (pc : Nat) :=
  match Scheduler.allocation? q.decl q.code[pc]! with
  | some (i,_,true) => some i
  | _ => none

def Clear (q : CheckedProc) (pc : Nat) := pc < q.code.size ∧ issue q pc = none
instance (q pc) : Decidable (Clear q pc) := by unfold Clear; infer_instance

def Entry (q : CheckedProc) (count : Nat) :=
  0 < q.code.size ∧ (issue q 0).all (fun i => count ≤ i && i < count+q.decl.locals.length)
instance (q count) : Decidable (Entry q count) := by unfold Entry; infer_instance

structure Cursor (q : CheckedProc) (pc : Nat) (rs : Array Vive.System.Row) : Prop where
  inside : pc < q.code.size
  fresh : ∀ i, issue q pc = some i → rs[i]!.next = 0

theorem Cursor.permits {a : Activation} (h : Cursor a.frame.proc a.frame.pc a.banks) : Confluence.Permit {} a := by
  intro i n made ask
  cases made
  · rfl
  · have empty := h.fresh i (by simp only [issue,ask])
    simp [empty]

theorem Clear.cursor (h : Clear q pc) : Cursor q pc rs := ⟨h.1,by simp [h.2]⟩

theorem Entry.cursor {rs : Array Vive.System.Row} (start : Entry q count) (len : rs.size = count) :
    Cursor q 0 (Scheduler.privateBanks w rs q.decl.locals.length).1 := by
  refine ⟨start.1,fun i hit => ?_⟩
  have allowed := start.2
  simp only [hit,Option.all_some,Bool.and_eq_true,decide_eq_true_eq,←len] at allowed
  have room : i - rs.size < q.decl.locals.length := by omega
  have pos : i < (Scheduler.privateBanks w rs q.decl.locals.length).1.size := by rw [BankLifetime.extended_size]; exact allowed.2
  rw [getElem!_pos (Scheduler.privateBanks w rs q.decl.locals.length).1 i pos]
  simp [Scheduler.privateBanks,Array.getElem_append_right allowed.1,room,Vive.System.Row.empty]

def Resolved (p : Checked) (name : String) (count : Nat) :=
  (p.findProc? name).any fun q => decide (Entry q count)

theorem Resolved.call (ok : Resolved p name count) (call : Machine.findProc p name = .ok q) : Entry q count := by
  simpa [Resolved,Provider.resolved call] using ok

def permit (p : Checked) (q : CheckedProc) : Instr → Bool
  | .jump j => decide (Clear q j)
  | .step (.call name _ ids _) y n => decide (Clear q y ∧ Clear q n) && Resolved p name ids.length
  | .step _ y n => decide (Clear q y ∧ Clear q n)
  | _ => true

def shape (p : Checked) := p.procs.all fun q => q.code.all fun i => Interference.exposed q.decl i && permit p q i

theorem shape.at {q : CheckedProc} {pc : Nat} (ok : shape p) (member : q ∈ p.procs) (hit : q.code[pc]? = some ins) :
    Interference.exposed q.decl ins ∧ permit p q ins := by
  obtain ⟨loc,rfl⟩ := Array.getElem?_eq_some_iff.mp hit
  exact Bool.and_eq_true_iff.mp (Array.all_eq_true.mp (List.all_eq_true.mp ok _ member) pc loc)

theorem permit.edges (ok : permit p q (.step op y n)) : Clear q y ∧ Clear q n := by
  unfold permit at ok
  split at ok <;> simp_all

theorem permit.call (ok : permit p q (.step (.call name ts xs ws) y n)) :
    (Clear q y ∧ Clear q n) ∧ Resolved p name xs.length := by simpa [permit] using ok

def Stack (p : Checked) (ks : List Machine.Continuation) :=
  ∀ k ∈ ks, k.caller.proc ∈ p.procs ∧ Clear k.caller.proc k.yes ∧ Clear k.caller.proc k.no

structure Current (p : Checked) (a : Activation) : Prop where
  member : a.frame.proc ∈ p.procs
  cursor : Cursor a.frame.proc a.frame.pc a.banks
  stack : Stack p a.stack

structure Parked (p : Checked) (a : Activation) (site : Parallel.Site) : Prop where
  member : a.frame.proc ∈ p.procs
  ready : ∀ l r, Clear a.frame.proc (site.continuation l r)
  stack : Stack p a.stack

def State (p : Checked) : Task → Prop
  | .active a => Current p a
  | .returned .. => True
  | .joining a site _ l r => Parked p a site ∧ State p l ∧ State p r

theorem Current.enter {a : Activation} (hit : Machine.findProc p name = .ok q)
    (loc : Entry q count) (proc : a.frame.proc = q) (pc : a.frame.pc = 0)
    (banks : a.banks = (Scheduler.privateBanks w rs q.decl.locals.length).1) (len : rs.size = count)
    (stack : Stack p a.stack) : Current p a :=
  ⟨proc.symm ▸ List.mem_of_find?_eq_some (Interleaving.procedure hit),by rw [proc,pc,banks]; exact loc.cursor len,stack⟩

end ViveProofs.Concurrency.Serial.Allocation
