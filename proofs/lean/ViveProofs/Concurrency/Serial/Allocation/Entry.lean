-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Interference.Action
import Vive.Core.Reference.BankLifetime.Initial
import Vive.Core.Reference.BankLifetime.Private
import Vive.Core.Reference.Interleaving.Bridge.Allocation

/-! The stock scheduler can decline an owner allocation at the last
    epoch of a bank. A private bank introduced upon entering the
    frame has epoch zero. Non-introducing reserve operations share
    the serial allocator decision at every epoch. -/
namespace ViveProofs.Concurrency.Serial.Allocation
open Vive.Core Reference
open Scheduler (Activation Task World)

private instance : Inhabited Vive.System.Row := ⟨Vive.System.Row.empty 0⟩

export Vive.Core.Reference.Interleaving.Bridge.Allocation (issue Resolved permit shape prelude needed Beginning)
abbrev Clear := Vive.Core.Reference.Interleaving.Bridge.Allocation.Clear
abbrev Entry := Vive.Core.Reference.Interleaving.Bridge.Allocation.Entry

structure Cursor (q : CheckedProc) (pc : Nat) (rs : Array Vive.System.Row) : Prop where
  inside : pc < q.code.size
  fresh : ∀ i, needed q pc = some i → rs[i]!.next = 0

theorem Cursor.permits {a : Activation} (h : Cursor a.frame.proc a.frame.pc a.banks) : Confluence.Permit {} a := by
  intro i n made ask
  cases made
  · rfl
  · have empty := h.fresh i (by simp only [needed,issue,ask,Option.orElse])
    simp [empty]

theorem Clear.cursor (h : Clear q pc) : Cursor q pc rs := ⟨h.1,by simp [h.2]⟩

theorem Entry.cursor {rs : Array Vive.System.Row} (start : Entry q count) (len : rs.size = count) :
    Cursor q 0 (Scheduler.privateBanks w rs q.decl.locals.length).1 := by
  refine ⟨start.1,fun i hit => ?_⟩
  have allowed := start.2
  simp only [hit,Option.all_some,Bool.and_eq_true,decide_eq_true_eq,←len] at allowed
  have room : i - rs.size < q.decl.locals.length := by omega
  have pos : i < (Scheduler.privateBanks w rs q.decl.locals.length).1.size := by rw [Scheduler.privateBanks_size]; exact allowed.2
  rw [getElem!_pos (Scheduler.privateBanks w rs q.decl.locals.length).1 i pos]
  simp [Scheduler.privateBanks,Array.getElem_append_right allowed.1,room,Vive.System.Row.empty]

theorem Resolved.call (ok : Resolved p name count) (call : Machine.findProc p name = .ok q) : Entry q count := by
  simpa [Resolved,Provider.resolved call] using ok

theorem beginning (loc : Beginning q) (len : args.size = q.decl.args.length) :
    Cursor q 0 (BankLifetime.start base q args grants).banks := by
  refine ⟨loc.1,fun i ask => ?_⟩
  have high := loc.2
  simp only [ask,Option.all_some,decide_eq_true_eq,←len] at high
  let rs := (BankLifetime.start base q args grants).banks
  have inside : i < rs.size := by rw [BankLifetime.width]; exact high
  have fresh := BankLifetime.initial_name (getElem?_pos rs i inside)
  change rs[i]!.next = 0
  rw [getElem!_pos rs i inside,fresh]
  rfl

theorem shape.fetch {q : CheckedProc} {pc : Nat} (ok : shape p) (member : q ∈ p.procs) (hit : q.code[pc]? = some ins) :
    Interference.exposed q.decl ins ∧ (permit p q ins ∨ (prelude q ins).isSome) := by
  obtain ⟨loc,rfl⟩ := Array.getElem?_eq_some_iff.mp hit
  obtain ⟨op,next⟩ := Bool.and_eq_true_iff.mp (Array.all_eq_true.mp (List.all_eq_true.mp ok _ member) pc loc)
  exact ⟨op,Bool.or_eq_true_iff.mp next⟩

theorem shape.at {q : CheckedProc} {pc : Nat} (ok : shape p) (member : q ∈ p.procs) (hit : q.code[pc]? = some ins)
    (skip : prelude q ins = none := by rfl) : Interference.exposed q.decl ins ∧ permit p q ins := by
  simpa only [skip,Option.isSome_none,Bool.false_eq_true,or_false] using shape.fetch ok member hit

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
