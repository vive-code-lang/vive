-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Observations

/-! Follow one call operand through a finite state analysis. Each
    concrete step advances the analysis along a reachable edge, and
    a consuming call must find the operand in a ready state. -/
namespace Vive.Compiler.Correspondence.Framed
open Core Analysis.Reachable

structure Consumer (α : Type) where
  slot : Nat
  start : α
  tick : Op → Bool → α → α
  ready : α → Bool

namespace Consumer
variable {α : Type} {m : Consumer α} {q : CheckedProc} {pc : Nat}

def next (m : Consumer α) (g : Checked) (q : CheckedProc) (s : Nat × α) : List (Nat × α) :=
  match (q.code[s.1]? : Option Instr) with
  | some (.jump y) => [(y,s.2)]
  | some (.step op y n) =>
    let t := m.tick op true s.2
    if Alignment.refusal g g op then [(y,t),(n,m.tick op false s.2)] else [(y,t)]
  | _ => []

abbrev Seen (m : Consumer α) (g : Checked) (q : CheckedProc) (pc : Nat) (state : α) :=
  Reach [(0,m.start)] (fun s => .ok (m.next g q s)) (pc,state)

theorem Seen.initial : m.Seen g q 0 m.start := .root (.head _)

theorem Seen.jump (prev : m.Seen g q pc x) (hit : q.code[pc]? = some (.jump j)) : m.Seen g q j x :=
  .step prev rfl (by simp [next,hit])

theorem Seen.act (prev : m.Seen g q pc x) (hit : q.code[pc]? = some (.step op y n))
    (ran : Frame.Order.Performs g q.decl policy s op sample ok t) :
    m.Seen g q (if ok then y else n) (m.tick op ok x) := by
  refine .step prev rfl ?_
  cases ok with
  | true => simp [next,hit]; split <;> simp
  | false => simp [next,hit,ran.enabled rfl]

def needs (m : Consumer α) (q : CheckedProc) (pc : Nat) : Bool :=
  match (q.code[pc]? : Option Instr) with
  | some (.step (Operation.call _ _ args _) _ _) => args.contains m.slot
  | _ => false

abbrev Valid (m : Consumer α) (g : Checked) (q : CheckedProc) :=
  ∀ pc state, m.Seen g q pc state → m.needs q pc = true → m.ready state = true

theorem history (m : Consumer α) (run : Frame.Order.Actual g q policy initial pc s log) :
    ∃ state, m.Seen g q pc state := by
  induction run with
  | start => exact ⟨_,.initial⟩
  | jump _ op ih => obtain ⟨_,seen⟩ := ih; exact ⟨_,seen.jump op⟩
  | act _ op ran ih => obtain ⟨_,seen⟩ := ih; exact ⟨_,seen.act op ran⟩
  | localTransfer _ no => contradiction

def checkAt [BEq α] [LawfulBEq α] [Hashable α] (m : Consumer α) (g : Checked) (q : CheckedProc) (required : Nat → Bool) (message : String) :
    Result (PLift (∀ pc state, m.Seen g q pc state → required pc = true → m.ready state = true)) :=
  match scan : reachableFromRoots [(0,m.start)] (fun s => .ok (m.next g q s)) with
  | .error e => .error e
  | .ok all =>
    if v : ∀ s ∈ all, required s.1 = true → m.ready s.2 = true then
      .ok ⟨by
        intro pc depth seen
        obtain ⟨_,exactly,_⟩ := reachableFromRoots_exact scan
        exact v _ ((exactly _).mpr seen)⟩
    else .error message

def check [BEq α] [LawfulBEq α] [Hashable α] (m : Consumer α) (g : Checked) (q : CheckedProc) (message : String) :
    Result (PLift (m.Valid g q)) := m.checkAt g q (m.needs q) message

theorem Valid.accepts (valid : m.Valid g q) (seen : m.Seen g q pc x)
    (call : q.code[pc]? = some (.step (.call name ts args ws) y n)) (used : m.slot ∈ args) :
    m.ready x = true := valid _ _ seen (by simp [needs,call,used])

end Consumer
end Vive.Compiler.Correspondence.Framed
