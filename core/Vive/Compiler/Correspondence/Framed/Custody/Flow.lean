-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Custody.Carried

/-! For each issued loan, validate the storage route at every
    reachable consuming call. A new acquisition starts a fresh
    interval. The route can change at each intervening operation. -/
namespace Vive.Compiler.Correspondence.Framed.Custody.Loan
open Core Reference Analysis.Reachable
open Frame.Order (Actual)
variable {l : Loan} {q : CheckedProc} {start : Slots} {pc : Nat}

abbrev State := Nat × Option Nat

def next (l : Loan) (g : Checked) (q : CheckedProc) (s : State) : List State :=
  match (q.code[s.1]? : Option Instr) with
  | some (.jump y) => [(y,s.2)]
  | some (.step op y n) =>
    let depth := (l.action q.decl.slots.length op s.2).val
    if Alignment.refusal g g op then [(y,depth),(n,depth)] else [(y,depth)]
  | _ => []

abbrev Seen (l : Loan) (g : Checked) (q : CheckedProc) (pc : Nat) (depth : Option Nat) :=
  Reach [(0,none)] (fun s => .ok (l.next g q s)) (pc,depth)

/-- Fix an acquisition command, then ask about arbitrary components
    it borrows. All their observations come from the same visit. -/
theorem follows (expected : Op) (size : start.size = q.decl.slots.length) (h : Actual g q policy start pc s log) :
    ∃ sample, ∀ (l : Loan), l.command = expected → ∃ depth, l.Seen g q pc depth ∧
      l.CarriesAt g q policy start sample pc s log depth := by
  induction h with
  | start => exact ⟨⟨0,start,[]⟩,fun _ _ => ⟨none,.root (by simp),by simp [CarriesAt]⟩⟩
  | jump prior hit ih =>
    obtain ⟨at_,get⟩ := ih
    refine ⟨at_,fun l eq => ?_⟩
    obtain ⟨d,seen,live⟩ := get l eq
    exact ⟨d,.step seen rfl (by simp [next,hit]),fun k e => .jump (live k e) hit⟩
  | @act pc before trace op y n event ok t prior hit act ih =>
    obtain ⟨at_,get⟩ := ih
    refine ⟨sampleAt op expected ⟨pc,before,trace⟩ at_,fun l eq => ?_⟩
    obtain ⟨d,seen,live⟩ := get l eq
    let result := l.action q.decl.slots.length op d
    rw [←eq]
    refine ⟨result.val,.step seen rfl ?_,result.property.follows (prior.size.trans size) live prior hit act⟩
    cases ok with
    | true => simp [next,hit,result]; split <;> simp
    | false => simp [next,hit,result,act.enabled rfl]
  | localTransfer _ no => contradiction

def needs (l : Loan) (q : CheckedProc) (pc : Nat) : Bool :=
  match (q.code[pc]? : Option Instr) with
  | some (.step (Operation.call _ _ args _) _ _) => args.contains l.consumer
  | _ => false

abbrev Valid (l : Loan) (g : Checked) (q : CheckedProc) :=
  ∀ pc depth, l.Seen g q pc depth → l.needs q pc = true → depth.isSome = true

def check (l : Loan) (g : Checked) (q : CheckedProc) : Result (PLift (l.Valid g q)) :=
  match scan : reachableFromRoots [(0,none)] (fun s => .ok (l.next g q s)) with
  | .error e => .error e
  | .ok all =>
    if ok : ∀ s ∈ all, l.needs q s.1 = true → s.2.isSome = true then
      .ok ⟨by
        intro pc depth seen
        obtain ⟨_,exactly,_⟩ := reachableFromRoots_exact scan
        exact ok _ ((exactly _).mpr seen)⟩
    else .error "the referent may have changed while the argument was borrowed"

theorem consumers (expected : Op) (size : start.size = q.decl.slots.length)
    (run : Actual g q policy start pc s log) (call : q.code[pc]? = some (.step (.call name ts args ws) y n)) :
    ∃ sample, ∀ l : Loan, l.command = expected → l.Valid g q → l.consumer ∈ args →
      ∃ depth, l.Carries g q policy start sample pc s log depth := by
  obtain ⟨at_,all⟩ := follows expected size run
  refine ⟨at_,fun l same ok used => ?_⟩
  obtain ⟨dep,seen,live⟩ := all l same
  have ready := ok _ _ seen (by simp [needs,call,used])
  cases dep with
  | none => contradiction
  | some d => exact ⟨d,live d rfl⟩

end Vive.Compiler.Correspondence.Framed.Custody.Loan
