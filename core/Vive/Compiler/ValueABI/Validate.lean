-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.ValueABI.Flow

/-! Match the physical entry checks against the expected comparisons.
The result records a common continuation. Copies and sign-key operations
are checked once along each incoming path. Proving a branch composes its
two paths at their join before checking the next field. -/
namespace Vive.Compiler.ValueABI
open Vive.Core

structure Failure where
  pc : Option Nat
  reason : String

def Failure.explain (f : Failure) : String :=
  match f.pc with
  | none => f.reason
  | some i => s!"pc {i}: {f.reason}"

abbrev Verdict := Except Failure

def Checks (q : CheckedProc) (s : Cursor) (p : Plan) (t : Cursor) :=
  ∀ w, if p.run w then Arrives q w s t (p.events w) else Rejects q w s (p.events w)

theorem Checks.skip : Checks q s .skip s := fun _ => Silent.refl _

theorem Checks.follow (a : Checks q s p t) (b : Silent q t u) : Checks q s p u := by
  intro w
  have pass := a w
  split <;> rename_i ok
  · rw [if_pos ok] at pass
    simpa only [List.append_nil] using Arrives.then_ pass (b w)
  · rwa [if_neg ok] at pass

theorem Checks.require (b : Branch q s test y n) (no : ∀ w, Rejects q w n []) :
    Checks q s (.require test) y := by
  intro w
  have next := b w
  by_cases ok : test.run w = true
  · simpa [Plan.run,Plan.events,ok] using next
  · simp only [ok,if_false] at next
    simpa [Plan.run,Plan.events,ok] using Arrives.refused next (no w)

theorem Checks.both (first : Checks q s a t) (second : Checks q t b u) :
    Checks q s (.both a b) u := by
  intro w
  have step := first w
  by_cases left : a.run w = true
  · rw [if_pos left] at step
    have tail := second w
    simp only [Plan.run,Plan.events,left,if_true,Bool.true_and]
    split <;> rename_i right
    · rw [if_pos right] at tail
      exact Arrives.then_ step tail
    · rw [if_neg right] at tail
      exact Arrives.refused step tail
  · simpa [Plan.run,Plan.events,left] using step

theorem Checks.select (b : Branch q s test y n) (yes : Checks q y a exit) (no : Checks q n other exit) :
    Checks q s (.select test a other) exit := by
  intro w
  have route := b w
  by_cases took : test.run w = true
  · simp only [took,if_true,Plan.run,Plan.events] at route ⊢
    have tail := yes w
    split <;> rename_i pass
    · rw [if_pos pass] at tail
      exact Arrives.then_ route tail
    · rw [if_neg pass] at tail
      exact Arrives.refused route tail
  · simp only [took,Bool.false_eq_true,if_false,Plan.run,Plan.events] at route ⊢
    have tail := no w
    split <;> rename_i pass
    · rw [if_pos pass] at tail
      exact Arrives.then_ route tail
    · rw [if_neg pass] at tail
      exact Arrives.refused route tail

private def one (q : CheckedProc) (s : Cursor) (copies : Bool) : Option {dst // Silent q s dst} :=
  match pc : q.code[s.pc]? with
  | some (.jump _) => some ⟨_, .jump pc⟩
  | some (.step (.set dst a) _ _) =>
    if copies then
      if local_ : q.decl.args.length ≤ dst then
        match hit : operand s.homes a with
        | some _ => some ⟨_, .copy pc local_ hit⟩
        | none => none
      else none
    else none
  | some (.step (.bin .xor dst x y) _ _) =>
    if copies then
      if local_ : q.decl.args.length ≤ dst then
        match source : operand s.homes x with
        | some (.word _) =>
          if key : operand s.homes y = some (.constant sign) then some ⟨_, .bias pc local_ source key⟩ else none
        | _ => none
      else none
    else none
  | _ => none

private def scan (q : CheckedProc) (copies : Bool) : Nat → (s : Cursor) → {dst // Silent q s dst}
  | 0, s => ⟨s, .refl⟩
  | k+1, s =>
    match one q s copies with
    | none => ⟨s, .refl⟩
    | some ⟨m, first⟩ =>
      let ⟨t, rest⟩ := scan q copies k m
      ⟨t, first.then_ rest⟩

private structure Split (q : CheckedProc) (s : Cursor) (test : Test) where
  yes : Cursor
  no : Cursor
  checked : Branch q s test yes no

private def branch (q : CheckedProc) (s : Cursor) (test : Test) : Verdict (Split q s test) := do
  let ⟨mid, pre⟩ := scan q true q.code.size s
  match site : q.code[mid.pc]? with
  | some (.step (.cmp cmp a b) y n) =>
    if h : cmp = test.op ∧ operand mid.homes a = some test.a ∧ operand mid.homes b = some test.b then
      have cmp := Branch.test site h.2.1 h.2.2
      return ⟨⟨y,mid.homes⟩, ⟨n,mid.homes⟩, by simpa only [h.1] using Branch.after pre cmp⟩
    throw ⟨some mid.pc, s!"mismatched parameter check, expected {reprStr test}"⟩
  | _ => throw ⟨some mid.pc, s!"expected parameter check {reprStr test}"⟩

private def refuse (q : CheckedProc) (s : Cursor) : Verdict (PLift (∀ w, Rejects q w s [])) := do
  let ⟨mid, pre⟩ := scan q true q.code.size s
  match site : q.code[mid.pc]? with
  | some (.ret false) =>
    return ⟨fun w _ h => by
      obtain ⟨out,path,_⟩ := pre w _ h
      exact ⟨⟨mid.pc,out⟩,path,site⟩⟩
  | _ => throw ⟨some mid.pc, "expected an ordinary refusal for invalid input"⟩

private def joinPaths (q : CheckedProc) (left right : Cursor) :
    Verdict {dst // Silent q left dst ∧ Silent q right dst} := do
  let ⟨l, a⟩ := scan q false q.code.size left
  let ⟨r, b⟩ := scan q false q.code.size right
  if agree : l.pc = r.pc ∧ l.homes.size = r.homes.size then
    return ⟨_,a.then_ (.left l r.homes), by simpa [agree.1] using b.then_ (.right r l.homes agree.2)⟩
  throw ⟨some l.pc, s!"other preflight branch ends at pc {r.pc}"⟩

def validate (q : CheckedProc) (s : Cursor) : (p : Plan) → Verdict {dst // Checks q s p dst}
  | .skip => .ok ⟨s, .skip⟩
  | .require test => do
    let split ← branch q s test
    let no ← refuse q split.no
    return ⟨_, .require split.checked no.down⟩
  | .both a b => do
    let ⟨t,first⟩ ← validate q s a
    let ⟨_,second⟩ ← validate q t b
    return ⟨_, .both first second⟩
  | .select test y n => do
    let split ← branch q s test
    let ⟨l, yes⟩ ← validate q split.yes y
    let ⟨r, no⟩ ← validate q split.no n
    let ⟨_, args⟩ ← joinPaths q l r
    return ⟨_, .select split.checked (yes.follow args.1) (no.follow args.2)⟩

end Vive.Compiler.ValueABI
