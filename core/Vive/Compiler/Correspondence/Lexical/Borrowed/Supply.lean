-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Borrowed.Formals

/-! Assemble call operands according to the logical callee signature.
    A direct loan supplies its incoming descriptor. A window consumes
    the evaluated endpoints at that argument position. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core Core.Reference

def Borrow.slice : Borrow → Nat → Nat → Option Borrow
  | .words xs,start,size => (Span.project xs start size).map .words
  | .bytes b,start,size => (b.window start size).map .bytes

def Loan.take (ctx : Roots) (p : Loan) (words : Packet) : Option (Borrow × Packet) := do
  let d ← ctx p.name
  if p.window then
    let first::stop::rest := words | none
    if first.toNat > stop.toNat then none
    else return (← d.slice first.toNat (stop.toNat-first.toNat),rest)
  return (d,words)

namespace Borrowed

def Formals.supply (ctx : Roots) : Formals → List Loan → Packet → Option Actuals
  | [],[],[] => some []
  | .word::fs,ls,x::xs => (supply ctx fs ls xs).map (.word x :: ·)
  | .view n k::fs,r::ls,xs => do
    let (d,ws) ← r.take ctx xs
    if d.medium = .ofView k ∧ n ∉ Formals.names fs then
      return .view d :: (← supply ctx fs ls ws)
    none
  | _,_,_ => none

def Formals.provide (fs : Formals) (ctx : Roots) : Request → Packet → Option Actuals
  | .procedure _ ls,xs => fs.supply ctx ls xs
  | _,_ => none

theorem Formals.available {fs : Formals} {words : Packet} (h : fs.supply ctx loans words = some xs) :
    ∃ values roots, fs.read xs = some (values,roots) := by
  induction fs generalizing words loans xs with
  | nil =>
    cases loans <;> cases words <;> cases h
    exact ⟨[],.empty,rfl⟩
  | cons f fs ih =>
    cases f with
    | word =>
      cases words with
      | nil => cases loans <;> cases h
      | cons w ws =>
        obtain ⟨tail,r,rfl⟩ := Option.map_eq_some'.mp h
        obtain ⟨ys,env,eq⟩ := ih r
        simp [read,eq]
    | view n k =>
      cases loans with
      | nil => cases words <;> cases h
      | cons l ls =>
        cases got : l.take ctx words with
        | none => simp [supply,got] at h
        | some pair =>
          rcases pair with ⟨d,vs⟩
          simp only [supply,got,bind,Option.bind] at h
          split at h <;> try contradiction
          rename_i ok
          cases r : supply ctx fs ls vs with
          | none => simp [r] at h
          | some tail =>
            have : xs = .view d :: tail := by simpa [r] using h.symm
            subst xs
            obtain ⟨ys,env,eq⟩ := ih r
            simp [read,ok,eq]

theorem Formals.provided {fs : Formals} {words : Packet} (h : fs.provide ctx key words = some xs) :
    ∃ vs env, fs.read xs = some (vs,env) := by
  cases key with
  | procedure _ _ => exact available h
  | launch _ _ => cases h
  | access _ _ => cases h

def plain (n : Nat) : Formals := List.replicate n .word

private theorem supply_plain (h : (plain n).supply ctx loans ws = some xs) :
    ws.length = n ∧ xs = ws.map Actual.word := by
  induction n generalizing ws xs with
  | zero => cases loans <;> cases ws <;> cases h; exact ⟨rfl,rfl⟩
  | succ n ih =>
    simp only [plain,List.replicate_succ] at h
    cases ws with
    | nil => cases loans <;> cases h
    | cons w ws =>
      obtain ⟨tail,r,rfl⟩ := Option.map_eq_some'.mp h
      obtain ⟨len,rfl⟩ := ih r
      simp [len]

theorem provided_plain (h : (plain n).provide ctx key ws = some xs) : ws.length = n ∧ xs = ws.map Actual.word := by
  cases key with
  | procedure _ _ => exact supply_plain h
  | access _ _ | launch _ _ => cases h

@[simp] theorem returned_words (ws : Packet) : returned (ws.map Actual.word) slots := by
  intro i d h
  simp at h

end Borrowed

end Vive.Compiler.Correspondence.Lexical
