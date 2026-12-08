-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Logical.SetList
import ViveProofs.Parser.Layout.Calls.Runs

/-! A comma belongs precisely before each cell after the first in a
    complete plain list. Static row binders retain their separators. -/
namespace ViveProofs.Parser.Layout.SetList
open Vive.Surface
open Frame.Logical.SetList

def Closed (ts : Array Token) (start stop : Nat) :=
  Calls.Run ts.size (cell ts start) (start+1) stop ∧ start+2 < stop ∧
    ts[stop]?.any (fun t => t.line == ts[start]!.line && t.text == "]")

theorem close_iff (inside : start < ts.size) : close? ts start = some stop ↔ Closed ts start stop := by
  unfold Closed close?
  rw [← Calls.through_iff (by omega)]
  dsimp only
  split <;> simp_all <;> grind

def Signed (sign number : Token) : Prop :=
  sign.text = "-" ∧ sign.endColumn = number.column ∧ number.text.front.isDigit

theorem Closed.item (h : Closed ts start stop) (low : start < i) (high : i < stop) :
    ts[i]!.line = ts[start]!.line ∧
      (Signed ts[i-1]! ts[i]! ∨
        ((Vive.Identifier.valid ts[i]!.text ∨ ts[i]!.text.front.isDigit ∨
          ∃ n, ts[i+1]? = some n ∧ Signed ts[i]! n) ∧
         (i = start+1 ∨ ts[i-1]!.endColumn < ts[i]!.column))) := by
  have hit := h.1.accepts i low high
  let pair := fun (s n : Token) => s.text == "-" && s.endColumn == n.column && n.text.front.isDigit
  change (ts[i]!.line == ts[start]!.line && (pair ts[i-1]! ts[i]! ||
    ((Vive.Identifier.valid ts[i]!.text || ts[i]!.text.front.isDigit || ts[i+1]?.any (pair ts[i]!)) &&
     (i == start+1 || ts[i-1]!.endColumn < ts[i]!.column)))) = true at hit
  cases next : ts[i+1]? <;> simpa [next,pair,Signed,and_assoc,or_assoc] using hit

def Internal (ts : Array Token) (i collection k : Nat) :=
  ts[i]!.line ≠ collection ∧ header ts i ∧
    ∃ stop, Closed ts i stop ∧ i+2 ≤ k ∧ k < stop ∧ ts[k-1]!.text ≠ "-"

private theorem within (s t k : Nat) : s ≤ k ∧ k < s+(t-s) ↔ s ≤ k ∧ k < t := by omega

private theorem collected (h : i < ts.size) :
    k ∈ collect ts i row acc ↔ Internal ts i row k ∨ k ∈ acc := by
  unfold collect Internal
  simp only [← close_iff h]
  by_cases r : ts[i]!.line = row <;> by_cases ok : header ts i = true <;>
    cases close? ts i <;> simp [r,ok,within,and_assoc]

inductive Separator (ts : Array Token) : Nat → Nat → Nat → Prop
  | here (active : i < ts.size) (item : Internal ts i (collectionLine ts i row) k) : Separator ts i row k
  | later (active : i < ts.size) (rest : Separator ts (i+1) (collectionLine ts i row) k) : Separator ts i row k

private theorem found (ts : Array Token) (i row : Nat) (acc : List Nat) :
    k ∈ positions ts i row acc ↔ Separator ts i row k ∨ k ∈ acc := by
  rw [positions]
  split
  · rename_i active
    rw [found ts (i+1),collected active]
    constructor
    · rintro (later | here | prev)
      · exact .inl (.later active later)
      · exact .inl (.here active here)
      · exact .inr prev
    · rintro (item|prev)
      · cases item with
        | later _ h => exact .inl h
        | here _ h => exact .inr (.inl h)
      · exact .inr (.inr prev)
  · have no : ¬Separator ts i row k := by intro step; cases step <;> contradiction
    simp [no]
termination_by ts.size-i

theorem commas_iff : (commas ts).contains k ↔ Separator ts 0 0 k := by
  simp [commas,Std.HashSet.contains_ofList,List.contains_iff_mem,found]

end ViveProofs.Parser.Layout.SetList
