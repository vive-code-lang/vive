-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Logical.Header
import ViveProofs.Parser.Declarations.Module
import ViveProofs.Parser.Headers.Normalize

namespace ViveProofs.Parser.Headers
open Vive.Surface (Token)
open Vive.Surface.Frame (PlaceTypes)
open Vive.Surface.Frame.Logical (Signatures argumentStart)
open Vive.Surface.Frame.Logical.InputGroup
open Vive.Surface.Frame.Logical.Direct (nesting)
open Declarations (except_bind_ok)

inductive InputRows (table : Signatures) (defaults : PlaceTypes) : Nat → Bool → List Token → List Token → Prop where
  | empty : InputRows table defaults d b [] []
  | tail (end_ : d == 0 && t.text == ")") : InputRows table defaults d b (t::ts) (t::ts)
  | literal (more : (d == 0 && t.text == ")") = false) (plain : (b && t.text == ".." && !(opening table defaults ts)) = false)
      (rest : InputRows table defaults (nesting d t.text) (d == 0 && t.text == ",") ts xs) :
      InputRows table defaults d b (t::ts) (t::xs)
  | named (site : b && t.text == ".." && !(opening table defaults (name::ts)))
      (delimiter : ts.head?.any (fun n : Token => n.text == "," || n.text == ")"))
      (lookup : table[name.text]? = some sig) (inputs : eligible sig)
      (rest : InputRows table defaults 0 false ts xs) :
      InputRows table defaults d b (t::name::ts) (contents sig ++ xs)

theorem InputRows.run (h : InputRows table defaults d b ts out) : scan path table defaults d b ts = .ok out := by
  induction h with
  | empty => rw [scan]
  | tail end_ => rw [scan,if_pos end_]; rfl
  | literal more plain _ ih =>
    rw [scan]
    simp only [more,plain,Bool.false_eq_true,↓reduceIte,pure_bind,ih]
    rfl
  | @named b name ts sig xs d t site delimiter lookup inputs _ ih =>
    have mark := beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp site).1).2
    have more : (d == 0 && t.text == ")") = false := by rw [mark]; exact Bool.and_false _
    rw [scan]
    simp only [more,site,delimiter,lookup,inputs,Bool.false_eq_true,↓reduceIte,pure_bind,ih]
    rfl

theorem inputRows_of_scan (run : scan path table defaults d b ts = .ok out) : InputRows table defaults d b ts out := by
  cases ts with
  | nil => rw [scan] at run; cases run; exact .empty
  | cons t ts =>
    rw [scan] at run
    split at run
    · cases run; exact .tail (by assumption)
    split at run
    · split at run <;> try contradiction
      split at run <;> try contradiction
      split at run <;> try contradiction
      split at run <;> try contradiction
      simp only [pure_bind,except_bind_ok,pure,Except.pure,Except.ok.injEq,exists_const,true_and] at run
      obtain ⟨_,more,done⟩ := run
      cases done
      exact .named (by assumption) (by assumption) (by assumption) (by assumption) (inputRows_of_scan more)
      all_goals simp [Vive.Surface.failAt, bind, Except.bind, pure, Except.pure] at run
      all_goals split at run <;> contradiction
    · simp only [pure_bind,except_bind_ok,pure,Except.pure,Except.ok.injEq,exists_const,true_and] at run
      obtain ⟨_,more,done⟩ := run
      cases done
      exact .literal (by apply Bool.eq_false_iff.mpr; assumption)
        (by apply Bool.eq_false_iff.mpr; assumption) (inputRows_of_scan more)
termination_by ts.length

theorem inputRows_iff : scan path table defaults d b ts = .ok out ↔ InputRows table defaults d b ts out :=
  ⟨inputRows_of_scan, InputRows.run⟩

def Spliced (table : Signatures) (defaults : PlaceTypes) (ts out : Array Token) : Prop :=
  let i := argumentStart ts
  if ts[i]?.any (·.text == "(") && ts.any (·.text == "..") then
    ∃ tail, InputRows table defaults 0 true (ts.extract (i+1) ts.size).toList tail ∧
      ts.extract 0 (i+1) ++ tail.toArray = out
  else ts = out

def Grouped (table : Signatures) (defaults : PlaceTypes) (ts out : Array Token) : Prop :=
  ∃ direct : Array Token, Direct.Normal ts direct.toList ∧ Spliced table defaults direct out

theorem grouped_iff : expand path table defaults ts = .ok out ↔ Grouped table defaults ts out := by
  simp only [Grouped,←Direct.normalize_iff,exists_eq_left']
  unfold expand Spliced
  dsimp only
  split <;> simp_all only [Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte,
    except_bind_ok,pure,Except.pure,Except.ok.injEq,exists_const,true_and,inputRows_iff]

end ViveProofs.Parser.Headers
