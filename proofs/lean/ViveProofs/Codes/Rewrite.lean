-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Codes.Header

namespace ViveProofs.Codes
open Vive.Surface.Frame
open Vive.Core.Result (bind_ok)

open Vive.Surface (Token failAt)

def Marked (xs : List Token) : Prop := ∃ a b rest, xs = a :: b :: rest ∧ a.text = ":" ∧ b.text = ":"

def target (xs : List Token) := (xs[2]?.map Token.text).getD ""

def lookup (codes : Codes) (family member : String) := codes[family]?.bind (·[member]?)

def token (source : Token) (n : Nat) := {source with text := toString n}

def unknown (path : String) (t : Token) (name : String) : Except String (List Token) :=
  failAt path t.toSite "S_SYNTAX" s!"unknown code '{t.text}::{name}'"

/-- Rewrite each pair of colon tokens and the two surrounding names into the
    decimal ordinal at the original family location. The first unknown reference
    yields its own diagnostic. All other tokens pass through in order. -/
inductive Rewrite (codes : Codes) (path : String) : List Token → Except String (List Token) → Prop
  | done : Rewrite codes path [] (.ok [])
  | plain (h : ¬ Marked xs) (next : Rewrite codes path xs result) :
      Rewrite codes path (t :: xs) (result.map (t :: ·))
  | named (h : Marked xs) (found : lookup codes t.text (target xs) = some n)
      (next : Rewrite codes path (xs.drop 3) result) :
      Rewrite codes path (t :: xs) (result.map (token t n :: ·))
  | missing (h : Marked xs) (unknownName : lookup codes t.text (target xs) = none) :
      Rewrite codes path (t :: xs) (unknown path t (target xs))

theorem Rewrite.unique (a : Rewrite codes path ts r) (b : Rewrite codes path ts s) : r = s := by
  induction a generalizing s with
  | done => cases b; rfl
  | plain h _ ih =>
    cases b with
    | plain _ tail => rw [ih tail]
    | named => contradiction
    | missing => contradiction
  | named h hit _ ih =>
    cases b with
    | plain => contradiction
    | named _ other tail =>
      cases Option.some.inj (hit.symm.trans other)
      rw [ih tail]
    | missing _ none => rw [hit] at none; contradiction
  | missing _ bad =>
    cases b with
    | plain => contradiction
    | named _ other _ => rw [bad] at other; contradiction
    | missing => rfl

private theorem marker (xs : List Token) : Marked xs ↔
    (xs[0]?.any (·.text == ":") && xs[1]?.any (·.text == ":")) = true := by
  cases xs with
  | nil => simp [Marked]
  | cons a tail => cases tail <;> simp [Marked, and_assoc]

private def carry (acc : Array Token) (out : Except String (List Token)) :=
  out.map (fun xs => (acc.toList ++ xs).toArray)

private theorem carry_push (acc : Array Token) (t : Token) (r : Except String (List Token)) :
    carry (acc.push t) r = carry acc (r.map (t :: ·)) := by
  cases r <;> simp [carry, Except.map]

private theorem process (codes : Codes) (path : String) (ts : Array Token) (i : Nat) (acc : Array Token) :
    ∃ result, Rewrite codes path (ts.toList.drop i) result ∧ Codes.resolve.go codes path ts i acc = carry acc result := by
  rw [Codes.resolve.go]
  by_cases inside : i < ts.size
  · rw [dif_pos inside, List.drop_eq_getElem_cons (l := ts.toList) inside]
    let tail := ts.toList.drop (i+1)
    have test := marker tail
    simp only [tail, List.getElem?_drop, Array.getElem?_toList, Nat.add_zero] at test
    have label : target tail = (ts[i+3]?.map Token.text).getD "" := by
      simp [target, tail]
    dsimp only
    by_cases named : Marked tail
    · rw [if_pos (test.mp named), ← label]
      cases read : lookup codes ts[i].text (target tail) with
      | none =>
        refine ⟨_,.missing named read,?_⟩
        unfold lookup at read
        rw [read]
        rfl
      | some n =>
        obtain ⟨r,rest,step⟩ := process codes path ts (i+4) (acc.push (token ts[i] n))
        have rest' : Rewrite codes path (tail.drop 3) r := by simpa [tail] using rest
        refine ⟨_,.named named read rest',?_⟩
        unfold lookup at read
        rw [read]
        exact step.trans (carry_push ..)
    · rw [if_neg (fun h => named (test.mpr h))]
      obtain ⟨r,rest,step⟩ := process codes path ts (i+1) (acc.push ts[i])
      exact ⟨_,.plain named rest,step.trans (carry_push ..)⟩
  · rw [dif_neg inside, List.drop_eq_nil_of_le (as := ts.toList) (Nat.le_of_not_gt inside)]
    exact ⟨.ok [], .done, by simp [carry, Except.map, pure, Except.pure]⟩
termination_by ts.size - i

def Resolved (codes : Codes) (path : String) (ts : List Token) (result : Except String (List Token)) :=
  if codes.isEmpty then result = .ok ts else Rewrite codes path ts result

theorem resolve_iff (codes : Codes) (ts : Array Token) :
    (codes.resolve path ts).map Array.toList = result ↔ Resolved codes path ts.toList result := by
  unfold Resolved Codes.resolve
  split
  · change Except.ok ts.toList = result ↔ _
    exact eq_comm
  · obtain ⟨r,parsed,step⟩ := process codes path ts 0 #[]
    have loaded : (Codes.resolve.go codes path ts 0 #[]).map Array.toList = r := by
      rw [step]
      cases r <;> rfl
    change (Codes.resolve.go codes path ts 0 #[]).map Array.toList = result ↔ _
    rw [loaded]
    exact ⟨fun eq => eq ▸ parsed, fun h => parsed.unique h⟩

end ViveProofs.Codes
