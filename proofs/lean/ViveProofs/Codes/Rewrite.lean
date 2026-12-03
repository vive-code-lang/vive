-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Codes.Header

namespace ViveProofs.Codes
open Vive.Surface.Frame
open Vive.Core.Result (bind_ok)

open Vive.Surface (Token failAt)

/-- Family substitutions produce one joined token. A source occurrence
    consumes the family, both colon tokens and the member. -/
def label (t : Token) (xs : List Token) : Option (String × String × Nat) :=
  match Codes.qualified? t.text with
  | some (f,m) => some (f,m,0)
  | none =>
    match xs with
    | a::b::c::_ => if a.text = ":" ∧ b.text = ":" then some (t.text,c.text,3) else none
    | _ => none

def token (source : Token) (n : Nat) := {source with text := toString n}

def unknown (path : String) (t : Token) (family name : String) : Except String (List Token) :=
  failAt path t.toSite "S_SYNTAX" s!"unknown code '{family}::{name}'"

/-- Each resolved reference becomes its decimal ordinal at the original family
    location. The first unknown reference yields its own diagnostic. -/
inductive Rewrite (codes : Codes) (path : String) : List Token → Except String (List Token) → Prop
  | done : Rewrite codes path [] (.ok [])
  | plain (h : label t xs = none) (next : Rewrite codes path xs result) :
      Rewrite codes path (t :: xs) (result.map (t :: ·))
  | named (h : label t xs = some (f,m,extra)) (found : lookup codes f m = some n)
      (next : Rewrite codes path (xs.drop extra) result) :
      Rewrite codes path (t :: xs) (result.map (token t n :: ·))
  | missing (h : label t xs = some (f,m,extra)) (unknownName : lookup codes f m = none) :
      Rewrite codes path (t :: xs) (unknown path t f m)

theorem Rewrite.unique (a : Rewrite codes path ts r) (b : Rewrite codes path ts s) : r = s := by
  induction a generalizing s with
  | done => cases b; rfl
  | plain h _ ih =>
    cases b with
    | plain _ tail => rw [ih tail]
    | named present => rw [h] at present; contradiction
    | missing present => rw [h] at present; contradiction
  | named h hit _ ih =>
    cases b with
    | plain absent => rw [h] at absent; contradiction
    | named present other tail =>
      cases Option.some.inj (h.symm.trans present)
      cases Option.some.inj (hit.symm.trans other)
      rw [ih tail]
    | missing present bad =>
      cases Option.some.inj (h.symm.trans present)
      rw [hit] at bad
      contradiction
  | missing h bad =>
    cases b with
    | plain absent => rw [h] at absent; contradiction
    | named present other _ =>
      cases Option.some.inj (h.symm.trans present)
      rw [bad] at other
      contradiction
    | missing present =>
      cases Option.some.inj (h.symm.trans present)
      rfl

private theorem marker (xs : List Token) :
    (do
      guard (xs[0]?.any (·.text == ":") && xs[1]?.any (·.text == ":"))
      return (name,(← xs[2]?).text,3)) =
    (match xs with
    | a::b::c::_ => if a.text = ":" ∧ b.text = ":" then some (name,c.text,3) else none
    | _ => none : Option (String × String × Nat)) := by
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c,xs⟩⟩⟩ <;> simp [guard] <;> split <;> simp_all

private theorem label_at (ts : Array Token) (inside : i < ts.size) :
    Codes.codeAt? ts[i].text ts i = label ts[i] (ts.toList.drop (i+1)) := by
  have test := marker (name := ts[i].text) (ts.toList.drop (i+1))
  simp only [List.getElem?_drop, Array.getElem?_toList, Nat.add_zero] at test
  simp only [Codes.codeAt?,label]
  cases Codes.qualified? ts[i].text with
  | none => exact test
  | some pair => cases pair; rfl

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
    dsimp only
    rw [label_at ts inside]
    cases named : label ts[i] tail with
    | none =>
      obtain ⟨r,rest,step⟩ := process codes path ts (i+1) (acc.push ts[i])
      exact ⟨_,.plain named rest,step.trans (carry_push ..)⟩
    | some triple =>
      obtain ⟨f,m,extra⟩ := triple
      dsimp only
      cases read : lookup codes f m with
      | none =>
        refine ⟨_,.missing named read,?_⟩
        unfold lookup at read
        rw [read]
        rfl
      | some n =>
        obtain ⟨r,rest,step⟩ := process codes path ts (i+1+extra) (acc.push (token ts[i] n))
        have rest' : Rewrite codes path (tail.drop extra) r := by simpa [tail] using rest
        refine ⟨_,.named named read rest',?_⟩
        unfold lookup at read
        rw [read]
        exact step.trans (carry_push ..)
  · rw [dif_neg inside, List.drop_eq_nil_of_le (as := ts.toList) (Nat.le_of_not_gt inside)]
    exact ⟨.ok [], .done, by simp [carry, Except.map, pure, Except.pure]⟩
termination_by ts.size - i

theorem resolve_iff (codes : Codes) (ts : Array Token) :
    (codes.resolve path ts).map Array.toList = result ↔ Rewrite codes path ts.toList result := by
  obtain ⟨r,parsed,step⟩ := process codes path ts 0 #[]
  have loaded : (Codes.resolve.go codes path ts 0 #[]).map Array.toList = r := by
    rw [step]
    cases r <;> rfl
  change (Codes.resolve.go codes path ts 0 #[]).map Array.toList = result ↔ _
  rw [loaded]
  exact ⟨fun eq => eq ▸ parsed, fun h => parsed.unique h⟩

end ViveProofs.Codes
