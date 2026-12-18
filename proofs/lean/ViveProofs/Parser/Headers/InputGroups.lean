-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Logical.Header
import ViveProofs.Except
import ViveProofs.Parser.Headers.Normalize

namespace ViveProofs.Parser.Headers
open Vive.Surface (Token)
open Vive.Surface.Frame (PlaceTypes)
open Vive.Surface.Frame.Logical (Signatures argumentStart signatureFor? selectSignature signatureAt)
open Vive.Surface.Frame.Logical.InputGroup
open Vive.Surface.Frame.Logical.Direct (nesting)

theorem selected_iff : selectSignature path table defaults name = .ok sig ↔ signatureFor? table defaults name = some sig := by
  cases eq : signatureFor? table defaults name <;> simp [selectSignature,eq,Vive.Surface.failAt]

/-- The selected contract occupies exactly one group. A prefix keeps the
    original root and the selected parentheses. -/
def InputItem (table : Signatures) (defaults : PlaceTypes) (ts : Array Token)
    (i count : Nat) (out : Array Token) : Prop :=
  let prefixed := ts[i+2]?.any (·.text == ":")
  let skip := if prefixed then 3 else 1
  let target := signatureAt ts (i+skip)
  let used := skip+target.2
  ∃ first selected, ts[i+1]? = some first ∧ (ts[i]!.lexical && (!prefixed || ts[i+2]!.lexical)) ∧ (prefixed → i+3 < ts.size) ∧
    ts[i+1+used]?.any (fun t => t.text == "," || t.text == ")") ∧
    signatureFor? table defaults target.1 = some selected ∧ eligible selected.tokens ∧
    used = count ∧
    (if prefixed then #[ts[i]!.toSite.token "<inputs>", first] ++
        (slots selected.tokens).modify 1 (capturedAt target.1.toSite)
      else openedAt (slots selected.tokens) target.1.toSite) = out

private theorem if_ok (p : Prop) [Decidable p] (a b : Except String α) :
    (if p then a else b) = .ok v ↔ (p ∧ a = .ok v) ∨ (¬p ∧ b = .ok v) := by
  by_cases h : p <;> simp [h]

private theorem prefixed_row (prefixed : Bool) (a s flat : Array Token) (site root : Token) :
    (if prefixed then (a.push site).push root ++ s else a ++ flat) =
    a ++ (if prefixed then #[site,root] ++ s else flat) := by
  split <;> exact Array.toList_inj.mp (by simp)

private theorem splice_iff : splice path table defaults ts i acc = .ok (n,out) ↔
    ∃ next, InputItem table defaults ts i n next ∧ acc ++ next = out := by
  unfold InputItem splice
  cases ts[i+1]? <;>
    simp [prefixed_row,if_ok,Vive.Surface.failAt,except_bind_ok_iff,selected_iff,pure,Except.pure,Functor.map,Except.map]
  constructor
  · rintro ⟨written,room,stop,sig,pick,valid,count,joined⟩
    exact ⟨_,⟨written,room,stop,sig,pick,valid,count,rfl⟩,joined⟩
  · rintro ⟨_,⟨written,room,stop,sig,pick,valid,count,rfl⟩,joined⟩
    exact ⟨written,room,stop,sig,pick,valid,count,joined⟩

/-- The closing delimiter ends substitution. Ordinary tokens retain
    their site and order, even inside nested groups. -/
inductive InputRows (table : Signatures) (defaults : PlaceTypes) (ts : Array Token) :
    Nat → Nat → Bool → Array Token → Prop where
  | empty (done : ¬i < ts.size) : InputRows table defaults ts i d b #[]
  | tail (present : i < ts.size) (stop : d == 0 && ts[i].text == ")") :
      InputRows table defaults ts i d b (ts.extract i ts.size)
  | literal (present : i < ts.size) (more : ¬(d == 0 && ts[i].text == ")")) (plain : ¬(b && ts[i].text == ".."))
      (rest : InputRows table defaults ts (i+1) (nesting d ts[i].text) (d == 0 && ts[i].text == ",") xs) :
      InputRows table defaults ts i d b (#[ts[i]] ++ xs)
  | group (present : i < ts.size) (site : b && ts[i].text == "..") (reads : InputItem table defaults ts i n next)
      (rest : InputRows table defaults ts (i+1+n) 0 false xs) :
      InputRows table defaults ts i d b (next ++ xs)

theorem InputRows.run (h : InputRows table defaults ts i d b xs) :
    scan path table defaults ts i d b acc = .ok (acc ++ xs) := by
  induction h generalizing acc with
  | empty done => rw [scan,dif_neg done,Array.append_empty]
  | tail present stop => rw [scan,dif_pos present,if_pos stop]
  | literal present more plain _ ih =>
    rw [scan,dif_pos present,if_neg more,if_neg plain,ih]
    exact congrArg Except.ok (Array.toList_inj.mp (by simp))
  | group present site reads _ ih =>
    have word := beq_iff_eq.mp (Bool.and_eq_true_iff.mp site).2
    rw [scan,dif_pos present,if_neg (by simp [word]),if_pos site,splice_iff.mpr ⟨_,reads,rfl⟩]
    simp [bind,Except.bind,ih,Array.append_assoc]

theorem inputRows_of_scan (run : scan path table defaults ts i d b acc = .ok out) :
    ∃ xs, InputRows table defaults ts i d b xs ∧ acc ++ xs = out := by
  rw [scan] at run
  split at run
  · rename_i present
    dsimp only at run
    split at run
    · cases run; exact ⟨_,.tail present (by assumption),rfl⟩
    split at run
    · obtain ⟨⟨n,next⟩,reads,tail⟩ := except_bind_ok_iff.mp run
      obtain ⟨group,selected,rfl⟩ := splice_iff.mp reads
      obtain ⟨xs,rest,rfl⟩ := inputRows_of_scan tail
      exact ⟨_,.group present (by assumption) selected rest,(Array.append_assoc ..).symm⟩
    · obtain ⟨xs,rest,rfl⟩ := inputRows_of_scan run
      exact ⟨_,.literal present (by assumption) (by assumption) rest,Array.toList_inj.mp (by simp)⟩
  · cases run; exact ⟨_,.empty (by assumption),by simp⟩
termination_by ts.size-i

theorem inputRows_iff : scan path table defaults ts i d b acc = .ok out ↔
    ∃ xs, InputRows table defaults ts i d b xs ∧ acc ++ xs = out := by
  refine ⟨inputRows_of_scan, ?_⟩
  rintro ⟨_,rows,rfl⟩
  exact rows.run

def Spliced (table : Signatures) (defaults : PlaceTypes) (ts out : Array Token) (i : Nat) : Prop :=
  if ts[i]?.any (·.text == "(") && ts.any (·.text == "..") then
    ∃ tail, InputRows table defaults ts (i+1) 0 true tail ∧ ts.extract 0 (i+1) ++ tail = out
  else ts = out

def Grouped (table : Signatures) (defaults : PlaceTypes) (ts out : Array Token) : Prop :=
  ∃ direct : Array Token, Direct.Normal ts direct.toList ∧ Spliced table defaults direct out (argumentStart ts)

theorem grouped_iff : expand path table defaults ts = .ok out ↔ Grouped table defaults ts out := by
  simp only [Grouped,←Direct.normalize_iff,exists_eq_left']
  unfold expand Spliced
  dsimp only
  split <;> simp_all only [Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte,
    except_bind_ok_iff,pure,Except.pure,Except.ok.injEq,exists_const,true_and,inputRows_iff]

end ViveProofs.Parser.Headers
