-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Logical.Header
import ViveProofs.Except
import ViveProofs.Parser.Headers.Normalize

namespace ViveProofs.Parser.Headers
open Vive.Surface (Token)
open Vive.Surface.Frame (PlaceTypes)
open Vive.Surface.Frame.Logical (Signatures argumentStart signatureFor? selectSignature signaturePath)
open Vive.Surface.Frame.Logical.InputGroup
open Vive.Surface.Frame.Logical.Direct (nesting)

private abbrev target (name : Token) (ts : List Token) := (signaturePath name ts).1
private abbrev afterName (name : Token) (ts : List Token) := ts.drop (signaturePath name ts).2

theorem selected_iff : selectSignature path table defaults name = .ok sig ↔ signatureFor? table defaults name = some sig := by
  cases eq : signatureFor? table defaults name <;> simp [selectSignature,eq,Vive.Surface.failAt]

structure InputItem (table : Signatures) (defaults : PlaceTypes) (name : Token) (rest : List Token) (sig : Array Token) : Prop where
  delimiter : rest.head?.any (fun n => n.text == "," || n.text == ")")
  lookup : ∃ selected, signatureFor? table defaults name = some selected ∧ selected.tokens = sig
  inputs : eligible sig

private theorem item_iff : item path table defaults name rest = .ok sig ↔ InputItem table defaults name rest sig := by
  constructor
  · intro run
    unfold item at run
    split at run <;> try contradiction
    simp only [pure_bind,except_bind_ok_iff,selected_iff] at run
    obtain ⟨chosen,found,rest⟩ := run
    split at rest <;> try contradiction
    cases rest
    exact ⟨by assumption,⟨chosen,found,rfl⟩,by assumption⟩
  · rintro ⟨delimiter,⟨chosen,found,rfl⟩,inputs⟩
    simp [item,delimiter,selected_iff.mpr found,inputs,pure,Except.pure,Bind.bind,Except.bind]

inductive InputRows (table : Signatures) (defaults : PlaceTypes) : Nat → Bool → List Token → List Token → Prop where
  | empty : InputRows table defaults d b [] []
  | tail (end_ : d == 0 && t.text == ")") : InputRows table defaults d b (t::ts) (t::ts)
  | literal (more : (d == 0 && t.text == ")") = false)
      (plain : ¬(b && t.text == ".."))
      (rest : InputRows table defaults (nesting d t.text) (d == 0 && t.text == ",") ts xs) :
      InputRows table defaults d b (t::ts) (t::xs)
  | named (site : b && t.text == "..") (plain : ts.head?.any (·.text == ":") = false)
      (reads : InputItem table defaults (target name ts) (afterName name ts) sig)
      (rest : InputRows table defaults 0 false (afterName name ts) xs) :
      InputRows table defaults d b (t::name::ts) ((contents sig).toList ++ xs)
  | qualified (site : b && t.text == "..") (sep : colon.text = ":")
      (reads : InputItem table defaults (target name ts) (afterName name ts) sig)
      (rest : InputRows table defaults 0 false (afterName name ts) xs) :
      InputRows table defaults d b (t::root::colon::name::ts) (t.toSite.token "<inputs>" :: root :: sig.toList ++ xs)

private theorem more_of_site {t : Token} (site : b && t.text == "..") : (d == 0 && t.text == ")") = false := by
  rw [beq_iff_eq.mp (Bool.and_eq_true_iff.mp site).2]
  exact Bool.and_false _

private theorem literal_scan {t : Token} (more : (d == 0 && t.text == ")") = false)
    (plain : ¬(b && t.text == "..")) :
    scan path table defaults d b (t::ts) acc =
      scan path table defaults (nesting d t.text) (d == 0 && t.text == ",") ts (acc.push t) := by
  rw [scan,if_neg (Bool.eq_false_iff.mp more),if_neg plain]

private theorem named_scan {t : Token} (site : b && t.text == "..") (h : ts.head?.any (·.text == ":") = false) :
    scan path table defaults d b (t::name::ts) acc = (do
      let sig ← item path table defaults (target name ts) (afterName name ts)
      scan path table defaults 0 false (afterName name ts) (acc ++ contents sig)) := by
  rw [scan]
  simp only [more_of_site site,site,h,splice,Bool.false_eq_true,↓reduceIte,pure_bind,target,afterName]
  cases item path table defaults (target name ts) (afterName name ts) <;>
    simp [bind,Except.bind,pure,Except.pure,List.drop_succ_cons]

private theorem qualified_scan {t colon name : Token} (site : b && t.text == "..") (sep : colon.text = ":") :
    scan path table defaults d b (t::root::colon::name::ts) acc = (do
      let sig ← item path table defaults (target name ts) (afterName name ts)
      scan path table defaults 0 false (afterName name ts) (acc ++ (#[t.toSite.token "<inputs>", root] ++ sig))) := by
  rw [scan]
  simp only [more_of_site site,site,List.head?_cons,Option.any_some,sep,splice,beq_self_eq_true,Bool.false_eq_true,
    ↓reduceIte,pure_bind,target,afterName]
  cases item path table defaults (target name ts) (afterName name ts) <;>
    simp [bind,Except.bind,pure,Except.pure,List.drop_succ_cons]

theorem InputRows.run (h : InputRows table defaults d b ts xs) :
    scan path table defaults d b ts acc = .ok (acc ++ xs.toArray) := by
  induction h generalizing acc with
  | empty => simp [scan]
  | tail end_ => rw [scan,if_pos end_]
  | literal more plain _ ih =>
    rw [literal_scan more plain,ih]
    exact congrArg Except.ok (Array.toList_inj.mp (by simp))
  | named site plain reads _ ih =>
    rw [named_scan site plain,item_iff.mpr reads]
    simp only [bind,Except.bind,ih]
    exact congrArg Except.ok (Array.toList_inj.mp (by simp))
  | qualified site sep reads _ ih =>
    rw [qualified_scan site sep,item_iff.mpr reads]
    simp only [bind,Except.bind,ih]
    exact congrArg Except.ok (Array.toList_inj.mp (by simp))

theorem inputRows_of_scan (run : scan path table defaults d b ts acc = .ok out) :
    ∃ xs, InputRows table defaults d b ts xs ∧ acc ++ xs.toArray = out := by
  cases ts with
  | nil =>
    rw [scan] at run
    cases run
    exact ⟨[],.empty,by simp⟩
  | cons t ts =>
    by_cases stop : d == 0 && t.text == ")"
    · rw [scan,if_pos stop] at run; cases run; exact ⟨_,.tail stop,rfl⟩
    have more := Bool.eq_false_iff.mpr stop
    by_cases site : b && t.text == ".."
    · cases ts with
      | nil => rw [scan] at run; simp [more,site,splice,Vive.Surface.failAt] at run
      | cons name rest =>
        by_cases qualified : rest.head?.any (·.text == ":")
        · cases rest with
          | nil => simp at qualified
          | cons colon tail =>
            have sep : colon.text = ":" := by simpa using qualified
            cases tail with
            | nil => rw [scan] at run; simp [more,site,sep,splice,Vive.Surface.failAt,bind,Except.bind] at run
            | cons group tail =>
              rw [qualified_scan site sep] at run
              obtain ⟨_,reads,run⟩ := except_bind_ok_iff.mp run
              obtain ⟨xs,tail,rfl⟩ := inputRows_of_scan run
              exact ⟨_,.qualified site sep (item_iff.mp reads) tail,Array.toList_inj.mp (by simp)⟩
        · have no := Bool.eq_false_iff.mpr qualified
          rw [named_scan site no] at run
          obtain ⟨_,reads,run⟩ := except_bind_ok_iff.mp run
          obtain ⟨xs,tail,rfl⟩ := inputRows_of_scan run
          exact ⟨_,.named site no (item_iff.mp reads) tail,Array.toList_inj.mp (by simp)⟩
    · rw [literal_scan more site] at run
      obtain ⟨xs,tail,rfl⟩ := inputRows_of_scan run
      exact ⟨_,.literal more site tail,Array.toList_inj.mp (by simp)⟩
termination_by ts.length
decreasing_by all_goals subst_vars; simp only [afterName,List.length_drop,List.length_cons]; omega

theorem inputRows_iff : scan path table defaults d b ts acc = .ok out ↔
    ∃ xs, InputRows table defaults d b ts xs ∧ acc ++ xs.toArray = out := by
  refine ⟨inputRows_of_scan, ?_⟩
  rintro ⟨_,rows,rfl⟩
  exact rows.run

def Spliced (table : Signatures) (defaults : PlaceTypes) (ts out : Array Token) (i : Nat) : Prop :=
  if ts[i]?.any (·.text == "(") && ts.any (·.text == "..") then
    ∃ tail, InputRows table defaults 0 true (ts.extract (i+1) ts.size).toList tail ∧
      ts.extract 0 (i+1) ++ tail.toArray = out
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
