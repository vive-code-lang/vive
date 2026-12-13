-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.Ordinary.Procedure
import ViveProofs.CoreSyntax.Ebnf.Restricted
import ViveProofs.Grammar.Search

/-! Expand attached punctuation into the terminal vocabulary of
    the reference. The pack proof records each physical word's
    boundaries, including the full original type spelling. -/
namespace ViveProofs.CoreSyntax.Ebnf.Ordinary
open Vive.Source (Declaration Line statement)
open Grammar (Rules)
open Grammar.Rule (ref)

private def trailing (marker w : String) :=
  if w.endsWith marker then [w.dropRight marker.length,marker] else [w]

private theorem trailing_packs (marker w : String) : pack (trailing marker w) = w := by
  unfold trailing
  split
  · rename_i suffix
    apply String.ext
    simpa [pack] using ((Text.endsWith_dropRight w marker).mp suffix).symm
  · exact pack_one _

private def state (name : String) := match name.splitOn "." with
  | [n,s] => [n,".",s]
  | _ => [name]

private theorem state_packs (s : String) : pack (state s) = s := by
  unfold state
  split
  · rename_i n t eq
    apply String.ext
    simpa [pack,String.toList] using ((Text.splitOn_two s '.').mp eq).1.symm
  · exact pack_one _

private def annotated (w : String) := match w.splitOn ":" with
  | [n,t] => if n.startsWith "@" then [n ++ ":",t] else trailing "?" n ++ [":",t]
  | _ => trailing "?" w

private theorem annotation_packs (w : String) : pack (annotated w) = w := by
  unfold annotated
  split
  · rename_i n t eq
    have e := ((Text.splitOn_two w ':').mp eq).1.symm
    split
    · apply String.ext; simpa [pack,String.toList] using e
    · rw [pack_append,trailing_packs]
      apply String.ext; simpa [pack,String.toList] using e
  · exact trailing_packs _ _

private def part (header : Bool) (w : String) := match w.toList with
  | '%' :: xs => "%" :: state (String.mk xs)
  | _ => if header then annotated w else Restricted.terminals w

private theorem part_packs (header : Bool) (w : String) : pack (part header w) = w := by
  unfold part
  split
  · rename_i xs eq
    change pack (["%"] ++ state _) = _
    rw [pack_append,pack_one,state_packs]
    exact congrArg String.mk eq.symm
  · split
    · exact annotation_packs w
    · exact Restricted.preserves w

def splitWord (header : Bool) (w : String) :=
  if header then (Vive.Source.Signature.groupWords w).flatMap (part true) else part false w

theorem split_packs (header : Bool) (w : String) : pack (splitWord header w) = w := by
  unfold splitWord
  split
  · rw [List.flatMap,pack_flatten]
    simp [List.map_map,Function.comp_def,part_packs,groupWords_pack]
  · exact part_packs _ _

private theorem original (header : Bool) (ws : List String) : (ws.map (splitWord header)).map pack = ws := by
  simp [List.map_map,Function.comp_def,split_packs]

def lineParts (ws : List String) :=
  let (m,body) := statement ws
  (m.map (fun n => [n,":"])).toList ++ body.map (splitWord false) ++ [["\n"]]

theorem line_packs (ws : List String) : (lineParts ws).map pack = FrameRules.printed ws := by
  unfold lineParts FrameRules.printed
  cases h : statement ws with
  | mk m body =>
    have spec := Body.statement_iff.mp h
    simp only [List.map_append,original,List.map_cons,pack_one,List.map_nil]
    cases spec with
    | marked found =>
      have eq := congrArg String.mk found
      simp [pack,String.toList] at eq ⊢
      exact congrArg String.mk eq.symm
    | _ => rfl

def terminalBlocks (d : Declaration) :=
  (Vive.Source.sourceHeader d.header.words).map (splitWord true) ++ [["\n"]] ++ d.body.toList.flatMap (lineParts ∘ Line.words) ++ [["end"],["\n"]]

theorem blocks_pack (d : Declaration) : (terminalBlocks d).map pack = words d := by
  have rows (xs : List Line) : (xs.flatMap (lineParts ∘ Line.words)).map pack = (xs.map Line.words).flatMap FrameRules.printed := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp only [List.flatMap_cons,List.map_append,Function.comp_apply,line_packs,ih,List.map_cons]
  simp only [terminalBlocks,words,FrameRules.block,List.map_append,original,rows,List.map_cons,pack_one,List.map_nil,List.append_assoc]

/-- Colons of labels, periods of named states and permit openers
    belong to packed words. Keep their attachment when searching
    the grammar on the expanded terminals. -/
def Attached (ws : List String) := ∀ w ∈ ws, w ∉ [":",".","call.permit["]

instance : Decidable (Attached ws) := by unfold Attached; infer_instance

def certify (g : Rules) (d : Declaration) : Option (PLift (Written g (ref "procedure") (words d))) :=
  if ok : Attached (words d) ∧ (Grammar.search g vocabulary (ref "procedure") (terminalBlocks d).flatten).isSome then
    some ⟨by rw [←blocks_pack d]; exact Written.ofParts (Grammar.search_iff.mp ok.2)⟩
  else none

theorem certify_iff : (certify g d).isSome ↔ Attached (words d) ∧ Accepts g (ref "procedure") (terminalBlocks d).flatten := by
  unfold Accepts
  rw [←Grammar.search_iff]
  unfold certify
  split <;> simp_all

end ViveProofs.CoreSyntax.Ebnf.Ordinary
