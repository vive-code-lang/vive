-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Logical.ColumnTest
import ViveProofs.Parser.Column
import ViveProofs.Parser.Layout.Sites

/-! The selection identifies one complete column in the token stream.
    Each scalar test occupies its own position in the ordered chain.
    With no such selection the token stream is identical. -/
namespace ViveProofs.Parser.Layout.ColumnTest
open Vive.Surface
open Frame.Logical.ColumnTest
open ViveProofs.Parser.Column (Read)

def position (i : Nat) (t : Token) := if t.text == "!" then i+1 else i

def Selected (ts : Array Token) (i : Nat) (s : Selection) :=
  ∃ t root cells, ts[i]? = some t ∧ ts[position i t]? = some root ∧
    (root.text = "all" ∨ root.text = "any") ∧ Read ts (position i t+1) cells ∧
    Column.separated ts (position i t+1) ∧
    (⟨t.toSite, t.text == "!", (root.text == "all") != (t.text == "!"), cells⟩ : Selection) = s

theorem start_iff : start? ts i = some s ↔ Selected ts i s := by
  have either (p q : Prop) : (p ∨ q) ↔ (¬p → q) := by by_cases h : p <;> simp [h]
  simp [either,start?,Selected,position,Option.bind_eq_some,guard,Alternative.failure,←Column.recognized]

/-- Generated punctuation uses the root site. Each test retains its
    own exact cells and shared projection/comparison tokens. -/
def terms (s : Selection) (test : Array Token) :=
  s.column.cells.toList.map fun cell =>
    if s.inverted then [s.at_.token "!",s.at_.token "("] ++ cell.toList ++ test.toList ++ [s.at_.token ")"]
    else cell.toList ++ test.toList

theorem emitted (s : Selection) (test : Array Token) :
    (s.emit test).toList = s.at_.token "(" ::
      ((terms s test).intersperse [s.at_.token (if s.every then "&&" else "||")]).flatten ++ [s.at_.token ")"] := by
  simp [Selection.emit,terms,Selection.term]

def finish (ts out : Array Token) (copied : Nat) := if copied == 0 then ts else out ++ ts.extract copied ts.size

inductive Walk (path : String) (ts : Array Token) : Nat → Nat → Array Token → Array Token → Prop
  | done (last : ts.size ≤ i) : Walk path ts i copied out (finish ts out copied)
  | keep (live : i < ts.size) (skip : ∀ s, ¬Selected ts i s) (rest : Walk path ts (i+1) copied out result) :
      Walk path ts i copied out result
  | test (live : i < ts.size) (choice : Selected ts i s)
      (value : suffix.finish {path,tokens := ts,pos := s.column.stop} = .ok (stop,c))
      (rest : Walk path ts (max (i+1) stop) stop (out ++ ts.extract copied i ++ s.emit (ts.extract s.column.stop stop)) result) :
      Walk path ts i copied out result

theorem absent : start? ts i = none ↔ ∀ s, ¬Selected ts i s := by
  simp only [←start_iff]
  cases start? ts i <;> simp

theorem walk (ok : scan path ts i copied out = .ok result) : Walk path ts i copied out result := by
  rw [scan] at ok
  split at ok
  · rename_i live
    cases pick : start? ts i <;> simp only [pick] at ok
    · exact .keep live (absent.mp pick) (walk ok)
    · rename_i s
      cases get : suffix.finish {path,tokens := ts,pos := s.column.stop} with
      | error _ => simp [get,bind,Except.bind] at ok
      | ok pair =>
        obtain ⟨stop,c⟩ := pair
        simp only [get,bind,Except.bind] at ok
        exact .test live (start_iff.mp pick) get (walk ok)
  · cases ok
    exact .done (by omega)
termination_by ts.size-i

theorem Walk.scan (w : Walk path ts i copied out result) : Frame.Logical.ColumnTest.scan path ts i copied out = .ok result := by
  induction w with
  | done last =>
    rw [Frame.Logical.ColumnTest.scan]
    simp [Nat.not_lt.mpr last,finish,pure,Except.pure]
  | keep live skip _ ih =>
    rw [Frame.Logical.ColumnTest.scan,if_pos live,absent.mpr skip]
    exact ih
  | test live selected value _ ih =>
    rw [Frame.Logical.ColumnTest.scan,if_pos live,start_iff.mpr selected]
    simpa [value,bind,Except.bind] using ih

theorem expansion : expand path ts = .ok out ↔ Walk path ts 0 0 #[] out := ⟨walk,Walk.scan⟩

private theorem omitted (plain : ∀ i s, ¬Selected ts i s) (i) : Walk path ts i 0 #[] ts := by
  by_cases live : i < ts.size
  · exact .keep live (plain i) (omitted plain (i+1))
  · exact .done (by omega)
termination_by ts.size-i

theorem ordinary (plain : ∀ i s, ¬Selected ts i s) : expand path ts = .ok ts := expansion.mpr (omitted plain 0)

private theorem joined (sep : List Token) (parts : List (List Token)) (delim : Sites p sep)
    (each : ∀ part ∈ parts, Sites p part) : Sites p (parts.intersperse sep).flatten := by
  induction parts with
  | nil => simp
  | cons part more ih =>
    have here := each part (by simp)
    have tail := ih (fun rest mem => each rest (by simp [mem]))
    cases more with
    | nil => simp [here]
    | cons next xs =>
      simpa only [List.intersperse_cons₂,List.flatten_cons,Sites.append] using And.intro here (And.intro delim tail)

theorem Selected.sites (v : Selected ts i s) (h : Sites p ts.toList) (pred : Sites p test.toList) :
    Sites p (s.emit test).toList := by
  have root : p s.at_ := by
    obtain ⟨t,_,_,first,_,_,_,_,rfl⟩ := v
    obtain ⟨live,rfl⟩ := Array.getElem?_eq_some_iff.mp first
    exact h _ (Array.mem_toList.mpr (Array.getElem_mem live))
  have cell (c : Array Token) (mem : c ∈ s.column.cells.toList) : Sites p c.toList := by
    obtain ⟨t,_,col,_,_,_,read,_,rfl⟩ := v
    have kept := read.payload.2.2.2
    intro x inside
    apply h.extract (position i t+1+1) (col.stop-1)
    rw [←kept]
    exact List.mem_flatMap.mpr ⟨c,mem,inside⟩
  have allParts : ∀ part ∈ terms s test, Sites p part := by
    intro part mem
    obtain ⟨c,site,rfl⟩ := List.mem_map.mp mem
    split <;> simp [root,cell c site,pred]
  rw [emitted]
  simpa [root] using joined [s.at_.token (if s.every then "&&" else "||")] (terms s test) (by simp [root]) allParts

theorem Walk.sites (w : Walk path ts i copied out result) (src : Sites p ts.toList) (prior : Sites p out.toList) :
    Sites p result.toList := by
  induction w with
  | done =>
    unfold finish
    split <;> simp [src,prior,-Array.toList_extract,src.extract]
  | keep _ _ _ ih => exact ih prior
  | test _ picked _ _ ih =>
    apply ih
    simp only [Array.toList_append,Sites.append]
    exact ⟨⟨prior,src.extract _ _⟩,picked.sites src (src.extract _ _)⟩

end ViveProofs.Parser.Layout.ColumnTest
