-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Result.Lists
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
private def term (s : Selection) (test cell : Array Token) :=
  if s.inverted then [s.at_.token "!",s.at_.token "("] ++ cell.toList ++ test.toList ++ [s.at_.token ")"]
  else cell.toList ++ test.toList

def terms (s : Selection) (test : Array Token) :=
  s.column.cells.toList.map (term s test)

private theorem folded (s : Selection) (test : Array Token) (cells : List (Array Token)) (start : Nat) (out : Array Token) :
    let sep := [s.at_.token (if s.every then "&&" else "||")]
    ((cells.zipIdx start).foldl (fun acc (cell,i) => s.append test acc i cell) out).toList =
      out.toList ++ (if start == 0 || cells.isEmpty then [] else sep) ++ ((cells.map (term s test)).intersperse sep).flatten := by
  induction cells generalizing start out with
  | nil => simp
  | cons cell tail ih =>
    dsimp only
    rw [List.zipIdx_cons,List.foldl_cons,ih]
    cases tail <;> by_cases zero : start = 0 <;> cases neg : s.inverted <;>
      simp [zero,neg,Selection.append,term,List.intersperse,List.append_assoc]

theorem emitted (s : Selection) (test : Array Token) :
    (s.emit test).toList = s.at_.token "(" ::
      ((terms s test).intersperse [s.at_.token (if s.every then "&&" else "||")]).flatten ++ [s.at_.token ")"] := by
  simp only [Selection.emit,Vive.Analysis.Indexed.foldlArray,Vive.Analysis.Indexed.foldlArrayM,←List.foldl_eq_foldlM]
  simp [folded,terms]

def finish (ts out : Array Token) (copied : Nat) := if copied == 0 then ts else out ++ ts.extract copied ts.size

private theorem map_items (go : Array Token → Except String (Array Token)) (xs ys : Array (Array Token)) :
    xs.mapM go = .ok ys ↔ ∃ size : ys.size = xs.size, ∀ i (live : i < ys.size), go (xs[i]'(size ▸ live)) = .ok ys[i] := by
  have eq : xs.mapM go = .ok ys ↔ xs.toList.map go = ys.toList.map Except.ok := by
    rw [←Vive.Core.Result.mapM_ok_iff]
    exact ⟨Vive.Core.Result.mapM_list,fun h => by rw [Array.mapM_eq_mapM_toList,h];rfl⟩
  rw [eq]
  constructor
  · intro items
    have size : ys.size = xs.size := by simpa using congrArg List.length items.symm
    refine ⟨size,fun i live => ?_⟩
    simpa [live,show i < xs.size by omega] using congrArg (·[i]?) items
  · rintro ⟨size,step⟩
    apply List.ext_getElem (by simp [size])
    intro i old live
    simp only [List.length_map,Array.length_toList] at old live
    simpa [live,old] using step i live

inductive Walk (path : String) : Array Token → Nat → Nat → Array Token → Array Token → Prop
  | done (last : ts.size ≤ i) : Walk path ts i copied out (finish ts out copied)
  | keep (live : i < ts.size) (skip : ∀ s, ¬Selected ts i s) (rest : Walk path ts (i+1) copied out result) :
      Walk path ts i copied out result
  | test {cells : Array (Array Token)} (live : i < ts.size) (choice : Selected ts i s)
      (value : suffix.finish {path,tokens := ts,pos := s.column.stop} = .ok (stop,c))
      (size : cells.size = s.column.cells.size)
      (raw : ¬ s.column.grouped → cells = s.column.cells)
      (nested : s.column.grouped → ∀ j (h : j < cells.size),
        Walk path (s.column.cells[j]'(size ▸ h)) 0 0 #[] cells[j])
      (rest : Walk path ts (max (i+1) stop) stop
        (out ++ ts.extract copied i ++ ({s with column.cells := cells} : Selection).emit (ts.extract s.column.stop stop)) result) :
      Walk path ts i copied out result

theorem absent : start? ts i = none ↔ ∀ s, ¬Selected ts i s := by
  simp only [←start_iff]
  cases start? ts i <;> simp

/-- Descending into a predicate consumes its marker and brackets. -/
theorem Selected.smaller (v : Selected ts i s) (j : Nat) (inside : j < s.column.cells.size) :
    s.column.cells[j].size < ts.size := by
  obtain ⟨t,_,col,_,_,_,read,_,rfl⟩ := v
  exact read.smaller j inside

theorem walk (ok : scan path ts i copied out = .ok result) : Walk path ts i copied out result := by
  rw [scan] at ok
  split at ok
  · rename_i live
    cases pick : start? ts i <;> simp only [pick] at ok
    · exact .keep live (absent.mp pick) (walk ok)
    · rename_i s
      obtain ⟨⟨stop,c⟩,args,ok⟩ := Vive.Core.Result.bind_ok ok
      dsimp only at ok
      by_cases nest : s.column.grouped
      · rw [if_pos nest] at ok
        obtain ⟨cells,mapped,ok⟩ := Vive.Core.Result.bind_ok ok
        obtain ⟨size,steps⟩ := (map_items ..).mp mapped
        refine .test live (start_iff.mp pick) args size (fun no => (no nest).elim) ?_ (walk ok)
        intro _ j hj
        have smaller := (start_iff.mp pick).smaller j (size ▸ hj)
        exact walk (steps j hj)
      · rw [if_neg nest] at ok
        exact .test live (start_iff.mp pick) args rfl (fun _ => rfl) (fun yes => (nest yes).elim) (walk ok)
  · cases ok
    exact .done (by omega)
termination_by (ts.size,ts.size-i)

theorem Walk.scan (w : Walk path ts i copied out result) : Frame.Logical.ColumnTest.scan path ts i copied out = .ok result := by
  induction w with
  | done last =>
    rw [Frame.Logical.ColumnTest.scan]
    simp [Nat.not_lt.mpr last,finish,pure,Except.pure]
  | keep live skip _ ih =>
    rw [Frame.Logical.ColumnTest.scan,if_pos live,absent.mpr skip]
    exact ih
  | test live selected value size raw nested _ steps ih =>
    rw [Frame.Logical.ColumnTest.scan,if_pos live,start_iff.mpr selected]
    simp only [value,bind,Except.bind]
    split
    · rename_i hit
      have mapped := (map_items (fun ts => Frame.Logical.ColumnTest.scan path ts 0 0 #[]) _ _).mpr ⟨size,steps hit⟩
      rw [mapped]
      exact ih
    · rename_i no
      rw [raw no] at ih
      exact ih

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

private theorem Selected.sources (v : Selected ts i s) (h : Sites p ts.toList) :
    p s.at_ ∧ ∀ c ∈ s.column.cells.toList, Sites p c.toList := by
  obtain ⟨t,_,col,first,_,_,read,_,rfl⟩ := v
  obtain ⟨live,rfl⟩ := Array.getElem?_eq_some_iff.mp first
  refine ⟨h _ (Array.mem_toList.mpr (Array.getElem_mem live)),?_⟩
  intro c mem x inside
  apply h.extract (position i ts[i]+1+1) (col.stop-1)
  rw [←read.payload.2.2.2]
  exact List.mem_flatMap.mpr ⟨c,mem,inside⟩

private theorem emit_sites (s : Selection) (root : p s.at_) (cells : ∀ c ∈ s.column.cells.toList, Sites p c.toList)
    (pred : Sites p test.toList) : Sites p (s.emit test).toList := by
  have allParts : ∀ part ∈ terms s test, Sites p part := by
    intro part mem
    obtain ⟨c,site,rfl⟩ := List.mem_map.mp mem
    unfold term
    split <;> simp [root,cells c site,pred]
  rw [emitted]
  simpa [root] using joined [s.at_.token (if s.every then "&&" else "||")] (terms s test) (by simp [root]) allParts

theorem Selected.sites (v : Selected ts i s) (h : Sites p ts.toList) (pred : Sites p test.toList) :
    Sites p (s.emit test).toList :=
  emit_sites s (v.sources h).1 (v.sources h).2 pred

theorem Walk.sites (w : Walk path ts i copied out result) (src : Sites p ts.toList) (prior : Sites p out.toList) :
    Sites p result.toList := by
  induction w with
  | done =>
    unfold finish
    split <;> simp [src,prior,-Array.toList_extract,src.extract]
  | keep _ _ _ ih => exact ih src prior
  | @test i ts s stop _ out copied _ cells _ picked _ size raw _ _ visits ih =>
    apply ih src
    simp only [Array.toList_append,Sites.append]
    obtain ⟨root,base⟩ := picked.sources src
    refine ⟨⟨prior,src.extract _ _⟩,emit_sites _ root ?_ (src.extract _ _)⟩
    change ∀ c ∈ cells.toList, Sites p c.toList
    by_cases hit : s.column.grouped
    · intro c inside
      obtain ⟨j,hj,rfl⟩ := Array.getElem_of_mem (Array.mem_toList_iff.mp inside)
      have old : j < s.column.cells.size := size ▸ hj
      exact visits hit j hj (base _ (Array.mem_toList.mpr (Array.getElem_mem old))) (by simp)
    · simpa only [raw hit] using base

end ViveProofs.Parser.Layout.ColumnTest
