-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Logical
import ViveProofs.Parser.Layout.Static.Sites

/-! Ordered conditional values in an anonymous body end in an explicit final value.
    Earlier rows and all expression operands retain their sites. -/
namespace ViveProofs.Parser.Layout
open Vive.Surface
open Frame.Logical (Header)
namespace Terminal
open Frame.Logical.Terminal

def Selected (h : Header) (ts : Array Token) (i : Nat) :=
  h.outputs.any (·.name == Frame.anonymousResult) = true ∧ 1 < ts.size ∧
    rowStart ts (ts.size-1-1) = i ∧ ts[i]!.column = ts[0]!.column ∧ finalValue ts i (ts.size-1) = true

theorem start_iff : start? ts = some i ↔ 1 < ts.size ∧
    rowStart ts (ts.size-1-1) = i ∧ ts[i]!.column = ts[0]!.column ∧ finalValue ts i (ts.size-1) = true := by
  unfold start?
  by_cases live : 1 < ts.size
  · simp [guard,live,Alternative.failure]
    split <;> simp_all <;> grind
  · simp [guard,live,Alternative.failure]

private theorem earlier (ts : Array Token) (j : Nat) : rowStart ts j ≤ j := by
  rw [rowStart]
  split
  · have := earlier ts (j-1)
    omega
  · exact Nat.le_refl _
termination_by j
decreasing_by simp_all; omega

theorem Selected.before (s : Selected h ts i) : i+1 < ts.size := by
  obtain ⟨_,live,rfl,_⟩ := s
  have := earlier ts (ts.size-1-1)
  omega

/-- A rule has one outer-column condition before an unparenthesized
    delimiter and a nonempty value on its right. -/
def Chosen (ts : Array Token) (a : Frame.Logical.Terminal.Arm stop) :=
  rowStart ts (stop-1) = a.start ∧ ts[a.start]!.column = ts[0]!.column ∧
    delimiter? ts a.start stop = some a.arrow ∧ (a.start == a.arrow || value ts a.start a.arrow true) = true

theorem preceding_iff : preceding? ts stop = some a ↔ Chosen ts a := by
  cases a
  simp [preceding?,Chosen,guard,Option.bind_eq_some,Alternative.failure]
  grind

def emitRule (ts : Array Token) (a : Frame.Logical.Terminal.Arm stop) :=
  ts[a.start]!.toSite.token "if" :: (ts.extract a.start a.arrow).toList ++
    ts[a.arrow]!.toSite.token "return" :: (ts.extract (a.arrow+1) stop).toList

inductive Clauses (ts : Array Token) : Nat → List Token → Prop
  | prior (h : ∀ a : Frame.Logical.Terminal.Arm stop, ¬Chosen ts a) : Clauses ts stop (ts.extract 0 stop).toList
  | ordered {a : Frame.Logical.Terminal.Arm stop} (h : Chosen ts a) (complete : a.missing? = none) (r : Clauses ts a.start xs) : Clauses ts stop (xs ++ emitRule ts a)

theorem ordered (ts : Array Token) (stop : Nat) (ok : rules path ts stop = .ok out) : Clauses ts stop out.toList := by
  rw [rules] at ok
  split at ok
  · rename_i absent
    cases ok
    exact .prior (fun a h => by have := preceding_iff.mpr h; simp [absent] at this)
  · rename_i a picked
    cases complete : a.missing? <;> simp [complete,bind,Except.bind,failAt,pure,Except.pure] at ok
    cases prev : rules path ts a.start <;> simp [prev,pure,Except.pure] at ok
    cases ok
    simpa [emitRule,List.append_assoc] using Clauses.ordered (preceding_iff.mp picked) complete (ordered ts a.start prev)
termination_by stop
decreasing_by grind [Arm.inside]

theorem unique (r : Clauses ts stop xs) : rules path ts stop = .ok xs.toArray := by
  induction r with
  | prior h =>
    rw [rules]
    split
    · simp only [Array.toArray_toList]; rfl
    · rename_i a found
      exact (h a (preceding_iff.mp found)).elim
  | ordered h complete _ ih =>
    rw [rules,preceding_iff.mpr h]
    simp only [complete,ih,bind,Except.bind,pure,Except.pure,Except.ok.injEq]
    apply Array.toList_inj.mp
    simp [emitRule,List.append_assoc]

private theorem entire {ts : Array Token} : Static.Traced ts.toList (ts.extract i j).toList := by
  intro t mem
  obtain ⟨k,h,rfl⟩ := Array.getElem_of_mem (Array.mem_toList_iff.mp mem)
  rw [Array.getElem_extract]
  exact ⟨_,Array.mem_toList_iff.mpr (Array.getElem_mem _),.refl⟩

private theorem synthetic {keyword : String} {ts : Array Token} (live : i < ts.size) :
    Static.Origin ts.toList (ts[i]!.toSite.token keyword) := by
  refine ⟨ts[i]!,?_,rfl,rfl,Nat.le_refl _,.inr rfl⟩
  rw [Array.mem_toList_iff,getElem!_pos ts i live]
  exact Array.getElem_mem live

theorem Clauses.sites (r : Clauses ts stop xs) (live : stop ≤ ts.size) : Static.Traced ts.toList xs := by
  induction r with
  | prior _ => exact entire
  | @ordered stop _ a _ _ _ ih =>
    have := a.inside
    apply Static.Traced.append (ih (by omega))
    exact Static.Traced.append (Static.Traced.cons (synthetic (by omega)) entire)
      (Static.Traced.cons (synthetic (by omega)) entire)

def spelling (ts : Array Token) (i : Nat) :=
  ts[i]!.toSite.token "return" :: ts.toList.drop i

theorem inserted (live : i < ts.size) : (result (ts.extract i ts.size)).toList = spelling ts i := by
  have found : 0 < (ts.extract i ts.size).size := by simp; omega
  have token : (ts.extract i ts.size)[0]! = ts[i]! := by
    rw [getElem!_pos (ts.extract i ts.size) 0 found, Array.getElem_extract, getElem!_pos ts i live]
    rfl
  unfold result spelling
  rw [token]
  simp [List.extract_eq_drop_take]
  apply List.take_of_length_le
  simp

abbrev applicable (h : Header) := h.outputs.any (·.name == Frame.anonymousResult)

inductive Indented (h : Header) (ts : Array Token) : Array Token → Prop
  | skipped (no : applicable h ≠ true) : Indented h ts ts
  | plain (no : preceding? ts (ts.size-1) = none) (absent : ∀ i, ¬Selected h ts i) : Indented h ts ts
  | result (no : preceding? ts (ts.size-1) = none) (at_ : Selected h ts i)
      (group : Clauses ts i previous) (placed : written.toList = previous ++ spelling ts i) : Indented h ts written

theorem indent_iff (h : Header) (ts : Array Token) : h.indented path ts = .ok written ↔ Indented h ts written := by
  constructor
  · unfold Header.indented
    split
    · rename_i yes
      unfold mark
      cases no : preceding? ts (ts.size-1) <;> simp only [failAt,bind,Except.bind,pure,Except.pure]
      · cases hit : start? ts
        · intro eq; cases eq
          apply Indented.plain no
          intro i ⟨_,cond⟩
          have := start_iff.mpr cond
          simp [hit] at this
        · rename_i i
          intro got
          cases prev : rules path ts i <;> simp [prev] at got
          cases got
          have cond : Selected h ts i := ⟨yes,start_iff.mp hit⟩
          exact .result no cond (ordered ts i prev) (by rw [Array.toList_append, inserted (by have := cond.before; omega)])
      · simp
    · intro eq; cases eq
      exact .skipped (by assumption)
  · intro r
    cases r with
    | skipped no => simp [Header.indented,show h.outputs.any _ ≠ true from no]
    | plain no absent =>
      unfold Header.indented
      split
      · rename_i yes
        cases e : start? written with
        | none => simp [mark,no,e,pure,Except.pure,bind,Except.bind]
        | some i => exact (absent i ⟨yes,start_iff.mp e⟩).elim
      · rfl
    | result no cond group placed =>
      have ok := unique (path:=path) group
      simp [Header.indented,cond.1,mark,no,start_iff.mpr cond.2,ok,bind,Except.bind,pure,Except.pure]
      apply Array.toList_inj.mp
      rw [Array.toList_append, List.toList_toArray, inserted (by have := cond.before; omega),placed]

theorem Indented.sites (r : Indented h ts written) :
    Static.Traced ts.toList written.toList ∧ written.back? = ts.back? := by
  cases r with
  | skipped | plain => exact ⟨.refl,rfl⟩
  | @result i _ _ _ cond group placed =>
    have live : i < ts.size := by have := cond.before; omega
    have member : ts[i]! ∈ ts.toList := by
      rw [Array.mem_toList_iff,getElem!_pos ts i live]
      exact Array.getElem_mem live
    rw [← Array.getLast?_toList,← Array.getLast?_toList,placed,spelling]
    constructor
    · apply Static.Traced.append (group.sites (by omega))
      exact Static.Traced.cons (synthetic live) (fun t mem => ⟨t,List.mem_of_mem_drop mem,.refl⟩)
    · have later : ¬ts.toList.length ≤ i := by simp [live]
      have ne := List.getLast?_isSome.mpr (List.ne_nil_of_mem member)
      rw [List.getLast?_append,List.getLast?_cons,List.getLast?_drop,if_neg later]
      cases e : ts.toList.getLast? <;> simp_all

end Terminal
end ViveProofs.Parser.Layout
