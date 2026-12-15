-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Logical.Static
import ViveProofs.Parser.Layout.Lines

/-! The body of a static directive begins on a deeper physical
    line and ends before the next line at its column or shallower.
    The final token marks the end of the stream. -/
namespace ViveProofs.Parser.Layout.Static
open Vive.Surface
open Vive.Surface.Frame.Logical.Static (Region region)
open Vive.Surface.Frame.Logical.Rows (untilColumn)

/-- The cursor belongs to the body when it is before the end marker
    and either continues a row or opens a deeper row. -/
def Inside (ts : Array Token) (col : Nat → Nat) (i : Nat) :=
  i+1 < ts.size ∧ (ts[i-1]!.line = ts[i]!.line ∨ col i < ts[i]!.column)

instance : Decidable (Inside ts col i) := by unfold Inside; infer_instance

inductive Interval (ts : Array Token) (col : Nat → Nat) : Nat → Nat → Prop where
  | last (outside : ¬ Inside ts col i) : Interval ts col i i
  | more (head : Inside ts col i) (line : Line ts i j) (tail : Interval ts col j k) : Interval ts col i k

theorem Interval.bounds (span : Interval ts col i j) : i ≤ j ∧ (i < ts.size → j < ts.size) := by
  induction span with
  | last _ => omega
  | more head line _ ih =>
    exact ⟨Nat.le_trans line.forward ih.1,fun _ => ih.2 line.bound⟩

theorem Interval.unique (a : Interval ts col start i) (b : Interval ts col start j) : i = j := by
  induction a generalizing j with
  | last no => cases b <;> simp_all
  | more head line tail ih =>
    cases b with
    | last no => contradiction
    | more _ line' tail' =>
      cases line.unique line'
      exact ih tail'

private theorem limit_eq (ts col i) :
    untilColumn ts col i = if Inside ts col i then untilColumn ts col (Frame.Logical.Rows.stop ts i) else i := by
  rw [untilColumn]
  by_cases live : i+1 < ts.size
  · have here : i < ts.size := by omega
    have prev : i-1 < ts.size := by omega
    simp only [dif_pos live,Inside,getElem!_pos ts i here,getElem!_pos ts (i-1) prev,
      Bool.and_eq_true,bne_iff_ne,decide_eq_true_eq,live,true_and]
    by_cases same : ts[i-1].line = ts[i].line
    · simp [same]
    · by_cases deeper : col i < ts[i].column <;> simp [same,deeper,Nat.not_le.mpr,←Nat.not_lt]
  · simp [live,Inside]

theorem extent (ts col i) : Interval ts col i (untilColumn ts col i) := by
  rw [limit_eq]
  split
  · rename_i in_
    have live := in_.1
    have row := complete (ts:=ts) (i:=i) (by omega)
    have progress := row.progress live
    exact .more in_ row (extent ts col _)
  · rename_i stop
    exact .last stop
termination_by ts.size - i
decreasing_by omega

def Begins (ts : Array Token) (col first : Nat) :=
  first+1 < ts.size ∧ col < ts[first]!.column ∧ ts[first]!.line ≠ ts[first-1]!.line

def Area (ts : Array Token) (col first : Nat) (body : Region) :=
  Begins ts col first ∧ Interval ts (fun _ => col) first body.stop ∧ body.shift = ts[first]!.column-col

theorem region_iff : region path ts anchor first = .ok body ↔ Area ts anchor.column first body := by
  unfold region Area
  by_cases ok : Begins ts anchor.column first
  · have full := extent ts (fun _ => anchor.column) first
    simp only [Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq,Nat.not_le.mpr ok.1,Nat.not_le.mpr ok.2.1,
      ok.2.2,or_false,↓reduceIte,bind,Except.bind,pure,Except.pure,Except.ok.injEq,ok,true_and]
    constructor
    · rintro rfl; exact ⟨full,rfl⟩
    · rintro ⟨size,delta⟩
      cases body
      cases size.unique full
      cases delta
      rfl
  · have err : first+1 ≥ ts.size ∨ ts[first]!.column ≤ anchor.column ∨ ts[first]!.line = ts[first-1]!.line := by
      unfold Begins at ok
      omega
    simp [or_assoc,err,failAt,bind,Except.bind,ok]

theorem Area.bounds (h : Area ts col first body) : first < body.stop ∧ body.stop < ts.size := by
  obtain ⟨begins,interval,delta⟩ := h
  have positive : Inside ts (fun _ => col) first := ⟨begins.1,Or.inr begins.2.1⟩
  generalize body.stop = n at *
  cases interval with
  | last no => contradiction
  | more head line tail =>
    exact ⟨Nat.lt_of_lt_of_le (line.progress head.1) tail.bounds.1,tail.bounds.2 line.bound⟩

/-- A sibling can close a private binding when it leaves the invocation.
    A static alternative still belongs with the condition it follows. -/
def returnColumn (codes : Frame.Family.Scope) (ts : Array Token) (i j : Nat) :=
  let key := ts[i+1]!.text
  let col := ts[i]!.column
  if Frame.privateName key && (codes.privateRoots ts[i]!.line).owns key && ts[j]!.column == col then
    if (codes.privateRoots ts[j]!.line).owns key || (ts[j]!.text == "static" && Frame.Logical.Static.alternative ts j) then col-1 else col
  else col-1

/-- A later shared binding keeps the ordinary sibling extent. -/
def bindingColumn (codes : Frame.Family.Scope) (ts : Array Token) (i first : Nat) : Nat → Nat :=
  let close := returnColumn codes ts i
  if Frame.Logical.Static.sharedSuffix codes ts i first (untilColumn ts close first) then
    fun _ => ts[i]!.column-1
  else close

private theorem binding_area (codes : Frame.Family.Scope) (local_ : Frame.FamilyDirective.operation ts i = "let") :
    Frame.Logical.Static.area codes path ts i first =
      .ok ⟨untilColumn ts (bindingColumn codes ts i first) first,0⟩ := by
  have col : ((Frame.Logical.Static.privateColumn? codes ts i).getD fun _ => ts[i]!.column-1) =
      returnColumn codes ts i := by
    funext j
    simp only [Frame.Logical.Static.privateColumn?,returnColumn,withPtrEq]
    by_cases a : Frame.privateName ts[i+1]!.text
    · by_cases b : (codes.privateRoots ts[i]!.line).owns ts[i+1]!.text
      · by_cases c : ts[j]!.column = ts[i]!.column <;> simp [a,b,c]
      · simp [a,b]
    · simp [a]
  simp only [Frame.Logical.Static.area,bindingColumn,local_,beq_self_eq_true,↓reduceIte,←col]
  cases Frame.Logical.Static.privateColumn? codes ts i <;> dsimp only [Option.getD] <;> split <;> rfl

/-- The suffix of a binding includes siblings and can be empty. -/
def Extent (codes : Frame.Family.Scope) (ts : Array Token) (i first : Nat) (body : Region) :=
  if Frame.FamilyDirective.operation ts i = "let" then Interval ts (bindingColumn codes ts i first) first body.stop ∧ body.shift = 0
  else Area ts ts[i]!.column first body

theorem area_iff : Frame.Logical.Static.area codes path ts i first = .ok body ↔ Extent codes ts i first body := by
  unfold Extent
  split
  · rename_i local_
    rw [binding_area codes local_]
    have full := extent ts (bindingColumn codes ts i first) first
    constructor
    · intro h; cases h; exact ⟨full,rfl⟩
    · rintro ⟨size,delta⟩
      cases body
      cases size.unique full
      cases delta
      rfl
  · rename_i block
    simp only [Frame.Logical.Static.area,beq_iff_eq,block,↓reduceIte]
    exact region_iff

theorem Extent.bounds (h : Extent codes ts i first body) :
    first ≤ body.stop ∧ (first < body.stop → body.stop < ts.size) := by
  unfold Extent at h
  split at h
  · refine ⟨h.1.bounds.1,fun lt => ?_⟩
    have span := h.1
    generalize body.stop = n at *
    cases span with
    | last _ => omega
    | more _ line tail => exact tail.bounds.2 line.bound
  · obtain ⟨a,b⟩ := h.bounds
    exact ⟨Nat.le_of_lt a,fun _ => b⟩

end ViveProofs.Parser.Layout.Static
