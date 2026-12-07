-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.CallLocations
import Vive.Compiler.Correspondence.Framed.Phrases

/-! A physical call in a logical procedure can specify expressions
    for its byte windows. Keep the expressions, their evaluation
    points and the supplied frame positions after forwarding. -/
namespace Vive.Compiler.Correspondence.Framed.Windows
open Surface.Frame (CallOperand)

/-- Retain the written coordinates alongside the checked byte products,
    which are needed only for a packed sequence wider than one byte. -/
structure Cut where
  start : Coordinate
  count : Coordinate
  bytes? : Option (Coordinate × Coordinate)

def Cut.extent (cut : Cut) := cut.bytes?.getD (cut.start,cut.count)

def Cut.grant (cut : Cut) (indices : List Coordinate) : Grant :=
  {indices,bounds? := some (cut.start,cut.count),bytes? := cut.bytes?}

inductive Row where
  | place (name : String)
  | window (parent : String) (cut : Cut)

def Row.syntax : Row → CallOperand
  | .place name => .place name
  | .window parent cut => .window parent cut.start.expr cut.count.expr

def key : CallOperand → String
  | .place name => name
  | .window .. | .resident .. => ""

def Row.text : Row → String
  | .place name => name
  | .window parent cut => parent ++ "[" ++ cut.extent.1.saved ++ "," ++ cut.extent.2.saved ++ "]"

structure Rows where
  written : List CallOperand
  formals : List String
  actual : List Row
  forwarded : Forward key written (formals.map CallOperand.place) (actual.map Row.syntax)

abbrev Written := String × Surface.Expr × Surface.Expr

def written? : CallOperand → Option Written
  | .window name start count => some (name,start,count)
  | .place _ | .resident .. => none

structure View where
  position : Nat
  parent : String
  cut : Cut

def View.start (v : View) := v.cut.extent.1

def View.count (v : View) := v.cut.extent.2

def View.written (v : View) : Written := (v.parent,v.cut.start.expr,v.cut.count.expr)

def positions (i : Nat) : List Row → List View
  | [] => []
  | .place _ :: xs => positions (i+1) xs
  | .window parent cut :: xs => ⟨i,parent,cut⟩ :: positions (i+1) xs

def Rows.views (r : Rows) := positions 0 r.actual

private theorem positioned (i : Nat) (xs : List Row) :
    (positions i xs).map View.written = (xs.map Row.syntax).filterMap written? := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [positions,ih,Row.syntax,written?,View.written]

private theorem forwarded_views (h : Forward key written formal actual) (plain : formal.filterMap written? = []) :
    actual.filterMap written? = written.filterMap written? := by
  cases h with
  | explicit => rfl
  | @range mark before after l middle r marker _ _ _ _ =>
    have skip : written? mark = none := by
      cases mark with
      | place | resident => rfl
      | window => exact ((by decide : "" ≠ "..") marker).elim
    have empty : middle.filterMap written? = [] := by
      rw [List.filterMap_append,List.filterMap_append] at plain
      exact (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp plain).1).2
    simp [skip,empty]

/-- Forwarding inserts names. The caller's explicit windows are
    exactly the original expression pairs in their written order. -/
theorem Rows.original (r : Rows) : r.views.map View.written = r.written.filterMap written? := by
  rw [views,positioned]
  apply forwarded_views r.forwarded
  induction r.formals with
  | nil => rfl
  | cons _ _ ih => simp [written?,ih]

private theorem positions_at {xs : List Row} {v : View} (mem : v ∈ positions i xs) :
    ∃ (offset : Nat), xs[offset]? = some (.window v.parent v.cut) ∧ v.position = i+offset := by
  induction xs generalizing i with
  | nil => contradiction
  | cons x xs ih =>
    have tail_ (h : v ∈ positions (i+1) xs) :
        ∃ (offset : Nat), (x::xs)[offset]? = some (.window v.parent v.cut) ∧ v.position = i+offset := by
      obtain ⟨k,hit,eq⟩ := ih h
      exact ⟨k+1,hit,by omega⟩
    cases x with
    | place => exact tail_ mem
    | window p cut =>
      rcases List.mem_cons.mp mem with rfl|h
      · exact ⟨0,rfl,rfl⟩
      · exact tail_ h

theorem Rows.position {r : Rows} (member : v ∈ r.views) :
    r.actual[v.position]? = some (.window v.parent v.cut) := by
  obtain ⟨i,at_,eq⟩ := positions_at member
  rwa [eq,Nat.zero_add]

structure Plan where
  operation : Framed.Operation
  target : String
  names : Names
  args : Rows
  origin : operation.windows? = some args.written
  first : String
  last : String

def Plan.call (plan : Plan) (s : Frame.Script) := Invocation.between s plan.first plan.last

theorem Plan.form {plan : Plan} (h : plan.call s = .ok inv) : s.forms[inv.pc]? = some inv.form :=
  Invocation.between_form h

end Vive.Compiler.Correspondence.Framed.Windows
