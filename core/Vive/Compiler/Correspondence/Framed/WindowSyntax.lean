-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.CallLocations
import Vive.Compiler.Correspondence.Framed.Phrases

/-! A physical call in a logical procedure can specify expressions
    for its byte windows. Keep the expressions, their evaluation
    points and the supplied frame positions after forwarding. -/
namespace Vive.Compiler.Correspondence.Framed.Windows
open Surface.Frame (CallOperand)

structure Coordinate where
  expr : Surface.Expr
  scope : PlaceScope
  value : String
  saved : String
  first : String
  ready : String
  copied : String

inductive Row where
  | place (name : String)
  | window (parent : String) (start count : Coordinate)

def Row.syntax : Row → CallOperand
  | .place name => .place name
  | .window parent start count => .window parent start.expr count.expr

def key : CallOperand → String
  | .place name => name
  | .window .. => ""

def Row.text : Row → String
  | .place name => name
  | .window parent start count => parent ++ "[" ++ start.saved ++ "," ++ count.saved ++ "]"

structure Rows where
  written : List CallOperand
  formals : List String
  actual : List Row
  forwarded : Forward key written (formals.map CallOperand.place) (actual.map Row.syntax)

abbrev Written := String × Surface.Expr × Surface.Expr

def written? : CallOperand → Option Written
  | .window name start count => some (name,start,count)
  | .place _ => none

structure View where
  position : Nat
  parent : String
  start : Coordinate
  count : Coordinate

def View.written (v : View) : Written := (v.parent,v.start.expr,v.count.expr)

def positions (i : Nat) : List Row → List View
  | [] => []
  | .place _ :: xs => positions (i+1) xs
  | .window parent start count :: xs => ⟨i,parent,start,count⟩ :: positions (i+1) xs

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
      | place => rfl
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
    ∃ (offset : Nat), xs[offset]? = some (.window v.parent v.start v.count) ∧ v.position = i+offset := by
  induction xs generalizing i with
  | nil => contradiction
  | cons x xs ih =>
    have tail_ (h : v ∈ positions (i+1) xs) :
        ∃ (offset : Nat), (x::xs)[offset]? = some (.window v.parent v.start v.count) ∧ v.position = i+offset := by
      obtain ⟨k,hit,eq⟩ := ih h
      exact ⟨k+1,hit,by omega⟩
    cases x with
    | place => exact tail_ mem
    | window p a b =>
      rcases List.mem_cons.mp mem with rfl|h
      · exact ⟨0,rfl,rfl⟩
      · exact tail_ h

theorem Rows.position {r : Rows} (member : v ∈ r.views) :
    r.actual[v.position]? = some (.window v.parent v.start v.count) := by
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
