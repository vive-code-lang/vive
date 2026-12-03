-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Program

/-! Pair the operation at each PC with its complete source row. The
    comparison masks destination addresses so it can also be used
    after relocating branches or inserting releases on their edges. -/
namespace ViveProofs.Diagnostics.Sites
open Vive.Core

abbrev Row := Instr × Line

def action (ins : Instr) : Instr := ins.retarget fun _ => 0

def pair (ins : Instr) (line : Line) : Row := (action ins,line)

def view (code : Array Instr) (lines : Array Line) := code.toList.zipWith pair lines.toList

variable {code : Array Instr} {lines : Array Line} {i : Nat}

theorem length (aligned : code.size = lines.size) : (view code lines).length = code.size := by
  simp [view,aligned]

theorem get (hit : code[i]? = some ins) (read_ : lines[i]? = some line) :
    (view code lines)[i]? = some (pair ins line) := by
  simp [view,List.getElem?_zipWith,hit,read_]

theorem locate (saw : (view code lines)[i]? = some item) :
    ∃ ins row, code[i]? = some ins ∧ lines[i]? = some row ∧ pair ins row = item := by
  simp only [view,List.getElem?_zipWith,Array.getElem?_toList] at saw
  split at saw
  · rename_i v w hit row
    exact ⟨v,w,hit,row,Option.some.inj saw⟩
  · contradiction

theorem push (aligned : code.size = lines.size) (ins : Instr) (row : Line) :
    view (code.push ins) (lines.push row) = view code lines ++ [pair ins row] := by
  simp only [view,Array.push,List.concat_eq_append]
  rw [List.zipWith_append (by simpa using aligned)]
  rfl

theorem update (kept : action code[i]! = action ins) : view (code.set! i ins) lines = view code lines := by
  apply List.ext_getElem?
  intro j
  simp only [view,List.getElem?_zipWith,Array.getElem?_toList,Array.set!_eq_setIfInBounds,
    Array.getElem?_setIfInBounds]
  by_cases eq : i = j
  · subst j
    by_cases valid : i < code.size
    · rw [getElem!_pos code i valid] at kept
      cases lines[i]? <;> simp [valid,pair,kept]
    · simp [valid,getElem?_neg code i valid]
  · simp [eq]

theorem get_action {i : Nat} (hit : (view code lines)[i]? = some (pair ins line)) :
    action code[i]! = action ins := by
  obtain ⟨a,b,seen,_,same⟩ := locate hit
  have e := congrArg Prod.fst same
  obtain ⟨inside,rfl⟩ := Array.getElem?_eq_some_iff.mp seen
  rw [getElem!_pos code i inside]
  exact e

abbrev Body := Array Instr × Array Line

def Added (a b : Body) (extra : List Row) :=
  b.1.size = b.2.size ∧ view b.1 b.2 = view a.1 a.2 ++ extra

theorem Added.refl {a : Body} (h : a.1.size = a.2.size) : Added a a [] := ⟨h,by simp⟩

theorem Added.then_ (x : Added a b left) (y : Added b c right) : Added a c (left ++ right) :=
  ⟨y.1,by rw [y.2,x.2,List.append_assoc]⟩

theorem pushed {a : Body} (h : a.1.size = a.2.size) (ins : Instr) (line : Line) :
    Added a (a.1.push ins,a.2.push line) [pair ins line] := ⟨by simp [h],push h ins line⟩

theorem Added.get {i : Nat} (app : Added a b extra) (prior : (view a.1 a.2)[i]? = some item) :
    (view b.1 b.2)[i]? = some item := by
  rw [app.2,List.getElem?_append_left (List.getElem?_eq_some_iff.mp prior).1]
  exact prior

theorem Added.retarget {i : Nat} (app : Added a b extra) (same : action b.1[i]! = action ins) :
    Added a (b.1.set! i ins,b.2) extra := ⟨by simpa using app.1,(update same).trans app.2⟩

theorem collect {α σ : Type} {s : σ} (image : σ → Body) {before : List Row} (span : α → List Row)
    {step : σ → α → σ} (xs : List α) (init : Added base (image s) before)
    (emit : ∀ from_ pre x, Added base (image from_) pre → Added (image from_) (image (step from_ x)) (span x)) :
    Added base (image (xs.foldl step s)) (before ++ xs.flatMap span) := by
  induction xs generalizing s before with
  | nil => simpa using init
  | cons x xs ih =>
    have first := init.then_ (emit _ _ x init)
    simpa using ih first

end ViveProofs.Diagnostics.Sites
