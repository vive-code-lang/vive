-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Indexed.Edits.Workers.Input

/-! For each possible first refusing subscript, describe the old
    and new value at every declared position. Product components
    are exposed individually for compiler frame partitioning. -/
namespace Vive.Compiler.Correspondence.Framed.Indexed.Edits.Workers
open Core Reference Library
open Adapter (Payload)

structure Transfer where
  old : Operand
  item : Operand
  next : Operand

structure Access where
  base : Path
  pos : Arg
  sparse : Bool
  result : Option Transfer

abbrev Access.src (r : Access) := initial r.base
abbrev Access.key (r : Access) := address r.pos
def Access.hole (r : Access) : Operand := .atom (.vacant r.base r.pos)

def Access.Describes (r : Access) (x : Input) :=
  let q := r.src.value x.env
  let pos := (x.env.number r.key).toNat
  Storage r.sparse q ∧ match r.result with
  | none => cell? q pos = none
  | some t => cell? q pos = some (t.old.value x.env) ∧ set q pos (t.item.value x.env) = t.next.value x.env

structure Template where
  before : Operand
  after : Operand
  displaced : Operand
  ok : Bool
  accesses : List Access

def Template.leaf (base : Path) := Template.mk (initial base) incoming (initial base) true []

def Template.part (base : Path) (n i : Nat) (child : Template) :=
  Template.mk (product base n i child.before) (product base n i child.after) child.displaced child.ok child.accesses

def Template.miss (base : Path) (pos : Arg) (sparse : Bool) :=
  Template.mk (initial base) (initial base) incoming false [⟨base,pos,sparse,none⟩]

def Template.cell (base : Path) (pos : Arg) (sparse : Bool) (rest : Path) (child : Template) :=
  let holder := initial base
  let next := if child.ok then revised base (.cell pos sparse::rest) else holder
  let value := Transfer.mk child.before child.after next
  Template.mk holder next child.displaced child.ok (⟨base,pos,sparse,some value⟩::child.accesses)

def template (miss : Option Nat) (base : Path) : Path → Template
  | [] => .leaf base
  | .field width index :: xs => .part base width index (template miss (base++[.field width index]) xs)
  | .cell pos sparse :: xs =>
    if miss = some xs.length then .miss base pos sparse else .cell base pos sparse xs (template miss (base++[.cell pos sparse]) xs)

def Resulting (v : Reference.Value) (it : Reference.Value) (is : List Nat) (ok : Bool) (next out : Reference.Value) :=
  if ok then replace v it is = some (next,out) else select v is = none ∧ next = v ∧ out = it

theorem Resulting.accepted (h : Resulting v it is ok next out) : ok = (select v is).isSome := by
  cases ok
  · rw [h.1]; rfl
  · rw [(replaced h).1]; rfl

theorem Resulting.others (h : Resulting v it is ok next out) (apart : Disjoint other is) :
    select next other = select v other := by
  cases ok
  · rw [h.2.1]
  · exact siblings h apart

structure Describes (x : Input) (root : Reference.Value) (route : Path) (t : Template) : Prop where
  holder : t.before.value x.env = root
  result : Resulting root x.item (ords x.numbers route) t.ok (t.after.value x.env) (t.displaced.value x.env)
  accesses : ∀ a ∈ t.accesses, a.Describes x

variable {x : Input} {root item old : Reference.Value} {qs path base : Path} {child : Template}

private theorem next (get : cell? root j = some item) (write : replace item value xs = some (out,old)) :
    replace root value (j::xs) = some (set root j out,old) := by
  simp [replace,get,write]

private theorem stop (get : cell? root j = some item) (absent : select item xs = none) :
    select root (j::xs) = none := by simp [select,get,absent]

private theorem Describes.part (source : x.read base = some (.record fields)) (get : fields[i]? = some item)
    (sub : Describes x item path child) :
    Describes x (.record fields) (.field fields.length i :: path) (.part base fields.length i child) := by
  have found : cell? (.record fields) i = some item := get
  have same : Reference.Value.record (fields.set i item) = .record fields := unchanged found
  refine ⟨?_,?_,sub.accesses⟩
  · simpa only [Template.part,product_value source,sub.holder] using same
  have got := sub.result
  simp only [Template.part,product_value source]
  cases ok : child.ok <;> simp only [Resulting,ok,Bool.false_eq_true,↓reduceIte] at got ⊢
  · exact ⟨stop found got.1,by rw [got.2.1,same],got.2.2⟩
  · exact next found got

private theorem Describes.cell (source : x.read base = some root) (shape : Storage sparse root)
    (get : cell? root (x.numbers.value pos).toNat = some item) (sub : Describes x item path child) :
    Describes x root (.cell pos sparse :: path) (.cell base pos sparse path child) := by
  let array := Template.cell base pos sparse path child
  have write : set root (x.numbers.value pos).toNat (child.after.value x.env) = array.after.value x.env := by
    have step := sub.result
    dsimp only [array,Template.cell]
    cases ok : child.ok <;> simp only [Resulting,ok,Bool.false_eq_true,↓reduceIte] at step ⊢
    · rw [step.2.1,unchanged get,prior source]
    · exact (changed (rest:=.cell pos sparse::path) source (next get step)).symm
  refine ⟨prior source,?_,List.forall_mem_cons.mpr ⟨?_,sub.accesses⟩⟩
  · change Resulting _ _ _ child.ok (array.after.value x.env) (child.displaced.value x.env)
    rw [←write]
    have step := sub.result
    cases ok : child.ok <;> simp only [Resulting,ok,Bool.false_eq_true,↓reduceIte] at step ⊢
    · exact ⟨stop get step.1,by rw [step.2.1,unchanged get],step.2.2⟩
    · exact next get step
  · simp only [Access.Describes,Access.src,Access.key,prior source,Input.position,sub.holder]
    exact ⟨shape,get,write⟩

private theorem Describes.absent (source : x.read base = some root) (shape : Storage sparse root)
    (miss : cell? root (x.numbers.value pos).toNat = none) :
    Describes x root (.cell pos sparse :: path) (.miss base pos sparse) := by
  refine ⟨prior source,⟨?_,prior source,rfl⟩,?_⟩
  · simp [select,ords,Hop.position,miss]
  · simpa [Template.miss,Access.Describes,Access.src,Access.key,prior source,Input.position] using And.intro shape miss

theorem Fits.describes (case_ : Fits x.numbers miss qs root) (source : x.read base = some root) :
    Describes x root qs (template miss base qs) := by
  induction case_ generalizing base with
  | leaf => exact ⟨prior source,by simp [template,Template.leaf,Resulting,ords,replace,prior source]; rfl,by simp [template,Template.leaf]⟩
  | field get _ ih => exact Describes.part source get (ih (descend source get))
  | @hit sparse root pos item rest storage get tail_ ih =>
    have ok : miss ≠ some rest.length := fun eq => Nat.lt_irrefl _ (tail_.shorter _ eq)
    rw [template,if_neg ok]
    exact Describes.cell source storage get (ih (descend source get))
  | absent table at_ fail =>
    rw [template,if_pos fail]
    exact Describes.absent source table at_

end Vive.Compiler.Correspondence.Framed.Indexed.Edits.Workers
