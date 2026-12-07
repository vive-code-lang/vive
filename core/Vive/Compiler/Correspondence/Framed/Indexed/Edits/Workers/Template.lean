-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Indexed.Edits.Workers.Input
import Vive.Compiler.Correspondence.Framed.Indexed.Edits.Workers.Branches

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
  mode : Mode
  result : Option Transfer

abbrev Access.src (r : Access) := initial r.base
abbrev Access.key (r : Access) := address r.pos
def Access.hole (r : Access) : Operand := .atom (.vacant r.base r.pos)

theorem Access.vacancy (r : Access) (x : Input) :
    r.hole.value x.env = vacate (r.src.value x.env) (x.env.number r.key).toNat := by
  rw [Access.key,Input.position]
  rfl

def Access.Describes (r : Access) (x : Input) :=
  let q := r.src.value x.env
  let pos := (x.env.number r.key).toNat
  Storage r.mode q ∧ match r.result with
  | none => r.mode.read? q pos = none
  | some t => r.mode.read? q pos = some (t.old.value x.env) ∧ set q pos (t.item.value x.env) = t.next.value x.env

structure Template where
  before : Operand
  after : Operand
  displaced : Operand
  ok : Bool
  accesses : List Access

def Template.leaf (base : Path) := Template.mk (initial base) incoming (initial base) true []

def Template.part (base : Path) (n i : Nat) (child : Template) :=
  Template.mk (product base n i child.before) (product base n i child.after) child.displaced child.ok child.accesses

def Template.miss (base : Path) (pos : Arg) (mode : Mode) :=
  Template.mk (initial base) (initial base) incoming false [⟨base,pos,mode,none⟩]

def Template.cell (base : Path) (pos : Arg) (mode : Mode) (rest : Path) (child : Template) :=
  let holder := initial base
  let next := if child.ok then revised base (.cell pos mode::rest) else holder
  let value := Transfer.mk child.before child.after next
  Template.mk holder next child.displaced child.ok (⟨base,pos,mode,some value⟩::child.accesses)

def template (miss : Option Nat) (base : Path) : Path → Template
  | [] => .leaf base
  | .field width index :: xs => .part base width index (template miss (base++[.field width index]) xs)
  | .cell pos mode :: xs =>
    if miss = some xs.length then .miss base pos mode else .cell base pos mode xs (template miss (base++[.cell pos mode]) xs)

structure Describes (x : Input) (root : Reference.Value) (route : Path) (t : Template) : Prop where
  holder : t.before.value x.env = root
  result : Guarded x.numbers root x.item route t.ok (t.after.value x.env) (t.displaced.value x.env)
  accesses : ∀ a ∈ t.accesses, a.Describes x

variable {x : Input} {root item old : Reference.Value} {qs path base : Path} {child : Template}

private theorem next (get : cell? root j = some item) (write : replace item value xs = some (out,old)) :
    replace root value (j::xs) = some (set root j out,old) := by
  simp [replace,get,write]

private theorem Guarded.step {key : Hop} (get : key.mode.read? root (key.position u) = some item)
    (sub : Guarded u item v path ok out old) :
    Guarded u root v (key::path) ok (set root (key.position u) out) old := by
  refine ⟨by simpa [admitted,get] using sub.1,?_⟩
  cases ok
  · exact ⟨by rw [sub.2.1,unchanged (Mode.resident get)],sub.2.2⟩
  · exact next (Mode.resident get) sub.2

private theorem Describes.part (source : x.read base = some (.record fields)) (get : fields[i]? = some item)
    (sub : Describes x item path child) :
    Describes x (.record fields) (.field fields.length i :: path) (.part base fields.length i child) := by
  have found : cell? (.record fields) i = some item := get
  have same : Reference.Value.record (fields.set i item) = .record fields := unchanged found
  refine ⟨?_,?_,sub.accesses⟩
  · simpa only [Template.part,product_value source,sub.holder] using same
  simp only [Template.part,product_value source]
  exact sub.result.step (key:=.field fields.length i) get

private theorem Describes.cell (source : x.read base = some root) (shape : Storage mode root)
    (get : Mode.read? mode root (x.numbers.value pos).toNat = some item) (sub : Describes x item path child) :
    Describes x root (.cell pos mode :: path) (.cell base pos mode path child) := by
  have step := sub.result.step (key:=.cell pos mode) get
  let array := Template.cell base pos mode path child
  have write : set root (x.numbers.value pos).toNat (child.after.value x.env) = array.after.value x.env := by
    dsimp only [array,Template.cell]
    cases ok : child.ok <;> simp only [Guarded,ok,Bool.false_eq_true,↓reduceIte] at step ⊢
    · exact step.2.1.trans (prior source).symm
    · exact (changed source step.2).symm
  refine ⟨prior source,?_,List.forall_mem_cons.mpr ⟨?_,sub.accesses⟩⟩
  · change Guarded _ _ _ _ child.ok (array.after.value x.env) (child.displaced.value x.env)
    rw [←write]
    exact step
  · simp only [Access.Describes,Access.src,Access.key,prior source,Input.position,sub.holder]
    exact ⟨shape,get,write⟩

private theorem Describes.absent (source : x.read base = some root) (shape : Storage mode root)
    (miss : Mode.read? mode root (x.numbers.value pos).toNat = none) :
    Describes x root (.cell pos mode :: path) (.miss base pos mode) := by
  refine ⟨prior source,⟨?_,prior source,rfl⟩,?_⟩
  · simp [Template.miss,admitted,Hop.mode,Hop.position,miss]
  · simpa [Template.miss,Access.Describes,Access.src,Access.key,prior source,Input.position] using And.intro shape miss

theorem Fits.describes (case_ : Fits x.numbers miss qs root) (source : x.read base = some root) :
    Describes x root qs (template miss base qs) := by
  induction case_ generalizing base with
  | leaf => exact ⟨prior source,by simp [template,Template.leaf,Guarded,admitted,ords,replace,prior source]; rfl,by simp [template,Template.leaf]⟩
  | field get _ ih => exact Describes.part source get (ih (descend source get))
  | @hit mode root pos item rest storage get tail_ ih =>
    have ok : miss ≠ some rest.length := fun eq => Nat.lt_irrefl _ (tail_.shorter _ eq)
    rw [template,if_neg ok]
    exact Describes.cell source storage get (ih (descend source (Mode.resident get)))
  | absent table at_ fail =>
    rw [template,if_pos fail]
    exact Describes.absent source table at_

structure Case where
  keys : Path
  failed : Option Nat

def Case.spec (b : Case) := template b.failed [] b.keys
def Case.Given (b : Case) := {x : Input // Fits x.numbers b.failed b.keys x.storage}
def Case.env (b : Case) (x : b.Given) := x.val.env
abbrev Case.world (b : Case) := Adapter.World.structured b.env

theorem Case.described {b : Case} (x : b.Given) : Describes x.val x.val.storage b.keys b.spec := x.property.describes rfl

def Case.using? (b : Case) (mode : Mode)
    (test : (r : Access) → r.mode = mode → (∀ x : b.Given, r.Describes x.val) → Option α) : Option α :=
  b.spec.accesses.attach.findSome? fun ⟨r,h⟩ =>
    if kind : r.mode = mode then test r kind (fun x => (Case.described x).accesses r h) else none

theorem Access.Describes.present {r : Access} (h : r.Describes x) :
    (r.mode.read? (x.holder r.base) (x.env.number r.key).toNat).isSome = r.result.isSome := by
  have found := h.2
  cases eq : r.result <;> simp only [eq] at found
  · exact congrArg Option.isSome found
  · exact congrArg Option.isSome found.1

end Vive.Compiler.Correspondence.Framed.Indexed.Edits.Workers
