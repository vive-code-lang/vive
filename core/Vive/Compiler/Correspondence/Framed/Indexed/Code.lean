-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Indexed.Path
import Vive.Compiler.Correspondence.Homes
import Vive.Core.Typing.Operands

/-! A contiguous sequence of checked projections ending in the one
    written endpoint. Each projection preserves the replacement and
    all indices still needed by the next selection. -/
namespace Vive.Compiler.Correspondence.Framed.Indexed.Views
open Core
open ObjectShape (Projection)

def Part.arg (x : Part Arg) := x.index?.getD (.lit 0)

abbrev Fresh (xs : List (Part Arg)) (slot : Nat) := ∀ x ∈ xs, x.arg ≠ .reg slot

def Same (q : CheckedProc) (pc : Nat) (actual expected : Arg) :=
  Frame.Homes.sameWord (Frame.Homes.known q pc) actual expected = true

def same (homes : Frame.Homes.Reader q) (pc : Nat) (x y : Arg) : Decidable (Same q pc x y) := by
  unfold Same Frame.Homes.sameWord
  rw [←homes.property]
  infer_instance

def kind (q : CheckedProc) (i : Nat) := (Check.slotAt q.decl i).ty

inductive Code (rs : List Record) (q : CheckedProc) (rhs : Nat) (leaf : Ty) (target : ObjectShape) :
    Ty → ObjectShape → List (Part Arg) → Nat → Nat → Arg → Prop
  | write (op : q.code[pc]? = some (.step (.object (.write src actual value target)) yes no)) (same : Same q pc actual i)
      (item : Same q pc (.reg value) (.reg rhs)) (layout : kind q value = kind q rhs) :
      Code rs q rhs leaf target leaf target [] pc src i
  | project (op : q.code[pc]? = some (.step (.object (.project dst src actual pr)) yes no))
      (same : Same q pc actual i)
      (route : Resolved part rs ty child pr s ordinals)
      (fresh : rhs ≠ dst ∧ Fresh (part::parts) dst) (bound : dst < q.decl.slots.length)
      (next : Code rs q rhs leaf target child s parts yes dst part.arg) :
      Code rs q rhs leaf target ty pr.parent (part::parts) pc src i

def element? (q : CheckedProc) (i : Nat) := match kind q i with
  | .view true elem => some elem
  | _ => none

def checkCode (rs : List Record) (q : CheckedProc) (homes : Frame.Homes.Reader q) (rhs : Nat) (leaf : Ty) (target : ObjectShape)
    (ty : Ty) (shape : ObjectShape) (pc src : Nat) (idx : Arg) (xs : List (Part Arg)) :
    Result (PLift (Code rs q rhs leaf target ty shape xs pc src idx)) :=
  letI := same homes pc
  match xs with
  | [] =>
    match h : q.code[pc]? with
    | some (.step (.object (.write origin i value fmt)) ..) =>
      if ok : ty = leaf ∧ shape = target ∧ origin = src ∧ Same q pc i idx ∧ Same q pc (.reg value) (.reg rhs) ∧ kind q value = kind q rhs ∧ fmt = target then
        .ok ⟨by
          obtain ⟨rfl,rfl,rfl,agree,item,shape_,rfl⟩ := ok
          exact .write h agree item shape_⟩
      else .error s!"different endpoint at {pc}"
    | _ => .error s!"missing view store at {pc}"
  | part::rest =>
    match h : q.code[pc]? with
    | some (.step (.object (.project dst origin i pr)) yes _) => do
      let some child := element? q dst | throw s!"missing projected view at {pc}"
      let projected ← checkFields part rs ty child pr
      if inputs : origin = src ∧ Same q pc i idx ∧ pr.parent = shape then
        if fresh : (rhs ≠ dst ∧ Fresh (part::rest) dst) ∧ dst < q.decl.slots.length then
          match made : ObjectShape.ofType rs child with
          | .error e => throw e
          | .ok s =>
            let sub ← checkCode rs q homes rhs leaf target child s yes dst part.arg rest
            return ⟨by
              obtain ⟨_,_,declared⟩ := projected.down.resolved
              have layout := declared.resolution.destination
              cases Except.ok.inj (layout.symm.trans made)
              obtain ⟨rfl,agree,rfl⟩ := inputs
              exact .project h agree declared fresh.1 fresh.2 sub.down⟩
        else throw s!"view selection can alter its inputs at {pc}"
      else throw s!"different indexed row at {pc}"
    | _ => .error s!"missing projection at {pc}"

end Vive.Compiler.Correspondence.Framed.Indexed.Views
