-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.OperandTypes.Members
import Vive.Core.Check.OperandTypes.Planned

/-! Ordered field slots for a partition must still coincide with their
    declarations when the frame grows during body preparation. -/
namespace Vive.Core.Check.Homes
open Typing OperandScope

structure Cell where
  ty : Ty
  home : Option (Nat × Nat)
  brand : Option Vive.Core.IR.FieldIdentity

abbrev cell (s : Slot) : Cell := ⟨s.ty,s.placeHome,s.brand⟩
abbrev Frame := List Cell
abbrev frame (slots : Array Slot) := slots.toList.map cell
abbrev cells (d : Proc) := d.slots.map cell

structure Agrees (rs : List Record) (origin : LayoutSite) (xs : Frame) (g : Env) : Prop where
  records : findDecl? rs Record.name = g.record
  origin : origin = g.caller.layoutSite
  slots : ∀ {i c}, xs[i]? = some c → Typed g i c.1

variable {origin : LayoutSite} {xs ys : Frame} {i : Nat}

theorem Agrees.prefix (h : Agrees rs origin ys g) (a : xs <+: ys) : Agrees rs origin xs g := by
  obtain ⟨tail,rfl⟩ := a
  refine ⟨h.records,h.origin,fun {i c} hit => h.slots (c:=c) ?_⟩
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hit).choose]
  exact hit

def Groups (g : Env) (plan : PlaceOperands.Plan) :=
  ∀ p ∈ plan.products, Members g (g.fields (g.ty p.parent)) p.parent p.fields

theorem Groups.operands (all : Groups g plan) (op_ : PlaceOperands.Planned plan op) : HasOperands g op := by
  obtain ⟨p,mem,pack | unpack⟩ := op_
  · subst op
    exact (all p mem).pack
  · subst op
    exact (all p mem).unpack

theorem Agrees.fresh (h : Agrees rs origin (xs ++ ys) g)
    (root : xs[i]?.map Cell.ty = some (.named n ts))
    (found : findDecl? rs Record.name n = some r)
    (opened : (r.canOpenAt origin && r.cases.isEmpty) = true)
    (fields : ys.map Cell.ty = (r.fieldsAt ts).map Field.ty) :
    Members g (g.fields (g.ty i)) i (List.range' xs.length ys.length) := by
  obtain ⟨c,hit,ty⟩ := Option.map_eq_some.mp root
  have bound := (List.getElem?_eq_some_iff.mp hit).choose
  have parent := (h.prefix (List.prefix_append ..)).slots hit
  have child (j) (hj : j < ys.length) : Typed g (xs.length+j) ys[j].1 := by
    apply h.slots (c:=ys[j])
    simp [List.getElem?_append_right,hj,Nat.add_sub_cancel_left]
  have types : (List.range' xs.length ys.length).map g.ty = ys.map Cell.ty := by
    apply List.ext_getElem (by simp)
    intro j hj hj'
    have ok := child j (by simpa using hj')
    simpa using ok.2
  refine ⟨?_,?_,?_⟩
  · refine List.nodup_cons.mpr ⟨?_,List.nodup_range' ..⟩
    intro mem
    obtain ⟨j,_,eq⟩ := List.mem_range'.mp mem
    omega
  · rw [types,fields,parent.2,ty]
    rw [h.records] at found
    rw [h.origin] at opened
    obtain ⟨allowed,empty⟩ := Bool.and_eq_true_iff.mp opened
    have none_ : r.cases = [] := by simpa using empty
    simp [Env.fields,guard,found,allowed,none_]
  intro j mem
  obtain rfl | rest := List.mem_cons.mp mem
  · exact parent.1
  obtain ⟨k,lt,eq⟩ := List.mem_range'.mp rest
  rw [eq]
  simpa using (child k lt).1

end Vive.Core.Check.Homes
