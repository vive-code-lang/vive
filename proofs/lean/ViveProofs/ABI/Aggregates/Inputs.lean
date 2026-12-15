-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Rendered.Aggregates.Staged
import ViveProofs.ABI.Tuple.Optimization
import ViveProofs.ABI.Mapped.Bodies.Integers
import ViveProofs.Exports.Preflight

namespace ViveProofs.ABI.Aggregates.Inputs
open Vive.Core Native.MappedC Reference
open Vive.C
open Vive.C.Mapped.Body.Public (Input values)
open Vive.Compiler.Rendered.Aggregates.Staged (InputFrame Declared tests scalar accepts)

private def layout : Scalar.CType → FrameOccupancy.Composition.Layout
  | .fixed r => .integer (.full r)
  | _ => .word

private theorem scalar_layout (known : accepts ty mode) :
    ty.isByteView = false ∧ FrameOccupancy.Composition.layout records ty = layout mode := by
  cases mode with
  | boolean => have : ty = .boolean := beq_iff_eq.mp known; subst ty; exact ⟨rfl,rfl⟩
  | wide | uwide => contradiction
  | fixed r =>
    cases hit : ty.intDomain? with
    | none => simp [accepts,hit] at known
    | some d =>
      simp only [accepts,hit,Option.any_some,Bool.and_eq_true,beq_iff_eq] at known
      refine ⟨by cases ty <;> first | rfl | contradiction,?_⟩
      rw [FrameOccupancy.Composition.layout_integer hit]
      simp only [layout,FrameOccupancy.Composition.Layout.integer,known.2]

theorem framed (frame : InputFrame d vs n k) (all : vs.map Scalar.Variable.ty = List.replicate n .u64)
    (bits : Vive.Compiler.ValueABI.Words) :
    FrameOccupancy.Composition.Inputs records d (Vive.Compiler.ValueABI.entryArgs n (n+k) bits) := by
  refine Tuple.framed_inputs frame.1 ?_ _
  intro i v hit
  obtain ⟨role,_,ty⟩ := frame.2 (v,i) (List.mem_zipIdx_iff_getElem?.mpr hit)
  refine ⟨role,fun live => ?_⟩
  have lt : i < n := by simpa [live] using role.symm
  have mode := congrArg (fun ts : List Scalar.CType => ts[i]?) all
  simp [lt] at mode
  obtain ⟨p,at_,eq⟩ := mode
  have same := ty live
  simp [at_,eq] at same
  exact scalar_layout same

def reference : Input → Value
  | .word n => .word n
  | .flag b => .word (if b then 1 else 0)
  | .fixed r bits => integerValue (.full r) (intWord (r.decode bits))

private theorem shaped (x : Input) : FrameOccupancy.Composition.Shaped records (layout x.ty) (reference x) := by
  cases x <;> first | exact .word | exact .integer _ _

private theorem decoded (r : IntRep) (w : UInt64) : Arithmetic.InRange r (r.decode w) := by
  rw [Arithmetic.decode_eq]; exact Arithmetic.represent_range ..

theorem represents (x : Input) :
    Mapped.Bodies.Rep schema space mem (scalar x.ty) (some x.cell) (some (reference x)) := by
  cases x with
  | word => exact .word
  | flag => exact .flag
  | fixed r bits => exact Mapped.Bodies.represented (d := .full r) (decoded r bits)

private theorem fit (x : Input) (ty : x.ty = .fixed r) : Arithmetic.InRange r x.value := by
  cases x <;> cases ty
  · exact Renderer.word_range _
  · exact decoded _ _

def args (n : Nat) (xs : List Input) : Slots :=
  Array.ofFn fun i : Fin (n+1) => if i.val < n then xs[i.val]?.map reference else none

variable {xs : List Input} {vs : List Scalar.Variable} (typed : xs.map Input.ty = vs.map Scalar.Variable.ty)
include typed

theorem input_at {i : Nat} {p : Scalar.Variable} (v : vs[i]? = some p) : ∃ x : Input, xs[i]? = some x ∧ x.ty = p.ty := by
  have eq := congrArg (fun ts : List Scalar.CType => ts[i]?) typed
  simp only [List.getElem?_map,v] at eq
  exact Option.map_eq_some'.mp eq

theorem arguments (frame : InputFrame d vs vs.length 1) :
    FrameOccupancy.Composition.Inputs records d (args vs.length xs) := by
  have known (i : Nat) (v : Slot) (at_ : d.args[i]? = some v) (live : v.live) :
      v.ty.isByteView = false ∧ ∃ x, (args vs.length xs)[i]? = some (some x) ∧
        FrameOccupancy.Composition.Shaped records (FrameOccupancy.Composition.layout records v.ty) x := by
    obtain ⟨role,_,ty⟩ := frame.2 (v,i) (List.mem_zipIdx_iff_getElem?.mpr at_)
    have lt : i < vs.length := by simpa [live] using role.symm
    have marked := ty live
    rw [getElem?_pos vs i lt] at marked
    obtain ⟨x,got,mode⟩ := input_at typed (getElem?_pos vs i lt)
    obtain ⟨plain,same⟩ := scalar_layout (records := records) (show accepts v.ty x.ty by simpa [mode] using marked)
    refine ⟨plain,reference x,?_,same.symm ▸ shaped x⟩
    simp [args,lt,show i < vs.length+1 by omega,got]
  refine ⟨by simp [args,frame.1],?_,?_,?_⟩
  · intro i v at_
    cases live : v.live
    · have role := (frame.2 (v,i) (List.mem_zipIdx_iff_getElem?.mpr at_)).1
      have no : ¬ i < vs.length := by simpa [live] using role.symm
      have inside := (List.getElem?_eq_some_iff.mp at_).1
      rw [frame.1] at inside
      simp [args,inside,no]
    · obtain ⟨_,_,hit,_⟩ := known i v at_ live
      simp [hit]
  · intro i v at_ live view
    rw [(known i v at_ live).1] at view
    cases view
  · intro i v at_ live
    obtain ⟨_,x,hit,shape⟩ := known i v at_ live
    have ⟨inside,eq⟩ := Array.getElem?_eq_some_iff.mp hit
    exact ⟨x,(getElem!_pos _ i inside).trans eq,shape⟩

theorem checked (declared : Declared vs rows) :
    Scalar.admitted (Scalar.lookupInputs vs (values xs)) (tests rows) =
      some (rows.all fun (d,i) => (values xs)[i]?.any d.contains) := by
  apply Exports.interval_checks
  rintro ⟨domain,i⟩ member
  obtain ⟨types,domainOK⟩ := declared _ member
  obtain ⟨p,found,ty⟩ := Option.map_eq_some'.mp types
  obtain ⟨x,got,mode⟩ := input_at typed found
  have value : (values xs)[i]? = some x.value := by simp [values,got]
  exact ⟨x.value,value,fit x (mode.trans ty),domainOK,by simp [Renderer.Eval,Scalar.Expr.eval,found,ty,value]⟩

end ViveProofs.ABI.Aggregates.Inputs
