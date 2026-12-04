-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Ambient.Region.Route
import ViveProofs.Arithmetic.Ambient.Formula.Frame

/-!
# The declaration behind one iteration's numerical request

A regional expression has one numerical result and a homogeneous
floating input row. The first word carries the accumulator; the
remaining words carry the ordered byte samples. Formal preparation
preserves all representation bits. The reply set equals evaluation
of the declared formula under driver policy, including its effects
on the numerical host state.
-/

namespace ViveProofs.Arithmetic.Ambient.Region

open Vive.IEEE Vive.IEEE.Ambient
open Vive.IEEE.Ambient.Formula (Host Program Context row meaning Input Value)
open Vive.Core.Reference.Ambient.Region (Lane Plan Point ServiceCall)
open Vive.Core.Reference.Ambient.Formula (frame packed)
open ViveProofs.Arithmetic.Ambient.Formula (frame_unique preflight staged row_cons)
variable {d : Plan} (pt : Point d)

def wires := wordBits pt.value :: d.samples pt.x pt.i.toNat

def operands : List Input :=
  .number d.p pt.value :: (d.samples pt.x pt.i.toNat).map (fun x => .number d.p (bits d.p x))

theorem kinds : d.operation.kinds = (wires pt).map (fun _ => InputKind.fp d.p) := by
  have eq : (wires pt).length = 1 + (d.lanes.length + d.captured.length) := by simp [wires,Plan.samples,Nat.one_add]
  simp only [Plan.operation,List.map_const',eq]

theorem input_ports : d.operation.inputs = (wires pt).map (fun _ => Port.fp d.p) := by
  rw [Program.inputs,kinds pt]
  simp [List.map_map,Function.comp_def,Formula.port]

private theorem extract (xs : List UInt64) (p : Precision) :
    Formula.extract IntKind.operand? (xs.map fun _ => InputKind.fp p) xs =
      some (xs.map (fun w => Input.number p (bits p w))) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,Formula.extract,Formula.read,ih]; rfl

theorem prepare_words : Formula.prepare d.operation (wires pt) = some (operands pt) := by
  rw [Formula.prepare,kinds pt,extract]
  simp [wires,operands,bits_word]

private theorem supplied (p : Precision) (xs : List UInt64) (fit : ∀ w ∈ xs, w.toNat < 2^p.width) :
    Supplied (xs.map fun _ => Port.fp p) xs := by
  induction xs with
  | nil => trivial
  | cons x xs ih => exact ⟨fit _ (.head _),ih (fun a ha => fit a (.tail _ ha))⟩

abbrev Bounded (pt : Point d) := ∀ s ∈ d.lanes, (s.word pt.x pt.i.toNat).toNat < 2^d.p.width

theorem accepted (ok : Bounded pt) : Supplied d.operation.inputs (wires pt) := by
  rw [input_ports pt]
  apply supplied
  rintro word used
  rcases List.mem_cons.mp used with rfl|rest
  · rw [wordBits_nat]
    exact pt.value.isLt
  · rcases List.mem_append.mp rest with read|captured
    · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp read
      exact ok _ hs
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp captured
      rw [wordBits_nat]
      exact (bits d.p (pt.x.words i)).isLt

private theorem single (ctx : Context σ) (p : Precision) (term : Expression) :
    row ctx p [term] [.number] st ws last ↔
      ∃ value, (meaning ctx p term).value st (.number value) last ∧ ws = [wordBits value] := by
  rw [row_cons]
  constructor
  · rintro ⟨v,mid,tail,h,kind,⟨rfl,rfl⟩,rfl⟩
    cases v <;> try contradiction
    exact ⟨_,h,rfl⟩
  · rintro ⟨y,h,rfl⟩
    exact ⟨.number y,_,[],h,rfl,⟨rfl,rfl⟩,rfl⟩

abbrev request (pt : Point d) (host : Host σ) :=
  Reduction.operation host d.p d.expression pt.value (d.samples pt.x pt.i.toNat)

theorem replies (ok : Bounded pt) {host : Host σ} : d.operation.Exec host (wires pt) st out last ↔
      ∃ value, request pt host st value last ∧ out = some [wordBits value] := by
  rw [Program.Exec,and_iff_right (accepted pt ok),prepare_words]
  cases out
  · simp [preflight]
  · rw [staged]
    simp only [Option.some.injEq,exists_eq_left']
    exact single _ _ _

variable (code : ServiceCall d p q)

theorem serving (ok : Bounded pt) {host : Host σ} :
    Vive.Core.Reference.Ambient.serve host (.ambient code.op) (frame d.operation (wires pt) none) mem st out last ↔
      ∃ value, request pt host st value last ∧ out = ⟨true,frame d.operation (wires pt) (some [wordBits value]),mem⟩ := by
  rw [Vive.Core.Reference.Ambient.formulas host code.meaning.2]
  constructor
  · rintro ⟨op,xs,r,sel,args,exec,rfl⟩
    cases Option.some.inj (code.meaning.2.symm.trans sel)
    cases frame_unique (accepted pt ok) exec.1 args
    obtain ⟨v,ran,rfl⟩ := (replies pt ok).mp exec
    exact ⟨v,ran,rfl⟩
  · rintro ⟨v,h,rfl⟩
    exact ⟨_,_,_,code.meaning.2,rfl,(replies pt ok).mpr ⟨v,h,rfl⟩,rfl⟩

end ViveProofs.Arithmetic.Ambient.Region
