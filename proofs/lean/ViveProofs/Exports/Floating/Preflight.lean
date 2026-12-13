-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Exports.Floating.Arguments
import ViveProofs.Exports.Preflight
import ViveProofs.Renderer.Floating.Group.Routes

/-! Mixed wrappers use the scalar range tests at their original
    positions. Decode each payload independently of the C object
    used by the wrapper, including negative narrow integers. -/

namespace ViveProofs.Exports.Floating

open Vive.Core Native Reference
open Native.FloatingC.Export (Public intervals parameters)
open Vive.C.Scalar (Adapter Variable CType Expr admitted)
open Renderer.Floating.Flow (encodable physical_fits physical_bits)
open Arithmetic (InRange)

variable {c : Public p name u links} {xs : List Datum} {i : Nat}

theorem input_at (h : Payloads (parameters c.image.proc.decl c.arity) xs)
    (hit : (parameters c.image.proc.decl c.arity)[i]? = some ty) :
    ∃ (v : Variable) (x : Datum), c.adapter.call.inputs[i]? = some v ∧ xs[i]? = some x ∧
      Native.FloatingC.Flow.storage ty = some v.ty ∧ (x.encoded v.ty).ty = v.ty := by
  have kinds := congrArg (fun ts : List Ty => ts[i]?) h.kinds
  simp only [List.getElem?_map,hit,Option.map_some] at kinds
  obtain ⟨x,read,kind⟩ := Option.map_eq_some.mp kinds
  have pos : i < c.arity := by
    have bound := (List.getElem?_eq_some_iff.mp hit).1
    simp only [parameters,List.length_map,List.length_take] at bound
    omega
  have slot := hit
  simp only [parameters,List.getElem?_map,List.getElem?_take,pos,↓reduceIte] at slot
  obtain ⟨a,one,eq⟩ := Option.map_eq_some.mp slot
  have ix : i < c.adapter.call.inputs.length := pos
  obtain ⟨ptr,same⟩ := parameter c ix
  have declared := Renderer.Floating.Group.declared (getElem?_pos c.image.root.worker.params i ptr) one
  rw [eq,same] at declared
  refine ⟨_,x,getElem?_pos c.adapter.call.inputs i ix,read,declared,?_⟩
  have shape := x.shaped (rs := p.records)
  rw [kind,payload_layout] at shape
  obtain ⟨n,rep,fits⟩ := encodable shape declared
  rw [x.rep] at rep
  cases Option.some.inj rep
  apply fits
  intro w val
  apply h.canonical i ty w hit
  rwa [Datum.value_inj x (.word w) val] at read

theorem integer_at (h : Payloads (parameters c.image.proc.decl c.arity) xs)
    (hit : (parameters c.image.proc.decl c.arity)[i]? = some ty) (domain : ty.intDomain? = some d) :
    ∃ (v : Variable) (x : Datum) (n : Int), c.adapter.call.inputs[i]? = some v ∧ v.ty = .fixed d.rep ∧ xs[i]? = some x ∧
      (actuals c.adapter.call.inputs xs)[i]? = some n ∧ InRange d.rep n ∧
        d.rep.decode (intWord x.bits) = n := by
  obtain ⟨v,x,at_,read,declared,fits⟩ := input_at h hit
  have type_ : v.ty = .fixed d.rep := by
    cases ty <;> try contradiction
    all_goals cases domain; exact (Option.some.inj declared).symm
  have bound := physical_fits (t := v.ty) x.rep
  change (x.encoded v.ty).ty.Fits (x.encoded v.ty).val at bound
  rw [fits,type_] at bound
  have held : InRange d.rep (x.encoded v.ty).val := by rw [type_]; exact bound
  refine ⟨v,x,_,at_,type_,read,?_,held,?_⟩
  · simp [actuals,List.getElem?_zipWith,at_,read]
  · have bits := physical_bits v.ty x.value ⟨x.carrier,x.bits⟩
    change intWord (x.encoded v.ty).val = intWord x.bits at bits
    rw [←bits,Arithmetic.decode_exact _ _ held]

theorem range_test (h : Payloads (parameters c.image.proc.decl c.arity) xs) :
    admitted (c.adapter.call.lookup (actuals c.adapter.call.inputs xs)) c.adapter.call.checks =
      some (within (parameters c.image.proc.decl c.arity) xs) := by
  rw [c.checks.2,interval_checks _ (actuals c.adapter.call.inputs xs)]
  · unfold within
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true]
    apply forall_congr'
    rintro ⟨d,i⟩
    apply imp_congr_right
    intro hit
    obtain ⟨t,ty,rfl⟩ := interval_at hit
    obtain ⟨_,_,_,_,_,read,value,_,decoded⟩ := integer_at h ty rfl
    simp [read,value,decoded]
  · rintro ⟨d,i⟩ hit
    obtain ⟨t,ty,rfl⟩ := interval_at hit
    obtain ⟨v,_,n,at_,type_,_,value,fit,_⟩ := integer_at h ty rfl
    refine ⟨n,value,fit,c.checks.1 _ hit,?_⟩
    simp [Renderer.Eval,Expr.eval,Adapter.lookup,at_,type_,value]

theorem range_pass (h : Accepted c.image.proc.decl c.arity xs) :
    admitted (c.adapter.call.lookup (actuals c.adapter.call.inputs xs)) c.adapter.call.checks = some true := by
  rw [range_test h.toPayloads,h.allowed]

end ViveProofs.Exports.Floating
