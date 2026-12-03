-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.ValueABI.Results
import ViveProofs.ABI.Tuple.Optimization

/-!
# Canonical nominal values at the public C boundary

A successful call delivers the exact encoding of a value of the declared
recursive output shape. The result's active leaves are in range and
all inactive payload words are zero. The same proof applies to a struct
result or ordered stores to the caller's result objects.
-/
namespace ViveProofs.ABI.Tuple
open Vive.C.Scalar
open Vive.Core Reference Reference.Machine
open Vive.Compiler
open Vive.Compiler.ValueABI (Signature Encoding)
open Vive.Compiler.ValueABI.Rendered (Call Link Lowered)
open Renderer.Optimization (Completed)
variable {sig : Signature env fn}

def transport (v : UInt64) : Int := v.toNat

def Canonical (shape : ValueABI.Shape) (style : Bool) (dst : Destinations) (caller : Store) (actual : TupleResult) :=
  ∃ value raw, Encoding shape value raw ∧ Delivered style dst (raw.map transport) caller actual

theorem transport_eq {slots : Slots} {raw : List UInt64} (len : raw.length = k)
    (cells : ∀ (i : Nat) v, raw[i]? = some v → slots[n+i]? = some (some (.word v)))
    (copy : Represents n k ((List.range (n+k)).map fun i => slots[i]!) sent) :
    raw.map transport = sent := by
  apply List.ext_getElem (by simp [len,copy.1])
  intro i hi hr
  have inside : i < raw.length := by simpa using hi
  have bounds : i < k := by simpa [len] using inside
  have original := cells i raw[i] (List.getElem?_eq_getElem inside)
  obtain ⟨room,atSlot⟩ := Array.getElem?_eq_some_iff.mp original
  obtain ⟨v,stored,read⟩ := copy.2 i bounds
  simp [bounds,List.getElem_range,getElem!_pos slots (n+i) room,atSlot] at stored
  simp [hr] at read
  simp [transport,stored,read]

theorem canonical_receipt (proof : ValueABI.Results.OnSuccess source q n shape w)
    (width : q.decl.args.length = n + shape.width)
    (done : Completed source q policy (ValueABI.entryArgs n (n+shape.width) w) m result final)
    (written : Receipt style dst caller n shape.width (.returned true fields store) result) :
    Canonical shape style dst caller (.returned true fields store) := by
  obtain ⟨fuel,out,ran,rfl⟩ := done
  cases out with
  | fault _ => cases written
  | returned ok slots =>
    cases ok
    · cases written
    · rw [width] at written
      obtain ⟨words,matched,transferred⟩ := written
      obtain ⟨v,raw,h,cells⟩ := proof ran
      have e := transport_eq h.size cells matched
      exact ⟨v,raw,h,e ▸ transferred⟩

theorem direct_encoding (c : Call sig graph root style action mode)
    (proof : ValueABI.Results.Returns graph sig c.body.image.proc)
    (objects : Objects c.public_.adapter dst caller)
    (returned : run c w dst caller fuel = .returned true fields store) :
    Canonical sig.output style dst caller (.returned true fields store) := by
  by_cases ranges : DestinationsOK c.public_.adapter dst
  · obtain ⟨_,_,_,ok⟩ := direct_within (policy := {}) (m := {}) (w := w) c objects ranges fuel
    obtain ⟨_,done,receipt⟩ := receipt_reference c.body.origin c.body ok returned
    exact canonical_receipt (proof w) c.body.frame.1 done receipt
  · rw [invalid_destination c ranges] at returned
    cases returned

theorem optimized_encoding {c : Lowered sig graph root style action mode} (link : Link c source)
    (proof : ValueABI.Results.Returns source sig link.proc)
    (objects : Objects c.call.public_.adapter dst caller)
    (returned : run c.call w dst caller fuel = .returned true fields store) :
    Canonical sig.output style dst caller (.returned true fields store) := by
  by_cases ranges : DestinationsOK c.call.public_.adapter dst
  · obtain ⟨_,done,receipt⟩ := c_to_source (policy := {}) (m := {}) link ranges objects returned
    exact canonical_receipt (proof w) link.physical.1 done receipt
  · rw [invalid_destination c.call ranges] at returned
    cases returned

end ViveProofs.ABI.Tuple
