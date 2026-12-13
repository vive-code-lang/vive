-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Execution.Domains.Inputs
import ViveProofs.HostEntry.Results
import ViveProofs.CoreSyntax.Types.Expression

/-! A successful report carries the names and mathematically valid words of its public outputs in declaration order. -/
namespace ViveProofs.Execution.Domains
open Vive.Core Reference Typing
open ViveProofs.Arithmetic (Representable InRange range_of_contains)

open ViveProofs.HostEntry
open KeyLower (ports Port)
open ViveProofs.CoreSyntax.Types (Each each_iff)

def Encodes : Ty → UInt64 → Prop
  | .fp p,w => ∃ bits : Vive.IEEE.Raw p, w = bits.toNat.toUInt64
  | .integer d,w => Representable d.storage → Encodable d.storage w
  | .boolean,w => w ≤ 1
  | .octet,w => Encodable .octet w
  | .word,w => Encodable .word w
  | _,_ => True

private theorem full (d : IntDomain) (fit : d = .full d.rep) (x : Int) (inside : InRange d.rep x) :
    Encodable d (intWord x) := by
  unfold Encodable
  rw [IntRep.decode_intWord _ _ inside]
  exact ⟨rfl,by rw [fit]; exact inside⟩

private theorem encoded_nat (n : UInt64) : intWord n.toNat = n := by
  apply UInt64.toNat_inj.mp
  have := n.toNat_lt
  simp [intWord,UInt64.toNat_ofNat] <;> omega

theorem word (n : UInt64) : Encodable .word n := by
  rw [←encoded_nat n]
  apply full _ rfl
  have := n.toNat_lt
  change 0 ≤ (n.toNat:Int) ∧ (n.toNat:Int) ≤ 2^64-1
  omega

theorem octet (n : UInt8) : Encodable .octet n.toUInt64 := by
  rw [←encoded_nat n.toUInt64]
  apply full _ rfl
  have := n.toNat_lt
  change 0 ≤ (n.toUInt64.toNat:Int) ∧ (n.toUInt64.toNat:Int) ≤ 255
  simp <;> omega

open FrameOccupancy.Composition (Shaped layout)
variable {r : Resources}

private theorem scalar_carrier (carried : ObjectCodec.Carrier v w) (got : (s : Slots)[(i : Nat)]! = some v)
    (read : readScalar s i = .ok n) : w = n := by
  have live : liveAt s i = .ok v := by simp only [liveAt,←CallInventory.value_eq_join,got]
  exact Except.ok.inj ((carried.read live).symm.trans read)

theorem encoded (shape : @Shaped r rs (layout rs t) v) (h : Denotes t v) (held : (s : Slots)[(i : Nat)]! = some v)
    (read : readScalar s i = .ok w) : Encodes t w := by
  cases t <;> try trivial
  case word => exact word _
  case fp p =>
    cases shape
    exact ⟨_, (scalar_carrier .fp held read).symm⟩
  case octet =>
    cases shape with
    | octet =>
      rw [←scalar_carrier .octet held read]
      exact octet _
  case boolean =>
    obtain ⟨word,valid,part⟩ := h.boolean
    rw [←scalar_carrier part.carrier held read]
    exact valid
  case integer d =>
    intro fit
    obtain ⟨n,ok,part⟩ := h.integer fit
    rw [←scalar_carrier part.carrier held read]
    simp only [Encodable,IntRep.decode_intWord d.storage.rep n (range_of_contains fit ok),true_and]
    simpa [IntDomain.contains] using ok

def published (d : Proc) := (ports d).zipIdx.filter (·.1.publishes)

def Results (d : Proc) (output : List (String × UInt64)) (meaning : Ty → UInt64 → Prop := Encodes) :=
  Each (fun p word => p.1.name = word.1 ∧ meaning p.1.ty word.2) (published d) output

theorem Values.outputs (valid : Values rs d.args.toArray slots) (typed : @Typed.Parameters r rs d live slots) (ran : resultValues d slots = .ok out) :
    Results d out := by
  rw [rendered,publish,each_iff] at ran
  apply ran.imp
  rintro ⟨port,i⟩ mem _ reported
  obtain ⟨word,read,done⟩ := Result.bind_ok reported
  cases done
  refine ⟨rfl,?_⟩
  have index := List.mem_zipIdx_iff_getElem?.mp (List.mem_filter.mp mem).1
  rw [ports,List.getElem?_map] at index
  obtain ⟨slot,hit,rfl⟩ := Option.map_eq_some.mp index
  obtain ⟨value,live,_⟩ := Result.bind_ok read
  have held := slot_value live
  exact encoded ((typed _ _ hit).typed _ held) (valid i slot (by simpa using hit) value held).value held read

theorem Results.source (params : Parameters rs d gs target) (valid : Results target out meaning) : Results d out meaning := by
  simpa only [Results,published,params.formals] using valid

end ViveProofs.Execution.Domains
