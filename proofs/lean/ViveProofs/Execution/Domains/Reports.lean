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
  | .integer d,w => Representable d → Encodable d w
  | .boolean,w => w ≤ 1
  | _,_ => True

theorem encoded (h : Denotes t v) (held : (s : Slots)[(i : Nat)]! = some v)
    (read : readInteger s (.reg i) = .ok w) : Encodes t w := by
  cases t <;> try trivial
  case boolean =>
    obtain ⟨word,valid,part⟩ := h.boolean
    rw [←read_carrier part.carrier held read]
    exact valid
  case integer d =>
    intro fit
    obtain ⟨n,ok,part⟩ := h.integer fit
    rw [←read_carrier part.carrier held read]
    simp only [Encodable,IntRep.decode_intWord d.rep n (range_of_contains fit ok),true_and]
    simpa [IntDomain.contains] using ok

def published (d : Proc) := (ports d).zipIdx.filter (·.1.publishes)

def Results (d : Proc) (output : List (String × UInt64)) :=
  Each (fun p word => p.1.name = word.1 ∧ Encodes p.1.ty word.2) (published d) output

theorem Values.outputs (valid : Values (d : Proc).args.toArray slots) (ran : resultValues d slots = .ok out) :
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
  exact encoded (valid i slot (by simpa using hit) value held) held read

theorem Results.source (params : Parameters rs d gs target) (valid : Results target out) : Results d out := by
  simpa only [Results,published,params.formals] using valid

end ViveProofs.Execution.Domains
