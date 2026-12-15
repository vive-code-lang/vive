-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Objects.Public.Parser

namespace Vive.C.Objects.Public
open Machine (Datum Bases)

structure Pointer where
  region : Nat
  offset : UInt64
  deriving Repr, Inhabited

def Pointer.address (p : Pointer) (base : Bases) := base p.region + p.offset

/-- Source of a worker argument. The pointer and extent are
    separate C parameters, joined when initializing the local.
    Returned scalar cells start vacant in the worker. -/
inductive Binding where
  | number (bits : UInt64)
  | input (location : Pointer) (count : UInt64)
  | result (location : Pointer)
  | words (fields : List UInt64)
  deriving Repr, Inhabited

abbrev Arguments := Array Binding

def Binding.value : Binding → Option Datum
  | .number n => some (.number n)
  | .input p count => some (.descriptor ⟨p.region,p.offset,count⟩)
  | .result _ => none
  | .words fields => some (.array (fields.map Datum.number))

def Binding.pointer : Binding → Pointer
  | .input p _ | .result p => p
  | .number _ | .words _ => default

def Binding.count : Binding → UInt64
  | .input _ n => n
  | .result _ => 1
  | .number _ | .words _ => 0

def worker (args : Arguments) := args.map Binding.value

def Shape.input : Shape → Bool
  | .span .. | .reference .. => true
  | _ => false

def param (ps : List Shape) (i : Nat) := ps[i]?.getD (.number .flag)

def address (args : Arguments) (base : Bases) (i : Nat) := args[i]!.pointer.address base

/-- Only span inputs have a count. Each output points to one object. -/
def amount (ps : List Shape) (args : Arguments) (i : Nat) :=
  (if (param ps i).input then args[i]!.count.toNat else 1) * (param ps i).stride

def firstResult (ps : List Shape) := (ps.takeWhile (!·.output)).length

def addresses (ps : List Shape) (args : Arguments) (base : Bases) : Views.Addresses :=
  ⟨address args base,fun i => (amount ps args i).toUInt64,fun j => address args base (firstResult ps+j)⟩

def destinations (ps : List Shape) : List (Nat × Storage) :=
  ps.zipIdx.filterMap fun (s,i) => match s with
    | .result k => some (i,k)
    | _ => none

theorem destination_iff {ps : List Shape} : (i,k) ∈ destinations ps ↔ ps[i]? = some (.result k) := by
  simp [destinations,List.mem_filterMap,List.mem_zipIdx_iff_getElem?]
  constructor
  · rintro ⟨a,b,hit,sel⟩
    cases a <;> cases sel
    exact hit
  · exact fun hit => ⟨_,_,hit,rfl⟩

end Vive.C.Objects.Public
