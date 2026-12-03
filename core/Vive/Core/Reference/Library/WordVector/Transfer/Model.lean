-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordVector.Cursor.Buffer
import Vive.Core.Reference.Library.WordVector.Capacity.Model
import Vive.Core.Reference.Library.WordVector.Capacity.Init

/-! Append receives a distinct editable vector and split_off creates
    a fresh receiver. Both validate the transfer and obtain sufficient
    storage before removing the first word from the source. -/
namespace Vive.Core.Reference.Library.WordVector

namespace Transfer
open Adapter

inductive Operation where | append | splitOff
  deriving DecidableEq

def Operation.name : Operation → String | .append => "append" | .splitOff => "split_off"
def Operation.all : List Operation := [.append,.splitOff]

def Operation.argument : Operation → Type
  | .append => {v : Buffer // v.Valid}
  | .splitOff => UInt64

structure Request (q : Operation) where
  source : Buffer
  valid : source.Valid
  arg : q.argument
  policy : RunPolicy
  mem : Memory

def Operation.signature (proc : CheckedProc) (q : Operation) :=
  match q,proc.decl.args.map (fun s => (s.ty,s.live)) with
  | .append,[(.buf .word,true),(.buf .word,true),(.word,false),(.word,false)] => true
  | .splitOff,[(.buf .word,true),(.word,true),(.named _ [],false)] => true
  | _,_ => false

namespace Request
variable {q : Operation}

def index : {q : Operation} → Request q → UInt64 | .append,_ => 0 | .splitOff,r => r.arg
def dest : {q : Operation} → Request q → Buffer | .append,r => r.arg.val | .splitOff,_ => Buffer.empty 0
theorem destValid (r : Request q) : r.dest.Valid := by
  cases q
  · exact r.arg.property
  · exact Buffer.Valid.empty (by decide)

def units (r : Request q) := r.source.len-r.index.toNat
def tail (r : Request q) := r.source.tail r.index.toNat
def kept (r : Request q) := r.source.front r.index.toNat

@[simp] theorem length (r : Request q) : r.tail.length = r.units := Buffer.tail_length ..
theorem fits (r : Request q) : r.units < 2^64 := by
  have h := r.valid.length
  unfold units; omega

def ready (r : Request q) :=
  if q = .append then decide (r.source.len ≠ 0) else decide (r.index.toNat ≤ r.source.len)
theorem within (r : Request q) (h : r.ready) : r.index.toNat ≤ r.source.len := by
  cases q
  · exact Nat.zero_le _
  · exact of_decide_eq_true h

def reserve (r : Request q) : WordVector.Request := ⟨r.dest,r.destValid,r.units.toUInt64,0,r.policy,r.mem⟩
def fresh (r : Request q) := Buffer.empty r.units
def allocate (r : Request q) := Reference.request r.policy r.mem r.units
def acquire (r : Request q) : Capacity.Outcome :=
  if q = .append then Capacity.Operation.reserve.result r.reserve
  else ⟨r.allocate.1,r.fresh,r.allocate.2⟩

theorem available (r : Request q) (h : r.acquire.ok) :
    r.acquire.vec.Valid ∧ r.acquire.vec.items = r.dest.items ∧ r.acquire.vec.len+r.tail.length ≤ r.acquire.vec.cap := by
  cases q
  · have same := Capacity.Operation.reserve.preserves r.reserve
    have spare : Capacity.required r.reserve ≤ r.acquire.vec.cap := Capacity.reserved h
    have items : r.acquire.vec.items = r.dest.items := same.items
    have lower : Capacity.required r.reserve = r.dest.len+r.units := by
      simp [Capacity.required,reserve,UInt64.toNat_ofNat_of_lt' r.fits]
    exact ⟨same.valid,items,by rw [length,show r.acquire.vec.len = r.dest.len from congrArg Array.size items,←lower]; exact spare⟩
  · exact ⟨Buffer.Valid.empty r.fits,rfl,by change 0+r.tail.length ≤ r.units; simp⟩

def moved (r : Request q) := r.acquire.vec.extend r.tail
def ok (r : Request q) := if r.ready then r.acquire.ok else decide (q = .append)
def final (r : Request q) := if r.ready then r.acquire.mem else r.mem
def remainder (r : Request q) := if r.ready && r.acquire.ok then r.kept else r.source
def joined (r : Request q) := if r.ready then if r.acquire.ok then r.moved else r.acquire.vec else r.dest
def returned (r : Request q) := if r.ok then some r.joined else none

def args (r : Request q) :=
  if q = .append then #[some r.dest.owner,some r.source.owner,none,none]
  else #[some r.source.owner,word r.index,none]
def output (r : Request q) :=
  if q = .append then #[some r.joined.owner,some r.remainder.owner,word (if r.ok then 0 else 1),word 0]
  else #[some r.remainder.owner,word r.index,some (Capacity.packed r.returned)]

def spec (r : Request q) : Call := ⟨r.args,r.mem,r.policy,r.units,true,r.output,r.final⟩
end Request

structure Certificate (p : Checked) (proc : CheckedProc) (q : Operation) where
  shape : q.signature proc
  worker : Implementation (Request.spec (q := q)) p proc

end Transfer

end Vive.Core.Reference.Library.WordVector
