-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Callback.Lines.Syntax
import Vive.C.Callback.Dialogue
import Vive.C.Views.Memory

/-! Run the parsed provider as a C loop with unsigned size_t indices. A byte is read at the current cursor. An issued range is passed to the actual trampoline. Notice that pointer addition is performed even for a zero-length line. The next iteration reads the subsequent byte only on success. -/
namespace Vive.C.Callback.Lines

open Views (Location Descriptor Heap)
abbrev Pointer := Option Location

def operand (d : Descriptor) : Data Pointer := .view d.data d.len.toNat

inductive Choice where
  | finish
  | skip
  | submit (args : List (Raw Pointer))
  deriving DecidableEq, Repr

def Loop.pick (l : Loop) (heap : Heap) (d : Descriptor) (start pos : UInt64) : Option Choice := do
  if pos ≥ d.len then return .finish
  let b ← d.load? heap pos
  if b != l.delimiter && pos+l.lastOffset != d.len then return .skip
  let n := pos-start + if b != l.separator then 1 else 0
  let ptr ← d.at? start
  return .submit [.value (some ptr),.extent n.toNat]

def finish (a : Adapter) (old : Slot) (sum : UInt64) (ctx : σ) (flag tag : Bool) : Option (Journal Pointer σ) := do
  return ⟨[],ctx,← a.finish flag tag (some sum) old⟩

/-- The C provider checks its sentinel on refusal. A successful
    invocation accumulates the output as an unsigned word. -/
def submit (a : Adapter) (m : Machine Pointer σ) (old : Slot) (marker : UInt64)
    (raw : List (Raw Pointer)) (sum : UInt64) (ctx : σ) (flag : Bool)
    (next : UInt64 → σ → Bool → Option (Journal Pointer σ)) : Option (Journal Pointer σ) :=
  a.callback.enter m raw (some marker) ctx flag fun out state => do
    if out.tag then next (sum+(←out.slot)) state out.flag
    else
      guard (out.slot == some marker)
      finish a old sum state out.flag false

def Loop.walk (l : Loop) (a : Adapter) (m : Machine Pointer σ) (heap : Heap) (d : Descriptor) (old : Slot) :
    Nat → UInt64 → UInt64 → UInt64 → σ → Bool → Option (Journal Pointer σ)
  | 0,_,_,_,_,_ => none
  | fuel+1,start,pos,sum,ctx,flag => do
    match ← l.pick heap d start pos with
    | .finish => finish a old sum ctx flag true
    | .skip => l.walk a m heap d old fuel start (pos+1) sum ctx flag
    | .submit raw =>
      submit a m old l.sentinel raw sum ctx flag (l.walk a m heap d old fuel (pos+l.advance) (pos+1))

/-- Original bytes are stable during this synchronous call. Each
    issued range is a shared loan into the same array object. -/
def call (text : String) (a : Adapter) (m : Machine Pointer σ) (heap : Heap) (ctx : σ)
    (args : List (Data Pointer)) (old : Slot) : Option (Journal Pointer σ) := do
  let [.value data,.extent n] ← a.send args | none
  let l ← parse text a.symbol
  let d := Descriptor.mk data n.toUInt64
  l.walk a m heap d old (n+1) l.first l.cursor l.total ctx false

def invoke (text : String) (unit : TranslationUnit) (name : String) (m : Machine Pointer σ) (heap : Heap)
    (ctx : σ) (d : Descriptor) (old : Slot) : Option (Journal Pointer σ) := do
  call text (← resolve unit name) m heap ctx [operand d] old

end Vive.C.Callback.Lines
