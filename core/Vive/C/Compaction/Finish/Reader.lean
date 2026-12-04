-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Compaction.Worker

/-! Locate the cursor parameter, buffer result and element temporary in
a parsed function. The five blocks implement contiguous close or a loop
that transports each unread cell across a nonempty gap. -/
namespace Vive.C.Compaction.Finish
open Scalar (Place)

structure Plan where
  source : String
  destination : String
  temp : String
  type_ : String
  copy : Bool

namespace Plan

def cursor (p : Plan) := Place.deref (.name p.source)
def output (p : Plan) := Place.deref (.name p.destination)
def element (p : Plan) := Place.name p.temp

def params (p : Plan) : List Objects.Variable :=
  [⟨"vv_compact",p.source,true,false⟩,⟨"vv_buffer",p.destination,true,false⟩]

def locals (p : Plan) : List Objects.Variable := [⟨p.type_,p.temp,false,false⟩]

def close (p : Plan) : Block := ⟨⟨.stop false,p.cursor,p.output⟩,"L4",some "L1"⟩
def next (p : Plan) : Block := ⟨⟨.next p.type_ p.copy,p.cursor,p.element⟩,"L2",some "L3"⟩
def keep (p : Plan) : Block := ⟨⟨.keep p.type_ p.copy,p.cursor,p.element⟩,"L1",none⟩
def exhausted (p : Plan) : Block := ⟨⟨.stop true,p.cursor,p.output⟩,"L4",none⟩

def blocks (p : Plan) : List (String × Instruction) :=
  [("L0",.transfer p.close),("L1",.transfer p.next),("L2",.transfer p.keep),
   ("L3",.transfer p.exhausted),("L4",.ret true)]

end Plan

structure Form (w : Worker) (p : Plan) : Prop where
  params : w.params = p.params
  locals : w.locals = p.locals
  entry : w.entry = "L0"
  body : w.blocks = p.blocks

def certify (w : Worker) (type_ : String) (copy : Bool) :
    Option {p : Plan // Form w p ∧ p.type_ = type_ ∧ p.copy = copy} := do
  let [cur,out] := w.params | none
  let [tmp] := w.locals | none
  let plan := Plan.mk cur.name out.name tmp.name type_ copy
  if h : w.params = plan.params ∧ w.locals = plan.locals ∧ w.entry = "L0" ∧ w.blocks = plan.blocks then
    some ⟨plan,⟨h.1,h.2.1,h.2.2.1,h.2.2.2⟩,rfl,rfl⟩
  else none

end Vive.C.Compaction.Finish
