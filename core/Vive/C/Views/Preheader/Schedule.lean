-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Preheader.Model
import Vive.Core.Optimize.Loops.Iteration

/-! Recover the signed trip and access expressions carried by a
    parsed preheader. Both count spellings have the same schedule
    when they describe a strict ascending unit loop. -/
namespace Vive.C.Views.Preheader

open Scalar.Ordered (Count CountParams)

def signed (neg : Bool) (n : UInt64) : Int := if neg then -(n.toNat : Int) else n.toNat

def trip (p : CountParams) : Core.Loops.Trip :=
  {test := 0, counter := 0, step := signed p.down p.step, phase := signed p.negativePhase p.phase,
   limit := .lit 0, relation := p.relation, body := 0, exit := 0, postTest := p.post, kind := .upper}

def Span.range (s : Span) : Core.Loops.Span :=
  ⟨0,0,s.width.toNat,.lit 0,signed s.subtractBase s.scale,signed s.subtractOffset s.offset,signed s.down s.step⟩

structure Schedule where
  start : Scalar.Expr
  limit : Scalar.Expr
  params : CountParams

def schedule : Count → Schedule
  | .inline hi lo => ⟨lo,hi,.forward false 1⟩
  | .runtime a b p => ⟨a,b,p⟩

end Vive.C.Views.Preheader
