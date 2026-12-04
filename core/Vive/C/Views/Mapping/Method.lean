-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Mapping.Kernel
import Vive.C.Views.Mapping.Syntax

/-! Resolve the helper actually invoked by the packed loop. The
    sample and optional capture each have a private word object.
    Pointer arguments can replace the corresponding caller word. -/
namespace Vive.C.Views.Mapping
open Program (Resolver)

def routes (n : Nat) (first second cap : Bool) : List Call.Route :=
  ⟨n+5,first,none⟩ :: (if cap then [⟨n+8,second,none⟩] else [])

structure Method (find : Resolver) (w : Worker) (p : Plan) where
  kernel : Kernel
  first : Bool
  second : Bool
  found : find p.binding.site.symbol = some kernel.callee
  passed : p.binding.site.routes w.vars kernel.worker.params =
    some (routes w.params.length first second p.binding.captured.isSome)

def Method.read (find : Resolver) (w : Worker) (p : Plan) : Option (Method find w p) := do
  if h : (find p.binding.site.symbol).isSome then
    let f := (find p.binding.site.symbol).get h
    let k ← Kernel.read f
    let bindings := p.binding.site.routes w.vars k.val.worker.params
    let x := (bindings.getD [])[0]?.any (·.writes)
    let y := (bindings.getD [])[1]?.any (·.writes)
    if right : bindings = some (routes w.params.length x y p.binding.captured.isSome) then
      return ⟨k,x,y,(Option.some_get h).symm.trans (congrArg some k.property.symm),right⟩
  none

structure Reply where
  ok : Bool
  value : UInt64
  captured : Option UInt64

def returned (writes : Bool) (child : Slots) (i : Nat) (x : UInt64) :=
  if writes then (readWord child i).getD x else x

def exchange (first second : Bool) (x : UInt64) (cap : Option UInt64) (result : Bool × Slots) : Reply :=
  ⟨result.1,returned first result.2 0 x,cap.map (returned second result.2 1)⟩

def Method.apply (f : Method find w p) (x : UInt64) (cap : Option UInt64) : Timed Reply :=
  let run := f.kernel.invoke x cap
  ⟨run.steps,run.result.map (exchange f.first f.second x cap)⟩

end Vive.C.Views.Mapping
