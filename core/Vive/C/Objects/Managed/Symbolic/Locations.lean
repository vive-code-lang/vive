-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Objects.Managed.Symbolic.Word
import Vive.C.Service.Body.Objects.Context
import Vive.C.Storage.Observations

namespace Vive.C.Objects.Managed.Symbolic
open Service.Body
open Service.Body.Objects
open Storage (Types Location Data)
open Storage (Ty Value)
open Storage.Word
open Storage (Term Result Context Code evaluate)
open Storage.Observations (ValueAt)

def location (f : Frame) (w : World) : Term → Option Location
  | .name n => do
    let .lvalue l ← Objects.binding f w n | none
    return l
  | .deref (.name n) => do
    let .rvalue (.pointer l) ← Objects.binding f w n | none
    return l
  | _ => none

private theorem named (found : ctx.variable_ w n = some v) :
    evaluate ctx (.name n) (w,t) = some (v,w,t) := by
  simp only [evaluate]
  change (liftM (ctx.variable_ w n) : Code _ _) (w,t) = _
  rw [found]
  rfl

theorem location_read (lookup : location f w src = some l) :
    evaluate (context allow f) src (fill e w,t) = some (.lvalue l,fill e w,t) := by
  unfold location at lookup
  split at lookup
  · obtain ⟨v,found,got⟩ := Option.bind_eq_some.mp lookup
    split at got <;> try contradiction
    cases got
    apply named
    exact found
  · obtain ⟨v,found,got⟩ := Option.bind_eq_some.mp lookup
    split at got <;> try contradiction
    cases got
    simp only [evaluate.eq_6]
    apply Storage.Observations.bind
    · apply Storage.Observations.bind
      · apply named
        exact found
      · rfl
    · rfl
  · contradiction

theorem location_place (lookup : location f w src = some l) :
    Storage.Observations.Read (Code.place (evaluate (context allow f) src)) (fill e w) l := by
  refine ⟨{},?_,Storage.Observations.empty⟩
  apply Storage.Observations.bind (location_read lookup)
  rfl

def originalSlot (f : Frame) (w : World) (src : Term) : Option Nat := do input w (← location f w src)

theorem parameter_read (h : originalSlot f w src = some k) :
    ValueAt (context allow f) (fill e w) src (.word (e k)) := by
  obtain ⟨loc,got,index_⟩ := Option.bind_eq_some.mp h
  obtain ⟨p,rfl,value_⟩ := instance_read (e:=e) (ts:=f.fn.types) index_
  let range_ : Storage.Access := ⟨p.loc.addr.base,0,8,false⟩
  have seen : p.loc.access f.fn.types false = some range_ := by rfl
  refine ⟨⟨[range_],false⟩,?_,by simp [Storage.Observations.Reading,range_]⟩
  apply Storage.Observations.bind (location_read got)
  change (context allow f).read p.loc (fill e w,{}) = _
  simp [Context.read,context,value_,seen]

def copy (f : Frame) (w : World) (dst src : Term) : Option World := do
  let left ← location f w dst
  placeInput w left (← originalSlot f w src)

theorem copied (h : copy f w dst src = some next) :
    ((Storage.Action.assign dst src).run (context allow f)).runOne (fill e w) = some (none,fill e next) := by
  obtain ⟨loc,lhs,rest⟩ := Option.bind_eq_some.mp h
  obtain ⟨k,rhs,put⟩ := Option.bind_eq_some.mp rest
  obtain ⟨p,rfl,written⟩ := instance_write (e:=e) (ts:=f.fn.types) put
  have acc : p.loc.access f.fn.types true = some ⟨p.loc.addr.base,0,8,true⟩ := rfl
  exact Storage.Observations.assign (location_place lhs) (parameter_read rhs) acc written

end Vive.C.Objects.Managed.Symbolic
