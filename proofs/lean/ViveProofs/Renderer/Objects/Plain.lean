-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Machine.Object
import ViveProofs.Renderer.Words.Algebra

namespace ViveProofs.Renderer.Objects
open Vive Core Reference Native ObjectC.Machine
open C.Objects.Machine (Block)
variable {ctx : Scope} {c : Cells} {s : Slots} {m : Memory} {n : UInt64}

theorem assigned (h : Match ctx base m s c) (dst : ctx.address i = some p)
    (val : ObjectC.Machine.Eval ctx c x ty n.toNat) :
    Follows ctx base m c (some i) ⟨true,s.set! i (some (.word n)),m⟩ y z
      ((Block.assign p x y).eval ctx.vars c m.regions base) := by
  refine ⟨_,?_,h.assigned dst n,id,.set trivial⟩
  unfold ObjectC.Machine.Eval at val
  simp [Block.eval,val,h.put dst n]

theorem branch (h : Match ctx base m s c) (eq : ctx.comparison f a d = some v)
    (ran : runOp policy s m (.cmp f a d) = .ok out) :
    Follows ctx base m c none out yes no ((Block.branch v yes no).eval ctx.vars c m.regions base) := by
  obtain ⟨_,left,more⟩ := Option.bind_eq_some.mp eq
  obtain ⟨_,right,end_⟩ := Option.bind_eq_some.mp more
  cases end_
  obtain ⟨x,read,rest⟩ := Result.bind_ok ran
  obtain ⟨z,rhs,choose⟩ := Result.bind_ok rest
  cases choose
  have term := Words.cmp f (h.arg read left) (h.arg rhs right)
  refine ⟨c,?_,h,id,.same⟩
  unfold Renderer.Test at term
  simp only [Block.eval,C.Objects.Machine.test,term,Option.map_some']
  cases f.eval x z <;> rfl

private theorem jump (h : Match ctx base m s c) (target : moves ctx label (.step op y z))
    (ran : runOp policy s m op = .ok out) :
    Follows ctx base m c (writesSlot op) out (C.label y) (C.label z) ((Block.jump label).eval ctx.vars c m.regions base) := by
  cases op <;> try contradiction
  case drop i =>
    obtain ⟨v,live,finish⟩ := Result.bind_ok ran
    cases finish
    obtain ⟨bound,rfl⟩ := target
    rw [h.release bound live]
    exact ⟨_,rfl,h.clear i,id,.same⟩
  case clear i => cases ran; cases target; exact ⟨_,rfl,h.clear i,id,.same⟩
  case endLoans loans => cases ran; cases target; exact ⟨_,rfl,h.retire loans,id,.same⟩

theorem plainStep (h : Match ctx base m s c) (ref : plain ctx (.step op y z) b)
    (ran : runOp policy s m op = .ok out) :
    Follows ctx base m c (writesSlot op) out (C.label y) (C.label z) (b.eval ctx.vars c m.regions base) := by
  cases b <;> try contradiction
  case ret | byte | packed | fragment | object => cases op <;> contradiction
  case jump => exact jump h (by cases op <;> exact ref) ran
  case assign =>
    cases op <;> try contradiction
    obtain ⟨dst,read,rfl⟩ := ref
    obtain ⟨n,len,done⟩ := Result.bind_ok ran
    cases done
    exact assigned h dst (h.length len read)
  case branch =>
    cases op <;> try contradiction
    obtain ⟨test,rfl,rfl⟩ := ref
    exact branch h test ran

end ViveProofs.Renderer.Objects
