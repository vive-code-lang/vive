-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Conversions.Rules

/-! Unhinted unary and binary readers pass through their
    operands' suggestions. Numeric and equality operations
    add only their own terminal equations and demands. -/
namespace ViveProofs.Inference.Bodies.Conversions
open Vive.Surface Vive.Surface.Elaboration Unification

theorem Issued.capture (h : Issued r q ctx policy v z cs hs phase) (initial : Captures q.store.size ctx) :
    Captures z.store.size (extended ctx r v) := by
  intro σ τ same
  exact Prod.ext (initial σ τ (fun i hi => same i (Nat.lt_of_lt_of_le hi h.move.size))) (r.captures h.bound σ τ same)

theorem Free.single (h : Free heads child a) (last : GeneratesOne op f) :
    Free heads (child >>= op) (Conversions.single a f) := by
  intro q ctx
  let after : Rule (World × Ty) Ty := fun g => f q.path g.2
  apply Describes.follow (after := after) ctx.captures (h q ctx)
  intro v z _ _ read
  have out := last z v read.move.ready read.bound
  rw [read.move.path] at out
  exact out.congr (fun _ _ _ => Iff.rfl)

theorem Free.pair (lhs : Free heads left a) (rhs : Free heads right b) (last : GeneratesTwo op f) :
    Free heads (do let x ← left; let y ← right; op x y) (Conversions.pair a b f) := by
  intro q ctx
  let middle : Policy (World × Ty) Ty := fun g => b q.path g.1
  let tail : Rule ((World × Ty) × Ty) Ty := fun g => f q.path (g.1.2,g.2)
  have before (x z cs hs) (read : Issued variableRead q (world q) (a q.path) x z cs hs) :
      Describes variableRead z (extended (world q) variableRead x) (follow middle tail) ((right >>= op x) z) := by
    have next := rhs z (ctx.after read.move)
    rw [read.move.path,read.move.world] at next
    have mid : Describes variableRead z (extended (world q) variableRead x) middle (right z) :=
      next.congr (fun _ _ _ => Iff.rfl)
    apply Describes.follow (read.capture ctx.captures) mid
    intro y u _ _ part
    have out := last u x y part.move.ready (Nat.lt_of_lt_of_le read.bound part.move.size) part.bound
    rw [part.move.path,read.move.path] at out
    exact out.congr (fun _ _ _ => Iff.rfl)
  have h := (lhs q ctx).bind (next := fun x => right >>= op x) ctx.captures before
  apply h.congr
  intro σ ⟨t,items⟩ ds
  constructor
  · rintro ⟨x,l,r,ps,_,one,⟨y,qs,rs,two,end_,rfl⟩,hi,rfl⟩
    exact ⟨x,y,l,r,ps,qs,rs,one,two,end_,hi,(List.append_assoc ..).symm⟩
  · rintro ⟨x,y,l,r,ps,qs,rs,one,two,end_,hi,rfl⟩
    exact ⟨x,l,r,ps,_,one,⟨y,qs,rs,two,end_,rfl⟩,hi,List.append_assoc ..⟩

theorem Free.compared (op : Predicates.equality t.text) (lhs : Free heads (expression a) l) (rhs : Free heads (expression b) r) :
    Free heads (expression (.binary t a b)) (Conversions.pair l r (Predicates.equalRule t)) := by
  intro q ctx
  obtain ⟨z,run,h,_,same⟩ := Predicates.compared (a := a) (b := b) op ctx.ready
  rw [run]
  have k := lhs.pair rhs (Predicates.paired t) z (ctx.after (erased h))
  rw [same_world h.same,h.same.path] at k
  exact k.enter h same

end ViveProofs.Inference.Bodies.Conversions
