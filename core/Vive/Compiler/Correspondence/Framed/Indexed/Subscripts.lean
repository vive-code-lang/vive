-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Indexed.Stages
import Vive.Compiler.Correspondence.Framed.Indexed.Code

/-! The original subscripts and final destination of a nested
    lookup, with lexical markers for their individual reads. -/
namespace Vive.Compiler.Correspondence.Framed.Indexed
open Core Reference

structure Subscripts where
  first : Index
  rest : List Index
  dst : Nat
  leaf : Ty
  stop : Nat

def Subscripts.indices (r : Subscripts) := r.first :: r.rest
def Subscripts.phases (r : Subscripts) : Frame.Order.Phases := ⟨r.indices.map Index.phase,r.stop⟩

structure Subscripts.Ordered (x : PathRead) (p : Frame.Order.Program) (q : CheckedProc) (r : Subscripts) : Prop where
  indices : r.indices.map Index.syntax = x.selectors
  coords : ∀ i ∈ r.indices, i.coordinate.Known p.script i.value
  order : r.phases.Valid p
  output : Capture.operand p.script x.output = .ok (.reg r.dst)
  location : Capture.lookup p.script x.ready = .ok r.stop
  value : Views.kind q r.dst = r.leaf
  width : r.dst < q.decl.slots.length

theorem Subscripts.Ordered.syntax (ok : Ordered x p q r) :
    r.indices.map Index.expr = x.path.coordinates ∧ r.indices.map Index.fields = x.path.selectors :=
  Index.written x.written ok.indices

theorem Subscripts.Ordered.prefix {initial slots : Slots} (ok : Ordered x p q r) (at_ : Frame.Order.Projected p q policy initial pc slots log)
    (here : Frame.Order.Within r.phases.start r.stop pc) :
    ∃ trail, Frame.Order.Segment p q policy initial r.phases.start pc slots log trail ∧
      ∀ phase ∈ r.indices.map Index.phase, ∀ k ∈ [phase.first,phase.ready],
        (pc :: trail.map Prod.fst).count k = if k ≤ pc then 1 else 0 := by
  obtain ⟨trail,run,sites⟩ := ok.order.visited at_ here
  exact ⟨trail,run,fun x h k member => sites k ⟨x,h,by simpa using member⟩⟩

def PathRead.positions (x : PathRead) (p : Frame.Order.Program) (q : CheckedProc) :
    Result {r // Subscripts.Ordered x p q r} := do
  let ⟨xs,labels,coords⟩ ← Indexed.resolve p.script x.selectors
  match xs,labels,coords with
  | [],_,_ => throw "missing first subscript"
  | first::rest,h,k =>
    match a : Capture.operand p.script x.output, b : Capture.lookup p.script x.ready with
    | .ok (.reg dst),.ok pc =>
      let r := Subscripts.mk first rest dst (Views.kind q dst) pc
      if order : r.phases.Valid p ∧ dst < q.decl.slots.length then return ⟨r,h,k,order.1,a,b,rfl,order.2⟩
      else throw "subscripts may skip or repeat an evaluation position"
    | _,_ => throw "missing lookup result or final position"

def verifyPaths (belongs : PathRead → Prop) (check : ∀ x, Result (PLift (belongs x))) :
    (xs : List PathRead) → Result (PLift (∀ x ∈ xs, belongs x))
  | [] => .ok ⟨by simp⟩
  | x::xs => do
    let valid ← (check x).mapError fun e => s!"{x.receiver}: {e}"
    let rest ← verifyPaths belongs check xs
    return ⟨List.forall_mem_cons.mpr ⟨valid.down,rest.down⟩⟩

end Vive.Compiler.Correspondence.Framed.Indexed
