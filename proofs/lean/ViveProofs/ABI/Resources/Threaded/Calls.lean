-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Resources.Threaded.Run

/-! Undo every descent using the fields the C code saved in the
descriptor. The array index and typed member offset reconstruct
base for the next member and the final free hook. -/
namespace ViveProofs.ABI.Resources.Threaded

open Vive.C.Resources
open Vive.C.Resources.Threaded

private theorem arrived (s : System) (closed : s.program.closed) (target : s.target key = some t)
    (g : Geometry) (parent : Parent) (base : Address) :
    resumed g parent t (incoming g base parent t.site) := by
  cases at_ : t.site with
  | none => simp [resumed,incoming,at_]
  | some j =>
    have code := s.returns closed target at_
    have saved : parent.memory parent.addr = some (parent.resident.pick parent.index) := by simp [Parent.memory]
    have same := resume_site g parent.memory j t.stage.loop.dispatch parent.resident code parent.usable saved (base := parent.base)
    simp [resumed,incoming,at_,same]

private theorem vector (node : Stage) (g : Geometry) (go : Handler) (parents : Parents)
    (token : Return) (v : Payload) (allowed : node.loop.mode.accepts token.route) :
    node.traverse g retire (fun _ => go) parents token v = (node.vector.under go v).map (token,·) := by
  cases v <;> try rfl
  case storage s items =>
    obtain ⟨child,up,i⟩ := token
    have routed := Resident.back g node.loop.mode s child up i 0 allowed
    by_cases ok : s.kind = node.loop.mode.kind
    · cases done : walk (fun x => Plan.follow retire go node.instructions x) s.mask items.toList <;>
        simp [Stage.traverse,Stage.vector,Plan.under,Plan.follow,guard,ok,Storage.dispose,indexed_constant,
          Resident.members _ _ ok,Resident.finished,routed,Storage.retirement,done] <;> rfl
    · simp [Stage.traverse,Stage.vector,Plan.under,Plan.follow,guard,ok]
      rfl

private theorem cell_ (node : Stage) (g : Geometry) (go : Handler) (parents : Parents)
    (token : Return) (v : Payload) (allowed : node.loop.mode.accepts token.route) :
    node.boxed g retire (fun _ => go) parents token v = (node.box.under go v).map (token,·) := by
  cases v <;> try rfl
  case cell ptr item =>
    obtain ⟨child,up,i⟩ := token
    have routed := Resident.back g node.loop.mode ⟨some ptr,1,1,.buffer⟩ child up i 0 allowed
    cases done : node.instructions.follow retire go item <;>
      simp [Stage.boxed,Address.start,Stage.box,Plan.under,Plan.follow,routed,done] <;> rfl

private theorem permits (s : System) (closed : s.program.closed) (target : s.target key = some t)
    (g : Geometry) (ctx : Parent) (root : Address) : t.stage.loop.mode.accepts (incoming g root ctx t.site).route := by
  have ok := s.safe closed target
  cases site : t.site with
  | none => exact t.stage.loop.zero ok
  | some e => exact t.stage.loop.allowed ok (s.returns closed target site)

/-- The state encoded in a child's descriptor survives all of its visits.
    Its free hook gets the original base, and its return carries the link and
    ticket set by the caller before the first visited element. -/
theorem stage (node : Stage) (g : Geometry) (go : Handler) (parents : Parents)
    (token : Return) (v : Payload) (allowed : node.loop.mode.accepts token.route) :
    node.run g retire (fun _ => go) parents token v = (node.plan.under go v).map (token,·) := by
  unfold Stage.run Stage.plan
  split
  · exact cell_ _ _ _ _ _ _ allowed
  · exact vector _ _ _ _ _ _ allowed

/-- At any depth, the serialized native continuation has the same release
    behavior as a recursive call on the source shape. The recovered parent,
    base, index and instruction label agree at every nested return. -/
theorem calls (s : System) (closed : s.program.closed) (typed : s.realizes types)
    (g : Geometry) (locations : Origins) (depth : Nat) :
    call s retire g locations depth = fun _ => handler (s.family types) depth := by
  induction depth with
  | zero => rfl
  | succ n ih =>
    funext parent key v
    cases got : s.target key with
    | none => simp [call,handler,System.family,got]
    | some node =>
      obtain ⟨shape,found,eq⟩ := s.same typed got
      have accepted := arrived s closed got g parent (locations key v)
      have permit := permits s closed got g parent (locations key v)
      cases res : node.stage.plan.under (handler (s.family types) n) v <;>
        simp [call,handler,got,found,eq,ih,stage _ _ _ _ _ _ permit,res,accepted,guard]

end ViveProofs.ABI.Resources.Threaded
