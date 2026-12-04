-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Implements
import Vive.Compiler.Correspondence.Lexical.Transitions

/-! Relate a range's setup, comparison and advance to the worker.
    The backedge restores the captured endpoint and the incremented
    index. Leaving the loop removes its three local bindings. -/
namespace Vive.Compiler.Correspondence.Lexical
namespace Count
open Core.IR

structure Places where
  index : Arg
  limit : Arg
  test : Nat
  advance : Option Nat

private def indexDomain (endpoint : Domain) (inside : Bool) : Domain :=
  ⟨0, if inside then (endpoint.hi.toNat-1).toUInt64 else max 1 endpoint.hi, false⟩

def Places.layout (p : Places) (name : String) (d : Domain) (inside : Bool) (outer : Layout) : Layout :=
  let i := Home.mk [p.index] (indexDomain d inside)
  (.named name,i)::(.cursor,i)::(.limit,⟨[p.limit],d⟩)::outer

def entered (n : String) (bound : Scalar) (out : Edges) : Reify (setup n bound) out.resolve :=
  Reify.scalar bound (f := fun vars w => captured n [0] vars (Packet.atom w)) (fun _ => rfl) fun vars _ w =>
    .ok ⟨out.resolve (captured n [.lit 0] vars (Packet.atom w)),fun v _ => by
      cases w with
      | none => rfl
      | some w =>
        simp only [captured,optional,Packet.atom_some,Option.map_some,Edges.resolve,Sum.elim_inl,Destination.eval]; rfl⟩

def advanced (n : String) (out : Edges) : Reify (advance n) out.resolve :=
  Reify.scalar increment (f := fun vars i => move n vars (Packet.atom i)) (fun _ => rfl) fun vars _ i =>
    .ok ⟨out.resolve (move n vars (Packet.atom i)),fun v _ => by
      cases i with
      | none => rfl
      | some w =>
        simp only [move,optional,Packet.atom_some,Option.map_some,Edges.resolve,Sum.elim_inl,Destination.eval,Scope.eval,Scope.assign_map]; rfl⟩

def latch (w : Worker) (known : Knowledge w.proc) (name : String) (layout : Layout) (route : Edges) (pc : Option Nat) :
    Core.Result {at_ : Destination // Implements w at_.accept (.compute (advance name)) route.resolve} := do
  match pc with
  | some pc =>
    let pos := Position.mk pc layout
    let r ← check w known pos [route.next] (advance name) route.resolve (advanced name route)
    return ⟨.of pos,r.down⟩
  | none =>
    return ⟨{},by
      intro _ _ _ _ _ _ _ _ _
      apply Follows.relates
      rintro _ _ _ ⟨⟨_,_,_,bad,_⟩,_⟩
      cases bad⟩

def stop (tail : Destination) := tail.nested.nested.nested

theorem leaves (tail : Destination) (s : Scope) : (stop tail).accept s = tail.accept (exitScope s) := by
  simp only [stop,Destination.nested_accept,exitScope]
  rcases s with _ | ⟨a,_ | ⟨b,_ | ⟨c,d⟩⟩⟩ <;> rfl

end Count

theorem Implements.count {r : Script first} {s : Script second} {n : String} {bound : Scalar} {pre : Scope → Endpoint} {out : Edges}
    (init : Implements w pre (.compute (Count.setup n bound)) {out with next := head}.resolve)
    (test : Implements w head.accept (.compute (choice Count.condition))
      (Edges.choose ⟨head,Count.stop t,head⟩ body (Count.stop t)) 1)
    (work : Implements w body.accept r (Edges.mk latch (Count.stop t) latch).resolve)
    (move : Implements w latch.accept (.compute (Count.advance n)) (Edges.mk head (Count.stop t) head).resolve)
    (rest : Implements w t.accept s out.resolve) :
    Implements w pre (syntaxPlan.count n bound r s) out.resolve := by
  have finish : Implements w (Edges.mk latch (Count.stop t) latch).resolve (.pure Count.finish)
      (Edges.mk latch (Count.stop t) head).resolve := by
    apply Implements.pure
    rintro (v|(l|r|a)) <;> rfl
  have pass := (work.seq finish).after move
  have leave := (Implements.pure (w := w) (Count.leaves t)).seq rest
  exact init.after (test.iterate pass leave)

end Vive.Compiler.Correspondence.Lexical
