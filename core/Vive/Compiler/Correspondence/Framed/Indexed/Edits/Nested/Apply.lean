-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Indexed.Edits.Nested.Check
import Vive.Compiler.Correspondence.Framed.Indexed.Edits.Nested.Outcome

/-! In the concrete activation, the selected branch reaches the
    named continuation with the functional result and memory. -/
namespace Vive.Compiler.Correspondence.Framed.Indexed.Edits.Nested
open Core Reference
open Workers (Input)
open Core.Reference.Machine (Span)

structure Value where
  ok : Bool
  next : Reference.Value
  old : Reference.Value
  pc : Nat
  slots : Slots

structure Applied (p : Frame.Order.Program) (q : CheckedProc) (a : Plan) (x : Input) (pc : Nat)
    (ks : List Machine.Continuation) (out : Value) : Prop where
  path : ∃ n, Span p.graph x.policy n (.next ⟨q,pc,x.slots⟩ ks x.mem) (.next ⟨q,out.pc,out.slots⟩ ks x.mem)
  target : Frame.Order.Reached p q (a.target out.ok) out.pc
  owner : liveAt out.slots a.root = .ok out.next
  old : liveAt out.slots a.item = .ok out.old
  reply : Outcome a x out.ok out.next out.old

theorem Start.run (ready : Start p q a pc) (declared : Declared w p q arg a) (now : Indexed.Current p.graph ⟨q,pc,s⟩ m)
    (homes : Frame.Homes.Holds (Frame.Homes.known q pc) s) :
    ∃ x out, Initial a p.graph policy s m x ∧ Applied p q a x pc ks out := by
  obtain ⟨x,held⟩ := ready.inputs.inputs (policy:=policy) now
  obtain ⟨t,mem,y,choice⟩ := (a.normal (Frame.Homes.known q pc)).choose declared.normal held.shape
  obtain ⟨segment⟩ := ready.attempts t mem
  have same : t.world y = x.env.structured := congrArg (fun v : Input => v.env.structured) choice.input
  have begins : x.env.structured.slots (a.frame (Frame.Homes.known q pc) q.decl.slots.length) = x.slots := by
    rw [←now.width,held.frame homes,held.slots]
  obtain ⟨n,path⟩ := segment.path y ks
  simp only [Library.Adapter.site,same,begins] at path
  let result := Value.mk t.ok (t.next.value x.env) (t.old.value x.env) segment.stop (x.env.structured.slots segment.out)
  have output := choice.result
  rw [held.normal homes] at output
  exact ⟨x,result,held,⟨n,path⟩,segment.done.target,Library.Adapter.Structured.live _ segment.done.value,
    Library.Adapter.Structured.live _ segment.done.displaced,output⟩

end Vive.Compiler.Correspondence.Framed.Indexed.Edits.Nested
