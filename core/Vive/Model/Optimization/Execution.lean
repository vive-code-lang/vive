-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Flow.Graph
import Vive.Std.Runtime
import Vive.SystemBank

/-! The local steps seen by optimizations of the standard scheduler. A system
instruction steps the heap. A returning callee can change only its prefix. -/

namespace Vive.Model.Optimization

open Analysis Language System

abbrev Statement := Instr Standard.Op Standard.Cut

def statements (p : Proc Standard.Ctx Standard.Op Standard.Cut) : Array Statement :=
  p.blocks.toArray.map Prod.snd

theorem dispatchSys_eq {x : Standard.Local} {g : Standard.Shared bits} {turn : Turn Standard.Event} :
    dispatch (Standard.runtime cap tk) turn f pc x g (.prim (.inl (.system op)) yes no) =
      (exec op x.1.1 turn.env.1.1).map (fun (b,y) =>
        (.active f (pick (yes,no) b) ((y,x.1.2),x.2),g)) := by
  obtain ⟨⟨heap,ch⟩,libs⟩ := x
  obtain ⟨⟨⟨⟩,queue⟩,world⟩ := g
  obtain ⟨path,branch,⟨⟨choice,io⟩,event⟩⟩ := turn
  cases ran : exec op heap choice with
  | none => simp [dispatch, Standard.runtime, Link.left_effect, LinkProgram.runtime, System.runtime, ran]
  | some p => cases p; simp [dispatch, Standard.runtime, Link.left_effect, LinkProgram.runtime, System.runtime, ran]

theorem dispatchSys {x : Standard.Local} {g : Standard.Shared bits} {turn : Turn Standard.Event}
    {op : Op} (h : exec op x.1.1 turn.env.1.1 = some (b,y)) :
    dispatch (Standard.runtime cap tk) turn f pc x g (.prim (.inl (.system op)) yes no) =
      some (.active f (pick (yes,no) b) ((y,x.1.2),x.2),g) := by rw [dispatchSys_eq, h]; rfl

/-- Local control flow inside one invocation. A call can return any values in
its assigned prefix. A fork can return any values in either child. Waiting
at a primitive leaves both the PC and the word facts unchanged. -/
inductive Advance : Statement → State → Nat → State → Prop where
  | prim {x y : Standard.Local} {g h : Standard.Shared bits}
      (took : (Standard.runtime cap tk).prim op x g e = some (.next b y h)) :
      Advance (.prim op yes no) x.1.1 (pick (yes,no) b) y.1.1
  | jump : Advance (.jump target) x target x
  | branch (b : Bool) : Advance (.branch yes no) x (pick (yes,no) b) x
  | call {args returned frame : State} (b : Bool) (aw : args.length = cut.1.1) (rw : returned.length = cut.1.1) :
      Advance (.call cut callee yes no) (args ++ frame) (pick (yes,no) b) (returned ++ frame)
  | fork (b : Bool) : Advance (.fork cut l r yes no) x (pick (yes,no) b) y

private theorem splitFirst {a : Runtime X A C E G} {d : Runtime Y B K F W}
    (raw : (Link.runtime a d).split k x = some (l,r)) : a.split k.1 x.1 = some (l.1,r.1) := by
  change (a.split k.1 x.1 >>= _) = _ at raw
  obtain ⟨⟨_,_⟩,left,next⟩ := Option.bind_eq_some.mp raw
  obtain ⟨⟨_,_⟩,_,eq⟩ := Option.bind_eq_some.mp next
  cases eq; exact left

private theorem joinFirst {a : Runtime X A C E G} {d : Runtime Y B K F W}
    (raw : (Link.runtime a d).join k l r = some x) : a.join k.1 l.1 r.1 = some x.1 := by
  change (a.join k.1 l.1 r.1 >>= _) = _ at raw
  obtain ⟨_,left,next⟩ := Option.bind_eq_some.mp raw
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some.mp next
  cases eq; exact left

/-- The checked callee returns the same bank territory it received. Its width
therefore agrees with the cut, so the caller's scalar suffix keeps its indices. -/
theorem checkedCall {cap : Nat} {tk : Publish.Ticket bits}
    (split : (Standard.runtime cap tk).split cut x = some (args,frame))
    (joined : (Standard.runtime cap tk).join cut returned frame = some y)
    (enter : System.Rep d t args.1.1) (leave : System.Rep d u returned.1.1) :
    Advance (.call cut callee yes no) x.1.1 (pick (yes,no) b) y.1.1 := by
  have parts : (LinkProgram.runtime cap).split cut.1 x.1 = some (args.1,frame.1) := splitFirst split
  have divided : System.divide cut.1.1 x.1.1 = some (args.1.1,frame.1.1) := splitFirst parts
  unfold divide at divided
  split at divided <;> simp at divided
  rename_i bound
  obtain ⟨argEq,frameEq⟩ := divided
  have input : args.1.1 ++ frame.1.1 = x.1.1 := by rw [← argEq, ← frameEq, List.take_append_drop]
  have width : args.1.1.length = cut.1.1 := by rw [← argEq, List.length_take_of_le bound]
  have retWidth : returned.1.1.length = args.1.1.length := by
    simpa [banks] using leave.bankPerm.length_eq.trans enter.bankPerm.length_eq.symm
  have glued : (LinkProgram.runtime cap).join cut.1 returned.1 frame.1 = some y.1 := joinFirst joined
  have output : some (returned.1.1 ++ frame.1.1) = some y.1.1 := joinFirst glued
  rw [← input, ← Option.some.inj output]
  exact .call b width (retWidth.trans width)

/-- A visit starts with arbitrary procedure inputs and includes all of that
invocation's control-flow joins and loop backedges. Each callee or tail entry
starts a fresh visit at PC zero. -/
def VisitBlock (p : Proc Standard.Ctx Standard.Op Standard.Cut) (start : State) (pc : Nat) (x : State) : Prop :=
  Visit (fun pc x dst y => ∃ stmt, (statements p)[pc]? = some stmt ∧ Advance stmt x dst y) start pc x

end Vive.Model.Optimization
