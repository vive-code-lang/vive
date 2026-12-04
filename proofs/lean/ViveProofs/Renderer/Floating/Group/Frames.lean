-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Floating.Group.Cost

/-!
# Synchronized source and C call stacks

An active worker pairs a typed Core frame and its complete
mixed C object store. A suspended caller retains that pair
at the call, together with the checked route and the older
stack. Its retained positions stay invariant through the
callee. The return proof uses the precise chosen NaN bits
in the child's store for the resumed source frame.
-/

namespace ViveProofs.Renderer.Floating.Group

open Vive.Core Reference Native
open Vive.C.Scalar (Store)
open Native.FloatingC.Group (Member Bridge Image)
open Reference.SlotTransfer
open Vive.C.Floating.Program (State Saved resolve)
open Arithmetic.Floating.Sequence (Choose)
open Flow (Move)

variable {p : Checked} {u : Vive.C.TranslationUnit} {links : Native.FloatingC.Group.Links p u} {f : Member p u} {b : Bridge p u}
variable {claims : List Transfers.Formal} {pc : Nat} {s : Slots} {store : Store}
variable {img : Image p name sym u links}

variable {initial : Slots} {depth n : Nat} {stack : List Machine.Continuation} {parents : List Saved}
variable {mem : Memory} {policy : RunPolicy}

structure Active (img : Image p name sym u links) (f : Member p u) (initial : Slots) (pc : Nat) (s : Slots)
    (store : Store) : Prop where
  member : f ∈ img.members
  here : Here f pc s store
  retained : Kept img.retains f initial s

abbrev parked (b : Bridge p u) (s : Slots) : Machine.Continuation :=
  ⟨Frame b.caller b.pc (moveArgs s b.call.args), b.call.args, [], b.call.yes, b.call.no⟩

abbrev saved (b : Bridge p u) (store : Store) : Saved := ⟨b.caller.worker, store, b.call.site.toInvocation⟩

inductive Stack (img : Image p name sym u links) :
    Member p u → Slots → List Machine.Continuation → List Saved → Nat → Prop where
  | empty {initial : Slots} : Stack img img.root initial [] [] 0
  | call {start : Slots} {earlier : List Machine.Continuation} {older : List Saved} {n : Nat} {slots : Slots} {store : Store}
      (b : Bridge p u) (prev : Stack img b.caller start earlier older n)
      (caller : Active img b.caller start b.pc slots store) (fetch : b.Source) (route : b.Valid img.retains.claims) :
      Stack img b.callee (initialSlots b slots) (parked b slots :: earlier) (saved b store :: older) (reserve img b + n)

abbrev state (f : Member p u) (pc : Nat) (store : Store) (parents : List Saved) : State :=
  .running f.worker ⟨Vive.C.label pc, store⟩ parents

inductive Situated (img : Image p name sym u links) : Nat → Machine.Frame → List Machine.Continuation → State → Prop where
  | live {f : Member p u} {pc : Nat} {store : Store} {stack : List Machine.Continuation} {n : Nat}
      (h : Active img f start pc slots store) (held : Stack img f start stack older n) :
      Situated img (budget img f pc + n) (Frame f pc slots) stack (state f pc store older)

inductive Motion (img : Image p name sym u links) (policy : RunPolicy) (choose : Choose) (mem : Memory) (cost : Nat) :
    Machine.Frame → List Machine.Continuation → State → Prop where
  | done {pc : Nat} {store : Store} (ret : img.proc.code[pc]? = some (.ret ok)) (here : Here img.root pc slots store) :
      Motion img policy choose mem cost (Frame img.root pc slots) [] (.returned ok store)
  | more {parents : List Machine.Continuation} (step : Move p policy choose mem src dst parents rest)
      (here : Situated img left dst rest state_) (spent : img.Forward → left < cost) :
      Motion img policy choose mem cost src parents state_

theorem begin (args : Flow.Arguments img.root.view xs) :
    Situated img img.budget (Machine.frame img.proc xs) []
      (.running img.worker ⟨img.worker.entry, Renderer.Floating.initial img.worker xs⟩ []) := by
  have h := Flow.enter args
  rw [img.root.view.body.entry]
  exact .live ⟨img.head,h,.same⟩ .empty

theorem enter_source (fetch : b.Source) (valid : b.Valid claims) :
    Machine.advance p policy (Frame b.caller b.pc s) stack mem =
      .ok (.next (Frame b.callee 0 (initialSlots b s)) (parked b s :: stack) mem) := by
  have src : p.procs.find? (·.decl.name == b.call.name) = some b.callee.proc := by simpa using valid.selected
  have local_ : b.callee.proc.decl.nativeLeaf.isSome = false := by
    have plain := b.callee.plain
    simp [Typing.body] at plain
    simp [plain.1]
  simp [Machine.advance, site fetch, operation, SlotTransfer.prepare, Machine.findProc, src, local_, parked, Frame, Flow.frameAt,
    initialSlots, Machine.frame, arguments, pure, Except.pure, bind, Except.bind]

theorem push (parent : Active img b.caller initial b.pc s store) (prev : Stack img b.caller initial stack parents n)
    (fetch : b.Source) (valid : b.Valid img.retains.claims) (member : b.callee ∈ img.members) :
    Motion img policy choose mem (budget img b.caller b.pc + n) (Frame b.caller b.pc s) stack
      (Vive.C.Floating.Program.enter (resolve u.definitions b.call.site.symbol) b.call.site b.caller.worker store parents) := by
  have args := inputs valid fetch parent.here
  have moved := passed fetch valid args parent.here
  simp only [valid.resolved, Vive.C.Floating.Program.enter,Vive.C.Scalar.Program.enterWith, moved, b.callee.view.body.entry]
  refine .more (.ordinary (enter_source fetch valid))
    (.live ⟨member, entering fetch valid args parent.here, .same⟩ (.call b prev parent fetch valid)) ?_
  intro fwd
  have := child_cost fwd parent.member parent.here fetch valid
  omega

theorem pop (child : Active img f initial pc s store) (stacked : Stack img f initial stack parents n)
    (ret : f.proc.code[pc]? = some (.ret ok)) :
    Motion img policy choose mem (budget img f pc + n) (Frame f pc s) stack
      (Vive.C.Scalar.Program.finish ok store parents) := by
  cases stacked with
  | empty => exact .done ret child.here
  | @call start older saved_ k previous cells b ancestor parent fetch valid =>
    have src : Machine.advance p policy (Frame b.callee pc s) (parked b previous :: older) mem =
        .ok (.next (Frame b.caller (b.resume ok) (afterSlots b previous s)) older mem) := by
      simp [Machine.advance, ret, parked, Bridge.resume, afterSlots, restored, restoreParents, pure, Except.pure]
    have here := leaving valid fetch parent.here child.here child.retained ret
    have keep := parent.retained.restore valid fetch child.retained (room valid child.here)
    have after := valid.after ok (Member.returns_at child.here.listed ret)
    simp only [Vive.C.Scalar.Program.finish, saved, after.1]
    refine .more (.ordinary src) (.live ⟨parent.member, here, keep⟩ ancestor) ?_
    intro fwd
    have := parent_cost img fetch ok
    have := positive fwd child.member child.here
    omega

end ViveProofs.Renderer.Floating.Group
