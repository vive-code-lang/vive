-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.BitDemand.Frames
import Vive.Core.Reference.Machine

/-! Each suspended invocation retains the bits needed when its child returns on either edge. Fault cleanup releases the same resources on both stacks. -/
namespace ViveProofs.Optimization.BitDemand
open Vive.Core

open Reference
open Machine (Frame Continuation Next Stop)
open Vive.Core.BitDemand.Flow

abbrev point (t : Table) (name : String) (pc : Nat) := Row.need ((t name).atPC pc)
abbrev post (t : Table) (name : String) (ok : Bool) := Row.need ((t name).after ok)

abbrev held (t : Table) (name : String) (y n : Nat) := union (point t name y) (point t name n)

def Restores (t : Table) (name child : String) (args : List Nat) (y n : Nat) :=
  ∀ ok : Bool, supports ((t child).after ok) (returning args (point t name (if ok then y else n)))

inductive Stack (p : Checked) (t : Table) (root : String) : String → List Continuation → List Continuation → Prop where
  | root : Stack p t root root [] []
  | push (mem : q ∈ p.procs) (saved : Aligned (held t q.decl.name y n) s v)
      (returns : Restores t q.decl.name child args y n) (more : Stack p t root q.decl.name ks ls) :
      Stack p t root child (⟨⟨q,pc,s⟩,args,parents,y,n⟩::ks) (⟨⟨q,pc,v⟩,args,parents,y,n⟩::ls)

inductive Outcome (d : Bool → Need) : Stop × Memory → Stop × Memory → Prop where
  | returned (eq : Aligned (d ok) s v) : Outcome d (.returned ok s,m) (.returned ok v,m)
  | fault : Outcome d (.fault e,m) (.fault e,m)

inductive After (p : Checked) (t : Table) (root : String) : Next → Next → Prop where
  | stop (out : Outcome (post t root) (a,m) (b,u)) : After p t root (.stop a m) (.stop b u)
  | next (mem : q ∈ p.procs) (value : Aligned (point t q.decl.name pc) s v)
      (more : Stack p t root q.decl.name ks ls) :
      After p t root (.next ⟨q,pc,s⟩ ks m) (.next ⟨q,pc,v⟩ ls m)

private def releaseOne (cell : Option Value) (m : Memory) := cell.elim m (fun v => release v m)
def releaseSlots (s : Slots) := s.foldr releaseOne
def clean (ks : List Continuation) (m : Memory) := ks.foldl (fun m k => releaseSlots k.caller.slots m) m

private theorem released {a b} (h : CellBits mask a b) : releaseOne a = releaseOne b := by
  funext m
  cases h with
  | none => rfl
  | some r => exact r.release m

private theorem cleaners (h : Aligned d s v) : s.map releaseOne = v.map releaseOne := by
  apply Array.ext (by simp [h.size])
  intro j hs hv
  have a := h.cell j
  simp only [Array.size_map] at hs hv
  simpa [hs,hv] using released a

theorem Aligned.releaseSlots (h : Aligned d s v) (m : Memory) : releaseSlots s m = releaseSlots v m := by
  have eq := congrArg (fun xs : Array (Memory → Memory) => xs.foldr (fun f acc => f acc) m) (cleaners h)
  simpa only [BitDemand.releaseSlots,Array.foldr_map] using eq

theorem Stack.clean {root : String} (stack : Stack p t root name ks ls) (m : Memory) : clean ks m = clean ls m := by
  induction stack generalizing m with
  | root => rfl
  | push _ s _ _ ih =>
    simp only [BitDemand.clean,List.foldl_cons,s.releaseSlots]
    exact ih _

theorem resume {t : Table} (rest : Aligned (held t name y n) s v) (reply : Aligned (post t child ok) a b)
    (required_ : Restores t name child args y n) (parents : List (Nat × ByteView)) :
    Aligned (point t name (if ok then y else n)) (restoreArgs s args (restoreParents parents a))
      (restoreArgs v args (restoreParents parents b)) := by
  have saved : Aligned (point t name (if ok then y else n)) s v := by
    cases ok
    · exact rest.right
    · exact rest.left
  exact saved.returned ((reply.supported (required_ ok)).parents parents)

end ViveProofs.Optimization.BitDemand
