-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Running
import Vive.Core.Reference.Interleaving.Partition

namespace Vive.Core.Reference.Interleaving
open Scheduler (Activation World Task)

/-- Suspended calls retain the rest of the caller, the history up to
    the call and the possible continuations verified for this scope. -/
inductive Frames (c : Worker p q) (policy : RunPolicy) (args : Slots) (base : Scope)
    (f : CheckedProc) (input : Slots) :
    Scope → CheckedProc → Slots → List Machine.Continuation → List Scheduler.Saved → Prop
  | root (resolved : base.proc p q = .ok f) :
      Frames c policy args base f input base f (entrySlots f input) [] []
  | call (rest : Frames c policy args base f input parent caller start stack saved)
      (path : History p policy caller start pc slots) (state : Realizes args row slots)
      (site : caller.code[pc]? = some (.step (.call name ts xs []) y n))
      (found : Machine.findProc p name = .ok callee)
      (partition : Conserves parent.input (gatherArgs row xs ++ vacate row xs))
      (ret : ∀ r ∈ c.replies.getD (parent.child name callee (gatherArgs row xs)) [],
        (Point.mk parent pc row).resume xs y n r ∈ c.points) :
      Frames c policy args base f input (parent.child name callee (gatherArgs row xs)) callee
        (entrySlots callee (gatherArgs slots xs))
        (Machine.Frame.save ⟨caller,pc,slots⟩ xs [] y n :: stack)
        (⟨plainCut,noGrants,banks,xs,tail⟩ :: saved)

theorem Frames.found {c : Worker p q} (stack : Frames c policy args base f input k current start ks ss) :
    k.proc p q = .ok current := by
  cases stack with
  | root here => exact here
  | call _ _ _ _ resolved _ _ => exact resolved

theorem Frames.rights {c : Worker p q} (stack : Frames c policy args base f input k current start ks ss) :
    Inherits base k := by
  induction stack with
  | root => exact fun _ _ h => h
  | call _ _ _ _ _ _ _ ih => exact fun i _ h => ih i (Scope.delegated h).1

def Keeps (entry : Row) (args slots : Slots) :=
  ∃ row, Realizes args row slots ∧ Conserves entry row

theorem Frames.inventory {c : Worker p q} (stack : Frames c policy args base f input k current start ks ss)
    (kept : Keeps k.input args slots) : Keeps base.input args (heldSlots slots ks) := by
  induction stack generalizing slots with
  | root => exact kept
  | call rest path state site found partition ret ih =>
    obtain ⟨_,actual,stay⟩ := kept
    exact ih ⟨_,actual.append (state.vacate _),partition.suspend stay⟩

inductive Cursor (c : Worker p q) (policy : RunPolicy) (args : Slots)
    (base : Scope) (f : CheckedProc) (input : Slots) : Point → Activation → Prop
  | here (visited : (Point.mk k pc row) ∈ c.points)
      (stack : Frames c policy args base f input k current start ks ss)
      (state : Realizes args row slots) (path : History p policy current start pc slots) :
      Cursor c policy args base f input ⟨k,pc,row⟩ ⟨⟨current,pc,slots⟩,ks,noGrants,banks,ss⟩

structure Ended (c : Worker p q) (policy : RunPolicy) (args : Slots)
    (base : Scope) (f : CheckedProc) (input out : Slots) (tag : Bool) : Prop where
  row : ∃ r, (base.name.isSome → (tag,r) ∈ c.replies.getD base []) ∧
    Realizes args r out ∧ Conserves base.input r ∧ Returns f.decl base.input r tag
  path : ReturnedAt p policy f input out tag

/-- All frames in the tree share the same original token names. The
    scheduler state carries exactly the same call and fork boundaries. -/
inductive Tree (c : Worker p q) (policy : RunPolicy) (args : Slots) :
    Scope → CheckedProc → Slots → Task → Prop
  | running (cursor : Cursor c policy args base f input i a) : Tree c policy args base f input (.active a)
  | done (endAt : Ended c policy args base f input slots ok) :
      Tree c policy args base f input (.returned (.returned ok slots) noGrants banks)
  | nested (cursor : Cursor c policy args base f input i a) (gate : Fork p a.frame.proc i)
      (launch : (if policy.admitParallel then gate.site.leftPC else gate.site.unstarted) = gate.site.leftPC)
      (both : ∀ x ∈ c.replies.getD gate.l [], ∀ y ∈ c.replies.getD gate.r [], i.join gate.site x y ∈ c.points)
      (left : Tree c policy args gate.l gate.left.proc (gather a.frame.slots gate.site.left) l)
      (right : Tree c policy args gate.r gate.right.proc (gather a.frame.slots gate.site.right) r) :
      Tree c policy args base f input (.joining (suspend a gate.site) gate.site plainCut l r)

/-- Concatenate only the slots the scheduler still holds, including
    returned siblings and suspended calls at every depth. -/
def contents : Task → Slots
  | .active a => heldSlots a.frame.slots a.stack
  | .returned (.returned _ slots) .. => slots
  | .returned (.fault _) .. => #[]
  | .joining a _ _ l r => heldSlots (contents l ++ contents r ++ a.frame.slots) a.stack

theorem Tree.inventory {c : Worker p q} (tree : Tree c policy args base f input t) :
    Keeps base.input args (contents t) := by
  induction tree with
  | done e =>
    obtain ⟨_,_,actual,kept,_⟩ := e.row
    exact ⟨_,actual,kept⟩
  | running cursor =>
    cases cursor with | here seen stack state path =>
      obtain ⟨_,atPC,_⟩ := c.closed _ seen
      exact stack.inventory ⟨_,state,atPC.conserved⟩
  | nested cursor gate _ _ _ _ il ir =>
    cases cursor with | here _ stack state _ =>
      obtain ⟨_,lhs,lkept⟩ := il
      obtain ⟨_,rhs,rkept⟩ := ir
      exact stack.inventory ⟨_,(lhs.append rhs).append (state.vacate _),gate.partition.joining lkept rkept⟩

theorem Tree.ordinary {c : Worker p q} (state : Tree c policy args base f input t) : Ordinary t := by
  cases state <;> constructor

abbrev Held {p : Checked} {q : CheckedProc} (policy : RunPolicy) (c : Worker p q) (args : Slots) :=
  Tree c policy args (Scope.root p q) q args

theorem Held.inventory {c : Worker p q} (state : Held policy c args t) :
    Inventory p q args (contents t) := Tree.inventory state

theorem Held.arrived {c : Worker p q} (state : Held policy c args (.returned (.returned tag slots) noGrants b)) :
    Arrived p policy q args slots tag := by
  cases state with | done done =>
    obtain ⟨_,_,actual,kept,ret⟩ := done.row
    exact ⟨⟨_,actual,kept,ret⟩,done.path⟩

end Vive.Core.Reference.Interleaving
