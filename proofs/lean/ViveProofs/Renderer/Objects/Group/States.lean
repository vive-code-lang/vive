-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Objects.Group.Restore
import Vive.Core.Native.ObjectC.Locals.Location
import ViveProofs.Renderer.Objects.Group.Reach

namespace ViveProofs.Renderer.Objects.Group
open Vive Core Reference Native ObjectC.Group
open ObjectC.Machine (Match InitialCells Cells Keeps)
open C.Objects.Machine (Bases)
open C.Objects.Group (Saved)
variable {p : Checked} {u : C.TranslationUnit}
section
variable {notes : Core.Typing.Notes} {f g : Member p u} {site : C.Objects.Group.Invocation}
variable {xs : List Nat} {req : ObjectC.Machine.Requirements} {ws : List CallWindow} {y n pc : Nat} (e : Edge f g req site xs ws y n)

abbrev invocation (_e : Edge f g req site xs ws y n) (pc : Nat) :=
  f.proc.code[pc]? = some (.step (.call g.key.1 [] xs ws) y n)

def parent (_e : Edge f g req site xs ws y n) (pc : Nat) (s : Slots) (parents : List (Nat × ByteView)) : Machine.Continuation :=
  Machine.Frame.save ⟨f.proc,pc,s⟩ xs parents y n

def saved (e : Edge f g req site xs ws y n) (c : Cells) : Saved := ⟨f.worker,c,e.destinations,site,g.worker.signed⟩

def child (e : Edge f g req site xs ws y n) (s : Slots) := entrySlots g.proc (Transfers.enter s e.plan)

end

def provided (tab : Plan) : List Saved → Nat → Prop
  | [] => fun _ => False
  | caller :: _ => sent tab caller.bindings

structure Current (im : Image p root sym u) (notes : Core.Typing.Notes) (policy : RunPolicy) (base : Bases)
    (m : Memory) (f : Member p u) (start : Slots) (pc : Nat) (s : Slots) (c : Cells) (outer : List Saved) : Prop where
  member : f ∈ im.all
  typed : Typed.Active p root notes policy f.proc start pc s
  history : Reference.History p policy f.proc start pc s
  store : Match (im.context f) base m s c
  held : Held (provided f.anchors outer) f.anchors pc (im.context f) c (outer.map Saved.slots)
  fields : ObjectC.Partition.Ready (im.context f) (ObjectC.Partition.phase f.aliases pc) s c

theorem Current.frozen (cur : Current im notes policy base m f start pc s c outer) :
    ObjectC.Locals.Frozen (provided f.anchors outer) (needs f.anchors pc) (im.context f) c (outer.map Saved.slots) (guards f.anchors pc) := cur.held.1

/-- The backing of each needed pointer remains current in the active
    or suspended C frame that owns its storage. -/
theorem Current.referent (cur : Current im notes policy base m f start pc s c outer)
    (required : needs f.anchors pc i) (ptr : c[i]?.join = some (.loan a)) :
    C.Objects.Machine.slot c (outer.map Saved.slots) a.depth a.slot = some a.backing.datum :=
  ((cur.frozen _ _ ptr).2 required).2

/-- A suspended invocation retains its live storage with respect to
    the *current* heap. Its values may describe byte ranges edited by
    a more deeply nested worker. -/
inductive Stack (im : Image p root sym u) (notes : Core.Typing.Notes) (policy : RunPolicy) (base : Bases) (m : Memory) :
    Member p u → Slots → List Machine.Continuation → List Saved → Prop where
  | root : Stack im notes policy base m im.top start [] []
  | push (e : Edge f g (alignments im.all) inv xs ws y n) (at_ : invocation e pc) (permitted : e.permits pc)
      (before : Current im notes policy base m f start pc s c ls)
      (open_ : prepareCall s xs ws = .ok (some (Transfers.enter s e.plan,parents)))
      (prev : Stack im notes policy base m f start ks ls) :
      Stack im notes policy base m g (child e s) (parent e pc s parents :: ks) (saved e c :: ls)

inductive Together (im : Image p root sym u) (notes : Core.Typing.Notes) (policy : RunPolicy) (base : Bases) :
    Machine.Next → C.Objects.Group.Next → Prop where
  | active (cur : Current im notes policy base m f start pc s c ls) (saved : Stack im notes policy base m f start ks ls) :
      Together im notes policy base (.next ⟨f.proc,pc,s⟩ ks m) (.go f.worker ⟨C.label pc,c,m.regions⟩ ls)
  | fault (status : im.top.worker.signed) : Together im notes policy base (.stop (.fault diagnostic) m) (.fault c m.regions)
  | done (typed : Typed.Parameters p.records im.proc.decl (im.proc.decl.liveOnExit flag) s)
      (st : Match im.scope base m s c) :
      Together im notes policy base (.stop (.returned flag s) m) (.returned flag c m.regions)

theorem Stack.after (st : Stack im notes policy base m f start ks ls) (valid : Keeps (alignments im.all) m m') :
    Stack im notes policy base m' f start ks ls := by
  induction st with
  | root => exact .root
  | push e site permit cur prep older ih =>
    exact .push e site permit ⟨cur.member,cur.typed,cur.history,valid (_same := rfl) cur.store,cur.held,cur.fields⟩ prep ih

theorem frame (g : Member p u) (st : InitialCells g.worker.worker.params.length (g.scope req) base m args c) :
    Match (g.scope req) base m (entrySlots g.proc args) (c ++ Array.replicate g.worker.worker.locals.length none) := by
  exact st.frame g.layout rfl (by simp [Member.scope,ObjectC.Machine.scope])

theorem freshFields (g : Member p u) (st : InitialCells g.worker.worker.params.length (g.scope req) base m args c) :
    ObjectC.Partition.Ready (g.scope req) (ObjectC.Partition.phase g.aliases 0) (entrySlots g.proc args) cells := by
  apply ObjectC.Partition.initial g.layout.2.2.1
  rw [st.width]
  simp [Member.scope,ObjectC.Machine.scope,C.Scalar.Worker.vars]

end ViveProofs.Renderer.Objects.Group
