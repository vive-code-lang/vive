-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Ambient.Region.Matrix.Plan
import ViveProofs.Arithmetic.Ambient.Region.Execution

/-!
# Source slots between complete rows

Each numerical cycle uses a fixed row, memory and pair of views.
Committing a result changes the memory, and advancing the row
changes the captured position. The formal slots and the vacant
provider destination survive both operations.
-/

namespace ViveProofs.Arithmetic.Ambient.Region.Matrix

open Vive Core Reference
open Reference.Ambient.Region (Input Plan Point Atom PortKind)
open Reference.Ambient.Region.Matrix (Map Prefix Ready)
variable {d : Map} {x : Input} {q : CheckedProc} {s : Slots} {pt : Point d.inner}

structure SameArgs (x y : Input) : Prop where
  words : x.words = y.words
  views : x.views = y.views

private theorem port {pl : Plan} {pair : Nat × Atom} {a b : Point pl} (same : SameArgs a.x b.x) (hit : pair ∈ pl.ports) :
    pair.2.eval a = pair.2.eval b := by
  obtain ⟨kind,_,eq⟩ := at_index hit
  rw [eq]
  cases kind <;> simp [PortKind.tag,Atom.eval,same.words,same.views]

def reply (d : Map) (x : Input) := (d.inner.arguments x).set! 4 (some (.word (x.words 2)))

theorem same_reply (d : Map) (same : SameArgs x y) : reply d x = reply d y := by
  have h : d.inner.arguments x = d.inner.arguments y := by
    unfold Plan.arguments
    apply congrArg List.toArray
    exact List.map_congr_left (fun pair used => port (a := d.inner.start x) (b := d.inner.start y) same used)
  simp only [reply,h,same.words]

theorem next_ready (h : Ready d x) (v : IEEE.Raw d.inner.p) : Ready d (d.next x v) :=
  ⟨h.read,h.store,h.width⟩

theorem after_store (m : Memory) (valid : State pt q s d.record) :
    State {pt with x:={pt.x with mem:=m}} q s d.record := by
  let b := {pt with x:={pt.x with mem:=m}}
  refine ⟨valid.size,?_⟩
  intro pair used
  have before := valid.known pair used
  rcases List.mem_cons.mp used with rfl|tail
  · exact before
  rcases List.mem_cons.mp tail with rfl|context
  · exact before
  rcases List.mem_append.mp context with original|updated
  · exact before.trans (congrArg some (port (a := pt) (b := b) ⟨rfl,rfl⟩ original))
  cases got : d.inner.row with
  | none => simp [got] at updated
  | some i =>
    have eq : pair = (i,Atom.row) := by simpa [got] using updated
    subst pair
    exact before

theorem advanced (cap : d.inner.row = some d.row) (valid : State pt q s d.advanced) :
    State (d.inner.start {pt.x with row:=pt.x.row+1}) q s d.inner.bound := by
  let b := d.inner.start {pt.x with row:=pt.x.row+1}
  refine ⟨valid.size,?_⟩
  intro pair used
  rcases List.mem_cons.mp used with rfl|rest
  · exact valid.known (d.inner.next,Atom.vacant) (.tail _ (.head _))
  rcases List.mem_append.mp rest with slot|row
  · have before := valid.known pair (.tail _ (.tail _ slot))
    exact before.trans (congrArg some (port (a := pt) (b := b) ⟨rfl,rfl⟩ slot))
  · have eq : pair = (d.row,Atom.row) := by simpa [cap] using row
    subst pair
    exact valid.known (d.row,Atom.rowNext) (.head _)

variable (code : Prefix d p q) (bound : State pt q s d.inner.bound)
include code bound

theorem position : s[d.row]? = some (some (.word pt.x.row)) := by
  have req : (d.row,Atom.row) ∈ d.inner.bound := by simp [Plan.bound,Plan.context,code.captured]
  exact bound.known _ req

theorem limit : s[2]? = some (some (.word (pt.x.words 2))) := by
  have req : (2,Atom.word 2) ∈ d.inner.ports := at_port (k := PortKind.word) (by simp [code.args,Map.inputs])
  exact bound.known _ (.tail _ (List.mem_append_left _ req))

theorem destination : s[1]? = some (some (.byteView (pt.x.views 1))) := by
  have req : (1,Atom.view 1) ∈ d.inner.ports := at_port (k := PortKind.edit) (by simp [code.args,Map.inputs])
  exact bound.known _ (.tail _ (List.mem_append_left _ req))

end ViveProofs.Arithmetic.Ambient.Region.Matrix
