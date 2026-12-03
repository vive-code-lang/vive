-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Broadcast.Published

/-! The validation and message that supplied each diagnostic in the published collection. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Broadcast
open Vive.Editor State Returned
open Lean (Json)

theorem lookup {k : String} {s next : Server} (same : State.current s = State.current next) (hit : s.docs[k]? = some f) :
    ∃ g, next.docs[k]? = some g ∧ buffer g = buffer f := by
  have res := State.active hit
  rw [same] at res
  exact Option.map_eq_some'.mp res

/-- The precise validation and diagnostic for one owner. Both the
    overlay passed to validation and the server used to locate the
    problem agree with the final buffers at every key. -/
structure Origin (server : Server) (owner : OpenFile) (uri : String) (diagnostic : Json) where
  snapshot : Server
  reviewer : Server
  initial : IO.RealWorld
  middle : IO.RealWorld
  final_ : IO.RealWorld
  error : String
  buffers : State.current snapshot = State.current server
  review : State.current reviewer = State.current server
  project : reviewer.project = server.project
  validation : Returned (validate owner.index.doc snapshot.texts reviewer) initial owner.index middle
  rejected : owner.index.error = some error
  reported : Returned (report owner.index reviewer error) middle (uri,diagnostic) final_

theorem Origin.text (o : Origin s f uri j) (k : String) : o.snapshot.texts[k]? = s.texts[k]? := by
  rw [State.overlay,State.overlay,o.buffers]

def Grounded (s : Server) := ∀ (k : String) (f : OpenFile) uri j, s.docs[k]? = some f →
  f.diagnostic = some (uri,j) → Nonempty (Origin s f uri j)

def Ready (s : Server) (c : Option String) := ∀ (k : String) (f : OpenFile), s.docs[k]? = some f →
  f.diagnostic.isSome → affected c k f

private theorem derive {s : Server} (buffers : State.current orig = State.current s)
    (h : reviewed orig s.project f g) (reported : g.diagnostic = some (uri,j)) : Nonempty (Origin s g uri j) := by
  obtain ⟨mid,u,v,same,aligned,idx,w,d,validated,ran,rfl⟩ := h
  change d = some (uri,j) at reported
  subst d
  cases err : idx.error with
  | none => rw [err] at ran; cases (given.mp ran).1
  | some why =>
    rw [err] at ran
    obtain ⟨pair,t,send,ok⟩ := then_.mp ran
    cases Option.some.inj (given.mp ok).1
    refine ⟨⟨orig,mid,u,w,t,why,buffers,aligned.trans buffers,same,?_,err,send⟩⟩
    change Returned (validate idx.doc orig.texts mid) u idx w
    rw [State.validation validated]
    exact validated

theorem Round.grounded (r : Round old out c u final_ v) (ready : Ready old c) : Grounded final_ := by
  intro k g uri j hit diag
  obtain ⟨f,was,_⟩ := lookup r.buffers hit
  obtain ⟨g',one,owner⟩ := r.owner was
  cases Option.some.inj (one.symm.trans hit)
  unfold outcome at owner
  split at owner
  · exact derive r.buffers.symm owner diag
  · rename_i stable
    cases owner
    exact False.elim (stable (ready k _ was (by simp [diag])))

structure Complete (s : Server) : Prop where
  inventory : Inventory s s.published
  grounded : Grounded s

theorem Complete.origin (h : Complete s) (has : present s.published uri j) :
    ∃ (k : String) (f : OpenFile), s.docs[k]? = some f ∧ f.diagnostic = some (uri,j) ∧ Nonempty (Origin s f uri j) := by
  obtain ⟨k,f,hit,d⟩ := h.inventory.owner _ _ has
  exact ⟨k,f,hit,d,h.grounded k f _ _ hit d⟩

theorem validated {s : Server} (ready : Ready s c) (run : Returned (s.refresh out c) u next v) : Complete next := by
  obtain ⟨r⟩ := round run
  exact ⟨r.inventory,r.grounded ready⟩


end Broadcast

end ViveProofs.Diagnostics.Editor
