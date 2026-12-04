-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.TaskPair.Protocol
import Vive.C.Sync.Native.Batches

/-! Every stage of a launched pair holds two handles to one token. The only changing cell is the token word itself. The final two releases recover the entire incoming table, including on a refused launch. -/
namespace Vive.C.Sync.TaskPair

open Native (Recipe Keys notes)
open Joined (Side)
open Callback.Workers (Term)
open Atomic (Heap put)
open Joined (Sends)
open Native (Batch)
variable {x : Keys} {h : Heap}

def scene (h : Heap) (x : Keys) (p : Phase) := put h x.token (some ⟨2,p.flag⟩)
def Fresh (h : Heap) (a : Option UInt64) := ∀ k, a = some k → h k = none ∧ k ≠ 0

theorem opened (h : Heap) (x : Keys) : Batch h [some x.token] (notes x opening) (scene h x (Phase.start z)) := by
  change Batch h _ [Joined.created 0 (some x.token),Joined.cloned x.token] _
  refine .next rfl (Native.create h _) (.next trivial (Native.add (Joined.at_put _)) ?_)
  unfold scene
  rw [Joined.twice,Phase.init_flag]
  exact .done

theorem closed (available : h x.token = none) (s : Phase) : Batch (scene h x s) [] (notes x retiring) h := by
  change Batch (put h x.token (some ⟨2,s.flag⟩)) [] [Joined.dropped x.token,Joined.dropped x.token] h
  refine .next trivial (Native.sub (Joined.at_put _)) (.next trivial (Native.drop (Joined.at_put _)) ?_)
  rw [Joined.twice,Joined.twice,Joined.erase available]
  exact .done

theorem denied (h : Heap) : Batch h [none] (notes x Recipe.denial) h := .next rfl rfl .done

theorem allocated (at_ : Phase.predict s side = some (r,t)) : (r.note x).call.allocation any := by
  cases s <;> cases side <;> cases at_ <;> trivial

theorem enabled (at_ : Phase.predict s side = some (r,t)) : Atomic.Ready (scene h x s) (r.note x).call := by
  cases s <;> cases side <;> cases at_ <;> first | exact .store (Joined.at_put _) | exact .load (Joined.at_put _)

private theorem sent (before : h key = some ⟨2,v⟩) : Sends h (Joined.sent key) (put h key (some ⟨2,1⟩)) := by
  simp [Sends,Joined.query,Joined.sent,Joined.ack,Atomic.Code.eval,Atomic.Request.op,Atomic.Op.expected,Atomic.post,Atomic.Access.writes?,before]

private theorem read (before : h key = some ⟨2,v⟩) : Sends h (Joined.loaded key v) h := by
  simp [Sends,Joined.query,Joined.loaded,Joined.val,Atomic.Code.eval,Atomic.Request.op,Atomic.Op.expected,Atomic.post,Atomic.Access.writes?,before]

private theorem single (s : Phase) : Sends (scene h x s) (Joined.sent x.token) (scene h x .signaled) := by
  have ok := sent (show (scene h x s) x.token = some ⟨2,s.flag⟩ from Joined.at_put _)
  simpa only [scene,Joined.twice,Phase.flag] using ok

theorem advances (at_ : Phase.predict s side = some (r,t)) : Sends (scene h x s) (r.note x) (scene h x t) := by
  cases s <;> cases side <;> cases at_ <;> first | exact single _ | exact read (Joined.at_put _)

end Vive.C.Sync.TaskPair
