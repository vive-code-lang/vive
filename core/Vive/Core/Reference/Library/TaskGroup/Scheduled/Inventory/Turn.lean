-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Scheduled.Inventory.Claim
import Vive.Core.Reference.Library.TaskGroup.Scheduled.Inventory.Fill
import Vive.Core.Reference.Library.TaskGroup.Scheduled.Inventory.Signal
import Vive.Core.Reference.Library.TaskGroup.Scheduled.Inventory.Guard
import Vive.Core.Reference.Library.TaskGroup.Scheduled.Inventory.Handles

/-! The load under a queue guard grants permission to claim
    one job. Another lane can signal between that load and
    the claim. Subsequent loads see the raised flag. -/
namespace Vive.Core.Reference.Library.TaskGroup.Scheduled.Inventory

open Claim (Request Cells)
open Dialogue (Method)
open SharedCell (full)
open Provider.Shared (Cell install)
variable {f : Method p dst} {u : Scope} {start : Request}
variable {cs ds need give : Ledger} {s : Scene} {raised : Bool} {v : Value}
variable {r : Request} {m : Memory} {h k : Store}

def checked : Credit → Bool | .checked _ w => w == 0 | _ => false
def permit (cs : Ledger) := cs.any checked

theorem permit_perm (same : cs.Perm ds) : permit cs = permit ds := by
  apply Bool.eq_iff_iff.mpr
  simp only [permit,List.any_eq_true,same.mem_iff]

theorem unwatched (free : held cs = []) : permit cs = false := by
  induction cs with
  | nil => rfl
  | cons x cs ih =>
    cases x <;> first | cases free | exact ih free

def bits (flag : Bool) : UInt64 := if flag then 1 else 0

private theorem load_eq (sound : Coupled f u start raised s cs m h) (sent : Update m h (.atomic (.load u.id.token w)) n k) :
    w = bits s.flag := by
  cases sent with | atomic op =>
  generalize he : Cancellation.Event.load _ _ = event at op
  cases op <;> cases he
  rename_i live
  simp [sound.state,project,scope,Scope.state,Cancellation.put] at live
  rw [←live]; rfl

inductive ReferenceOp (id : Lane.Handles) : Mark → Prop where
  | share : ReferenceOp id (.retain id.queue)
  | clone : ReferenceOp id (.atomic (.cloned id.token))
  | release : ReferenceOp id (.release id.queue)
  | retire : ReferenceOp id (.atomic (.released id.token))

inductive Turn (f : Method p dst) (u : Scope) (r : Request) : Scene → Bool → Mark → Scene → Bool → Prop where
  | acquire : Turn f u r scene false (.acquired u.id.queue (payload r scene)) scene false
  | read : Turn f u r scene false (.atomic (.load u.id.token (bits scene.flag))) scene (!scene.flag)
  | claim {i : UInt64} {scene : Scene} (last : i.toNat + 1 = scene.jobs.size) (fresh : scene.cells[i.toNat]? = some .vacant) :
    Turn f u r scene true (.claim r.pool i true) (take scene i.toNat) false
  | release : Turn f u r scene b (.returned u.id.queue (payload r scene)) scene false
  | signal : Turn f u r scene b (.atomic (.set u.id.token)) (signal scene) b
  | fill {i : UInt64} {scene : Scene} (claimed : scene.cells[i.toNat]? = some .reserved) (job : r.jobs[i.toNat]? = some value)
      (answer : Computed f r.policy value ok result_) :
    Turn f u r scene b (.fill r.pool i (Lane.outcome ok result_)) (write scene i.toNat (Lane.outcome ok result_)) b
  | handle (change : ReferenceOp u.id mark) : Turn f u r scene b mark scene b

private theorem watch (free : held cs = []) (flag : Bool) :
    permit (.checked r (bits flag)::cs) = !flag := by
  change ((bits flag == 0) || permit cs) = _
  rw [unwatched (cs := cs) free]; cases flag <;> rfl

theorem Coupled.turn (sound : Coupled f u start raised s (need ++ cs) m h)
    (local_ : Move f u.id start.policy start.pool need x give) (sent : Update m h x n k) :
    ∃ t, Coupled f u start raised t (give ++ cs) n k ∧ Turn f u start s (permit (need ++ cs)) x t (permit (give ++ cs)) := by
  cases local_ with
  | @acquire r =>
    have h := sound.acquire sent
    obtain ⟨eq,free⟩ := h.toSound.exclusive (v := r.original) rfl
    refine ⟨s,h,?_⟩
    change Turn _ _ _ _ (permit cs) _ _ (permit cs)
    rw [unwatched (cs := cs) free,eq]; exact .acquire
  | @read r w =>
    have h := sound.read sent
    obtain ⟨_,free⟩ := h.toSound.exclusive (v := r.original) rfl
    refine ⟨s,h,?_⟩
    change Turn _ _ _ _ (permit cs) _ _ (permit (.checked r w::cs))
    rw [load_eq sound sent,unwatched (cs := cs) free,watch (cs := cs) free]; exact .read
  | @accept r more =>
    have selected := sound.toSound.select more
    refine ⟨_,(sound.accept more sent).2,?_⟩
    change Turn _ _ _ _ true _ _ (permit cs)
    rw [unwatched (cs := cs) selected.exclusive]
    exact .claim selected.last selected.fresh
  | refuse more => cases (sound.accept more sent).1
  | denied => exact sound.toSound.head.elim
  | @cancel w r up =>
    obtain ⟨eq,free⟩ := sound.toSound.exclusive (v := r.original) rfl
    refine ⟨_,sound.stop (.inl up) sent,?_⟩
    change Turn _ _ _ _ _ _ _ (permit cs)
    rw [unwatched (cs := cs) free,eq]; exact .release
  | @empty r no =>
    obtain ⟨eq,free⟩ := sound.toSound.exclusive (v := r.original) rfl
    refine ⟨_,sound.stop (.inr no) sent,?_⟩
    change Turn _ _ _ _ _ _ _ (permit cs)
    rw [unwatched (cs := cs) free,eq]; exact .release
  | @unlock r =>
    obtain ⟨eq,free⟩ := sound.toSound.exclusive (v := r.rest) rfl
    refine ⟨_,sound.unlock sent,?_⟩
    change Turn _ _ _ _ _ _ _ (permit cs)
    rw [unwatched (cs := cs) free,eq]; exact .release
  | signal => exact ⟨_,sound.signal sent,.signal⟩
  | success task =>
    obtain ⟨_,job,_,claim_⟩ := Sound.heldTicket (ok := true) sound.toSound
    exact ⟨_,sound.publish task sent,.fill claim_ job task⟩
  | failure task =>
    obtain ⟨_,job,_,claim_⟩ := Sound.heldTicket (ok := false) sound.toSound
    exact ⟨_,sound.publish task sent,.fill claim_ job task⟩
  | share => exact ⟨_,sound.retain sent,.handle .share⟩
  | clone => exact ⟨_,sound.clone sent,.handle .clone⟩
  | retire => exact ⟨_,sound.retire sent,.handle .retire⟩
  | release => exact ⟨_,sound.release sent,.handle .release⟩

end Vive.Core.Reference.Library.TaskGroup.Scheduled.Inventory
