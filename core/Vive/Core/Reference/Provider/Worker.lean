-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Provider.Frame
import Vive.Core.Reference.Provider.Memory
import Vive.Core.Reference.Interleaving.Frame

namespace Vive.Core.Reference.Provider.Worker
open Interleaving

/-- A host supplies real scalar constructors for each published scalar. -/
def scalar : Payload := fun ty v => ∀ k, Scalar.ofType ty = some k → k.accepts v

def authorized (entry : Row) : Cell → Bool
  | .bytes i true => entry[i]! == .bytes i true
  | _ => false

/-- A worker may retain its original captures and receive scalar outputs.
    Every narrowed descriptor is retained on both exits. The write grant
    must come from the entry row, even when the worker moved the view. -/
def Allowed (d : Proc) (entry row : Row) (xs : List Nat) (ws : List CallWindow) : Prop :=
  d.callback.isNone = true ∧ d.threadSafeForeign = true ∧ d.args.length = xs.length ∧
  ∀ j : Fin d.args.length,
    let a := d.args[j]
    let cell := row[xs[j.val]!]!
    cell.present = a.live ∧
      (a.ty = .mutbytes → authorized entry cell = true) ∧
      (a.live = false → (Scalar.ofType a.ty).isSome = true) ∧
      (j.val ∈ ws.map (·.position) →
        a.live = true ∧ d.liveOnExit true a = true ∧ d.liveOnExit false a = true)

instance (d entry row xs ws) : Decidable (Allowed d entry row xs ws) := by
  unfold Allowed; infer_instance

private def returned (d : Proc) (row : Row) (xs : List Nat) (ok : Bool) : Row :=
  Array.ofFn fun j : Fin d.args.length =>
    let a := d.args[j]
    if d.liveOnExit ok a then
      if a.live then row[xs[j.val]!]! else (Scalar.ofType a.ty).elim .empty .scalar
    else .empty

def after (d : Proc) (row : Row) (xs : List Nat) (ok : Bool) : Row :=
  restoreArgs (vacate row xs) xs (returned d row xs ok)

private theorem parent_size (parents : List (Nat × ByteView)) (slots : Slots) :
    (restoreParents parents slots).size = slots.size := by
  induction parents generalizing slots with
  | nil => rfl
  | cons p tail ih =>
    change (restoreParents tail (slots.set! p.1 (some (.byteView p.2)))).size = slots.size
    rw [ih]; simp

private theorem within {d : Proc} {entry row : Row} {xs : List Nat}
    (h : Allowed d entry row xs ws) (state : Realizes args row slots) :
    ∀ r i, actualWrites d xs slots r i → Interleaving.writes entry args r i := by
  rintro r i ⟨j,k,s,v,slot,mutable,pos,live,covered⟩
  obtain ⟨bound,rfl⟩ := List.getElem?_eq_some_iff.mp slot
  have permit := (h.2.2.2 ⟨j,bound⟩).2.1 mutable
  have atActual : xs[j]! = k := by simp [pos]
  simp only [atActual,authorized] at permit
  split at permit
  next idx hit =>
    have passed := state.slot k
    rw [hit] at passed
    obtain ⟨_,_,same⟩ := passed
    exact ⟨idx,v,beq_iff_eq.mp permit,same.symm.trans live,covered⟩
  next => contradiction

private theorem installed (accepted : Allowed d entry row xs ws)
    (held : Realizes args row slots)
    (prepared : prepareCall slots xs ws = .ok (some (actual,parents)))
    (host : Contract scalar d actual m out) :
    Realizes args (returned d row xs out.ok) (restoreParents parents out.slots) := by
  obtain ⟨staged,written,staging⟩ := host.frame
  have size : out.slots.size = d.args.length := by simp [staging,commit]
  have count : (returned d row xs out.ok).size = d.args.length := by simp [returned]
  refine ⟨by simp [count,parent_size,size], fun j => ?_⟩
  by_cases inRange : j < d.args.length
  rotate_left
  · rw [getElem!_neg (returned d row xs out.ok) j (by omega),
        getElem!_neg (restoreParents parents out.slots) j (by simp [parent_size,size,inRange])]
    rfl
  let s := d.args[j]
  let k := xs[j]!
  have atSlot : d.args[j]? = some s := getElem?_pos d.args j inRange
  have arg : xs[j]? = some k := by
    have inside : j < xs.length := accepted.2.2.1 ▸ inRange
    simp [inside,k]
  obtain ⟨_,_,scalarOut,kept⟩ := accepted.2.2.2 ⟨j,inRange⟩
  have plain (changed : ¬(s.live = true ∧ d.liveOnExit out.ok s = true)) :
      (restoreParents parents out.slots)[j]! = out.slots[j]! := by
    have whole : ∀ w ∈ ws, w.position ≠ j := by
      intro w member same
      obtain ⟨was,yes,no⟩ := kept (List.mem_map.mpr ⟨w,member,same⟩)
      exact changed ⟨was,by cases out.ok <;> assumption⟩
    rw [CallInventory.value_eq_join,restoreParents_other _ _ (prepare_plain prepared whole).2,
        ← CallInventory.value_eq_join]
  rw [getElem!_pos (returned d row xs out.ok) j (by omega)]
  simp only [returned,Array.getElem_ofFn]
  change Cell.holds args _ (if d.liveOnExit out.ok s then
    if s.live then row[k]! else (Scalar.ofType s.ty).elim .empty .scalar else .empty)
  cases keep : d.liveOnExit out.ok s
  · rw [plain (by simp [keep]),staging,commit_at atSlot,keep]
    rfl
  cases incoming : s.live
  · obtain ⟨kind,typed⟩ := Option.isSome_iff_exists.mp (scalarOut incoming)
    change Scalar.ofType s.ty = some kind at typed
    obtain ⟨v,installed,value⟩ := written.output (inputs := actual) atSlot incoming keep
    rw [plain (by simp [incoming]),staging,installed,typed]
    exact ⟨v,rfl,value kind typed⟩
  · obtain ⟨came,agree⟩ := prepare_projection prepared (List.mem_zipIdx_iff_getElem?.mpr arg)
    have prior : out.slots[j]! = slots[k]! ∨ ∃ v, (j,v) ∈ parents := came.imp_left (fun h => by
      simp only [staging,commit_at atSlot,keep,incoming,if_true]
      rw [CallInventory.value_eq_join,h]; rfl)
    rw [restored _ _ _ (by omega) prior agree]
    exact held.slot k

/-- Applies to both statuses, including calls passing child windows. The
    actor can take its next step without invalidating sibling byte loans. -/
theorem sound {f : Machine.Frame} (accepted : Allowed d entry row xs ws)
    (held : Realizes args row f.slots)
    (prepared : prepareCall f.slots xs ws = .ok (some (actual,parents)))
    (host : Contract scalar d actual m out) :
    Realizes args (after d row xs out.ok) (resume f xs parents yes no out).slots ∧
      Confined (Interleaving.writes entry args) m out.mem :=
  ⟨(held.vacate xs).restore xs (installed accepted held prepared host),
   (confined_window prepared host.edits.confined).weaken (within accepted held)⟩

end Vive.Core.Reference.Provider.Worker
