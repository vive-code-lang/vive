-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Tasks.Reply.Monitor

namespace Vive.Compiler.Correspondence.Tasks.Reply
open Core Reference

/-- Find the callee slot giving the final value at a caller position.
    Multiple mutable-window arguments can name the same caller slot. -/
def origin (width : Nat) (args : List Nat) (i : Nat) :=
  (record (Array.replicate width none) args id)[i]?.join

abbrev Copies (n : Nat) (args src dst : List Nat) :=
  dst.map (origin n args) = src.map some

theorem indexed {saved returned : Slots} {i j : Nat} (where_ : origin saved.size args i = some j) :
    (restoreArgs saved args returned)[i]? = some returned[j]! := by
  have tracks := (Tracks.empty (eval := fun k : Nat => returned[k]!) (slots := saved) rfl).recorded
    (args := args) (returned := returned) id (fun _ => rfl)
  exact tracks.cell _ _ where_

theorem copied {saved returned : Slots} {i j : Nat}
    (where_ : origin saved.size args i = some j) (val : returned[j]? = some x) :
    (restoreArgs saved args returned)[i]? = some x := by
  rw [indexed where_]
  simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,val]

theorem Copies.restored {saved : Slots} (copies : Copies saved.size args src dst)
    (reads : Reports v src expected out) :
    Reports v dst expected (restoreArgs saved args out) := by
  induction dst generalizing src expected with
  | nil =>
    cases src <;> first | exact reads | cases copies
  | cons i is ih =>
    cases src with
    | nil => cases copies
    | cons j js =>
      cases expected with
      | nil => cases reads
      | cons x xs =>
        exact (List.cons.injEq ..).mpr
          ⟨copied (List.cons.inj copies).1 reads.head,ih (List.cons.inj copies).2 reads.tail⟩

theorem Reports.unaffected (reads : Reports v src expected out)
    (separate : ∀ i ∈ src, ∀ pair ∈ parents, pair.1 ≠ i) : Reports v src expected (restoreParents parents out) := by
  unfold Reports at *
  rw [← reads]
  exact List.map_congr_left (fun i hi => restoreParents_other parents out (separate i hi))

/-- A window call restores its incoming root. Result words occupy
    the same physical indices on both sides of this generated call. -/
abbrev Relays (n : Nat) (ports : List Nat) :=
  Copies (2+n+2) (Partition.arguments n) ports ports ∧
    origin (2+n+2) (Partition.arguments n) 0 = some 1 ∧ ∀ i ∈ ports, 2 ≤ i

theorem Relays.restore {args : Slots} (cert : Relays args.size ports) (reads : Reports v ports result out)
    (two : 2 ≤ out.size) :
    let call := Partition.helperCall a base pivot args
    Reports v ports result (call.restore out) ∧ (call.restore out)[0]? = some (Partition.view base) := by
  let c := Partition.helperCall a base pivot args
  have count : c.parked.size = 2+args.size+2 := by
    simp [Calls.Call.parked,c,Partition.helperCall,Partition.position,Partition.splitAt,Partition.work,
      Partition.supplied,moveArgs_size,Nat.add_assoc]
  obtain ⟨wire,loc,extra⟩ := cert
  have clean := reads.unaffected (parents := [(1,base),(0,base)]) (by
    intro i mem pair hit
    have hi := extra i mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl | rfl <;> dsimp <;> omega)
  have root : (restoreParents [(1,base),(0,base)] out)[1]? = some (Partition.view base) := by
    have fit : 1 < out.size := by omega
    simp [restoreParents,fit,Array.set!_eq_setIfInBounds,Partition.view]
  rw [←count] at wire loc
  exact ⟨wire.restored clean,copied loc root⟩

end Vive.Compiler.Correspondence.Tasks.Reply
