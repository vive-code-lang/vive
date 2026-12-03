-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Locking.Transfer

/-! # Preserving the account on one physical visit

    The count outside a selected subtree is arbitrary. This makes
    the induction work through nested joins, where a sibling may
    independently own a lock. No parked or completed actor holds
    a lock in a verified program. -/
namespace ViveProofs.Concurrency.Locking
open Vive.Core Reference Interleaving
open Scheduler (Activation Task World)
open Vive.Runtime.Service (RunOptions)
open Hosted (Driver)

variable {σ : Type} {p : Checked} {count : σ → Nat} {driver : Driver σ} {tab : Table}

theorem Inventory.zero (tree : Inventory tab (.returned stop held banks) n) : n = 0 := by cases tree; rfl

private theorem shiftL {total i j k : Nat} (eq : total = (i+j)+k) : total = i+(j+k) := by omega
private theorem shiftR {total i j k : Nat} (eq : total = (i+j)+k) : total = j+(i+k) := by omega

theorem edge (step : CallTree.Edge obs driver p policy t mem host log u final_ after)
    (accounts : Accounted count driver) (valid : closed p tab)
    (codes : Blocking.Bodies p t) (safe : Vive.Compiler.Correspondence.Scheduling.phase t = .live → Routing.clean t)
    (tree : Inventory tab t n) (sum : count host = n+outside) :
    ∃ k, Inventory tab u k ∧ count after = k+outside := by
  induction step generalizing n outside with
  | same => exact ⟨_,tree,sum⟩
  | local_ run =>
    cases tree with | active here =>
      exact ⟨_,.active (here.machine valid codes.present run),sum⟩
  | execute loc action frame stack =>
    cases tree with | active here =>
      exact ⟨_,.active (here.instruction valid codes loc action frame stack),sum⟩
  | stop run =>
    cases tree with | active here =>
      have end_ := here.machine valid codes.present run
      cases end_
      exact ⟨_,.done,sum⟩
  | waiting _ _ _ _ got => exact ⟨_,tree,(accounts got).trans sum⟩
  | answer loc _ found leaf got =>
    cases tree with | active here =>
      obtain ⟨k,kind,allowed,resume⟩ := here.replies valid codes loc found leaf
      have cost := accounts got
      simp only [transfer,kind] at cost
      exact ⟨_,.active (resume _ _),adjustment cost allowed sum⟩
  | fork site lp rp =>
    cases tree with | active here =>
      obtain ⟨rfl,parent,left,right⟩ := here.forked valid codes site
      exact ⟨_,.joined parent (.active (left.frame valid (Hosted.found lp)))
        (.active (right.frame valid (Hosted.found rp))),sum⟩
  | joined =>
    cases tree with | joined parent left right =>
      rw [left.zero,right.zero] at sum
      exact ⟨_,.active parent.resume,sum⟩
  | faultLeft => exact (safe rfl).1.elim
  | faultRight => exact (safe rfl).2.elim
  | left _ ih =>
    cases tree with | joined parent left right =>
      obtain ⟨_,new,paid⟩ := ih codes.1 (fun _ => (safe rfl).1) left (shiftL sum)
      exact ⟨_,.joined parent new right,by omega⟩
  | right _ ih =>
    cases tree with | joined parent left right =>
      obtain ⟨_,new,paid⟩ := ih codes.2.1 (fun _ => (safe rfl).2) right (shiftR sum)
      exact ⟨_,.joined parent left new,by omega⟩

private def ignore : CallTree.Observe Unit := ⟨fun _ _ _ _ => [],fun _ _ _ _ => []⟩

theorem step (take : Hosted.step driver p cfg policy i (w,host) t allow = .ok (u,v,after))
    (accounts : Accounted count driver) (valid : closed p tab)
    (codes : Blocking.Bodies p t) (safe : Vive.Compiler.Correspondence.Scheduling.phase t = .live → Routing.clean t)
    (tree : Inventory tab t (count host)) : Inventory tab u (count after) := by
  obtain ⟨_,next⟩ := CallTree.visit (o := ignore) take
  obtain ⟨_,inv,eq⟩ := edge next accounts valid codes safe tree (outside := 0) rfl
  rwa [eq]

end ViveProofs.Concurrency.Locking
