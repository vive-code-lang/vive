-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Arena.Forest

namespace Vive.Core.Reference.Ownership.Arena
open Interleaving
open Hosted (held total)
open Scheduler (Activation Task World)

variable {c : Certificate src p entry}

def Needs (tags : Tags) (m : Memory) : Task → Prop
  | .active a => Requires tags a.frame m
  | .returned .. => True
  | .joining _ _ _ l r => Needs tags m l ∧ Needs tags m r

private theorem active (a : Activation) : held (.active a) = assets a.frame a.stack :=
  funext fun x => Hosted.heldSlots_weight x _ _

theorem unchanged_cleanup (h : Hosted.Clears s m t n) : Unchanged m n := by
  induction h with
  | done => exact ⟨rfl,rfl⟩
  | vacant _ _ ih => exact ih
  | @release _ _ val before _ _ _ _ ih =>
    have same := unchanged_release val before
    exact ⟨ih.1.trans same.1,ih.2.trans same.2⟩

private theorem schedule (seen : FrameOccupancy.Composition.Matches rs args row s) (guard_ : safeOp rs row op)
    (effect : Provider.Observed d op s ok t) (change : Hosted.Update op s m t n) (funded : Asset.capacity.frame s ≤ m.held) :
    Unchanged m n ∧ Balance (fun x => x.frame s) m (fun x => x.frame t) n := by
  cases change with
  | cleanup effects =>
    have kept := unchanged_cleanup effects
    exact ⟨kept,Balance.lift (effects.balance funded) kept⟩
  | same plain =>
    refine ⟨⟨rfl,rfl⟩,same ?_⟩
    intro a
    cases effect <;> try rfl
    case cleared => contradiction
    case viewed old extent | copied old extent => symm; apply a.replace; simp [old,extent]
    all_goals rw [a.replace (v := some (.word _)) (by rw [omitted a (seen.slot _) guard_]; simp)]

private theorem returned {arm : Parallel.Arm} (a : Asset) (h : Exit p q (gather s arm) ok out)
    (start : Began c q (gather s arm)) : ∀ i, arm.slots.length ≤ i → a.slot out[i]! = 0 := by
  have arity : arm.slots.length = q.decl.args.length := by simpa [gather] using start.valid.arity
  exact fun _ past => h.2.free a (arity ▸ past)

theorem action (event : Hosted.Action p policy m task next n) (safe : Hosted.Control p c.names)
    (live : Forest c policy q args task) (access : Needs tags m task) (world : Valid p.records tags m)
    (funds : held task .capacity ≤ m.held) :
    Forest c policy q args next ∧ Valid p.records tags n ∧ Balance (held task) m (held next) n := by
  cases event with
  | same => exact ⟨live,world,same (fun _ => rfl)⟩
  | denied site eligible =>
    cases live with | active here =>
      obtain ⟨_,now,stack⟩ := here.now
      obtain ⟨_,saved,path⟩ := here.past
      exact ⟨.active ⟨here.start,⟨_,now.denied site eligible,stack⟩,⟨_,saved,.denied path site eligible⟩⟩,
        world,same (fun _ => rfl)⟩
  | @scheduled _ _ _ _ a _ _ _ _ site change update _ =>
    cases live with | active here =>
      obtain ⟨_,now,stack⟩ := here.now
      obtain ⟨_,saved,path⟩ := here.past
      obtain ⟨next,_,seen,guard_⟩ := now.scheduled site change
      rw [active] at funds
      obtain ⟨kept,spent⟩ := schedule seen guard_ change update (by unfold assets at funds; omega)
      refine ⟨.active ⟨here.start,⟨_,next,stack⟩,⟨_,saved,.scheduled path site change⟩⟩,world.keep kept,?_⟩
      rw [active,active]
      have extended := Balance.extend spent (fun x => weight (fun k => x.frame k.caller.slots) a.stack)
      exact extended
  | advance run | stop run =>
    cases live with | active here =>
      rw [active] at funds ⊢
      obtain ⟨next,valid,spent⟩ := here.now.advance world access funds run
      have path := Provider.Step.valid (oracle := Provider.closed (σ := Unit))
        (supplied := Hosted.Supply p) (by intros _ _ _ _ _ _ _ _ _ _ h; contradiction)
        here.past (.ordinary (host := ()) run)
      first
      | rw [active]; exact ⟨.active ⟨here.start,next,path⟩,valid,spent⟩
      | exact ⟨.done here.start next path,valid,spent⟩
  | launch site lf rf =>
    cases live with | active here =>
      obtain ⟨_,now,_⟩ := here.now
      obtain ⟨l,r⟩ := now.workers site lf rf
      refine ⟨.joining here site lf rf (.active ⟨l,l.enter,⟨_,.root,.entry⟩⟩)
        (.active ⟨r,r.enter,⟨_,.root,.entry⟩⟩),world,same ?_⟩
      intro x
      rw [Hosted.joining,Hosted.splitHoldings x _ _ (here.bounds safe site lf rf)]
      simp only [held,Interleaving.contents,Machine.frame,heldSlots,Asset.entry]
      omega
  | joined =>
    cases live with | joining here site lf rf left right =>
    cases left with | done lStart l lp =>
    cases right with | done rStart r rp =>
      obtain ⟨_,outer,path⟩ := here.past
      have resume := here.now.join (banks := #[]) site lf rf l r
      have joined := Hosted.rejoined site path lf rf lp rp
      refine ⟨.active ⟨here.start,resume,⟨_,outer,joined⟩⟩,world,same ?_⟩
      intro x
      have bound := here.bounds safe site lf rf
      have combine (x : Asset) (f : Parallel.Site) (s xs ys : Slots)
          (inside : ∀ i ∈ f.left.slots ++ f.right.slots, i < s.size)
          (left : ∀ i, f.left.slots.length ≤ i → x.slot xs[i]! = 0)
          (right : ∀ i, f.right.slots.length ≤ i → x.slot ys[i]! = 0) :=
        Hosted.gatherReturns x f s xs ys inside
          (x.restore _ _ _ (List.pairwise_append.mp f.separate).1 (fun i h => inside i (List.mem_append.mpr (.inl h))) left)
          (fun s size => x.restore s _ _ (List.pairwise_append.mp f.separate).2.1
            (fun i h => size.symm ▸ inside i (List.mem_append.mpr (.inr h))) right)
      have eq := combine x _ _ _ _ bound (returned x l lStart) (returned x r rStart)
      rw [Hosted.joining]
      simp only [held,Interleaving.contents,suspend,Hosted.heldSlots_weight,eq]
      omega

end Vive.Core.Reference.Ownership.Arena
