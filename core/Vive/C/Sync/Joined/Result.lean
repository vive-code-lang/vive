-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Joined.Lifetime
import Vive.C.Sync.Joined.Path
import Vive.C.Sync.Runtime.Storage

/-! The four outcomes of the public caller through the supplied physical runtime. Allocation failure refuses, launch refusal returns zero, and a successful launch returns the replacement plus the cleanup increment. Every completed path restores the original atomic allocation table. The journal exposes the entire handshake, including each retry and the exact order of cleanup, final read and retirement. -/
namespace Vive.C.Sync.Joined

open Core.Reference
open Library
open Runtime (Installed Profiles driver)
open Scheduled (History Note)
variable {p : Core.Checked} {q : Core.CheckedProc} {lib : Installed text}

inductive Result (cfg : Config) (seed : UInt64) : List Note → Option UInt64 → Prop where
  | denied : Result cfg seed [created 0 none] none
  | undone : Result cfg seed [created 0 (some k),created seed none,dropped k] none
  | refused (different : t ≠ k) : Result cfg seed (opening seed t k ++ retired t k) (some 0)
  | launched (different : t ≠ k) (ordered : Journal ⟨cfg,t,k⟩ seed .entry xs) :
      Result cfg seed (opening seed t k ++ (xs ++ loaded k cfg.final_ :: retired t k)) (some cfg.final_)

theorem Path.exact_ {h k : Atomic.Heap} (path : Path c seed xs v) (active : c.active seed)
    (checked : Atomic.Checked text) (hist : History text h xs k) : Result c seed xs v ∧ k = h := by
  cases path with
  | failed =>
    obtain ⟨_,no,tail⟩ := peel hist
    exact ⟨.denied,(end_ tail).trans (denied checked no)⟩
  | returned =>
    obtain ⟨_,got,tail₁⟩ := peel hist
    obtain ⟨empty,rfl⟩ := fresh checked got
    obtain ⟨_,no,tail₂⟩ := peel tail₁
    rw [denied checked no] at tail₂
    obtain ⟨_,drop,tail₃⟩ := peel tail₂
    refine ⟨.undone,?_⟩
    rw [end_ tail₃,free checked drop (at_put _),twice,erase empty]
  | @refused t key =>
    let pair := Pair.mk c t key
    obtain ⟨_,begin_,end_⟩ := hist.split
    obtain ⟨diff,tok,cnt,rfl⟩ := spawned (p := pair) checked begin_
    exact ⟨.refused diff,closed checked h tok cnt diff end_⟩
  | @launched t key actions n both =>
    let pair := Pair.mk c t key
    obtain ⟨_,begin_,rest⟩ := hist.split
    obtain ⟨diff,tok,cnt,rfl⟩ := spawned (p := pair) checked begin_
    obtain ⟨_,work,last⟩ := rest.split
    obtain ⟨ordered,rfl⟩ := Both.agree (p := pair) checked active diff both work
    obtain ⟨_,load_,retire⟩ := peel last
    obtain ⟨rfl,rfl⟩ := Joined.load_ (r := 2) (v := c.final_) checked load_ (by simp [Pair.scene,Pair.shape,Phase.refs,Phase.value,pair])
    exact ⟨.launched diff ordered,closed checked h tok cnt diff retire⟩

theorem Plan.result (v : Plan p q) (checked : Profiles p) (coverage : Scheduled.Pure p) (active : v.config.active v.seed)
    {policy : Core.RunPolicy} {a : Scheduler.Activation} {h last : Runtime.State} {k : Scheduler.World}
    (outer : a.stack = []) (frame : a.frame = Machine.frame q #[none])
    (ran : Interleaving.Hosted.run (driver lib e) p cfg policy (.active a) (w,h) ticks admit =
      .ok (.returned (.returned ok slots) grants banks,k,last)) :
    ∃ xs value, Interleaving.CallTree.Record Scheduled.observe (driver lib e) p cfg policy admit (.active a) w h ticks
        (.returned (.returned ok slots) grants banks) k last xs ∧
      Scheduled.Records text h xs last ∧ Result v.config v.seed xs value ∧
      ok = value.isSome ∧ Prefix (output value) slots ∧ Runtime.Restored h last := by
  obtain ⟨xs,val,record,notes,heap,path,tag,see⟩ := v.journal checked coverage outer frame ran
  obtain ⟨_,_,ledger⟩ := notes
  obtain ⟨answer,restored⟩ := path.exact_ active lib.atom ledger.history
  exact ⟨xs,val,record,⟨_,by assumption,ledger⟩,answer,tag,see,heap,restored⟩

end Vive.C.Sync.Joined
