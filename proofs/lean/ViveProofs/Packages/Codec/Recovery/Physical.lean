-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Codec.Recovery.Signatures
import ViveProofs.Packages.Codec.Recovery.Details
import ViveProofs.Packages.Codec.Memo.Rows
import ViveProofs.Packages.Codec.Graph

namespace ViveProofs.Packages.Codec.Recovery
open Lean (Json ToJson FromJson fromJson? toJson)
open Vive.Core

open Vive.Compiler.Package (Body refineMember packageMemo)
open Diagnostics.Cache (key obtainProc restored)
open Publication (mark markBody)
open Packages.Memo (frame)

structure Physical (c : Admission.Bodies) (b : Admission.Body) (q : CheckedProc) : Prop where
  decl : q.decl = b.decl
  graph : q.graph = SSA.build b.decl b.code c.signatures

def Preserves (f : Cost.Cache.Refine) := ∀ q ns p, f q ns = .ok p → p.decl = q.decl ∧ p.graph = q.graph

theorem ordinary : Preserves (refineMember surface rules) := by
  intro q ns p ran
  unfold refineMember at ran
  repeat' first | split at ran | obtain ⟨_,_,ran⟩ := Result.bind_ok ran
  all_goals cases Except.ok.inj ran; exact ⟨rfl,rfl⟩

theorem cached {c : Admission.Bodies} (preserve : Preserves f)
    (got : c.cached (packageMemo label saved f) sig (.ok b) = .ok r) :
    r.inputs = key c b ∧ Physical c b r.member.checked := by
  rw [Cost.Cache.issued] at got
  cases ok : Cost.Cache.refined c saved f b <;> rw [ok] at got
  · contradiction
  rename_i q
  cases got
  change _ ∧ Physical c b q
  obtain ⟨prior,take_,step⟩ := Result.bind_ok ok
  obtain ⟨decl,code⟩ := preserve _ _ _ step
  have prev : Physical c b prior := by
    unfold obtainProc at take_
    cases h : restored c (packageMemo "" saved f) b <;> rw [h] at take_
    · exact ⟨(Cost.Cache.source take_).decl,(Cost.Cache.source take_).graph⟩
    · cases take_
      obtain ⟨_,_,rfl⟩ := Cost.Cache.restore_source h
      exact ⟨rfl,rfl⟩
  exact ⟨rfl,decl.trans prev.decl,code.trans prev.graph⟩

/-- The memo key and header deterministically recover the packaged
    worker from the original allocation inputs. Only signatures of
    actual call targets affect the physical code. -/
theorem issued (source_ : Physical c b q)
    (reads : Agree (expected (key c b)).project.signatures c.signatures b.code) (hidden : Bool) :
    let m := Body.pack (markBody hidden q)
    build (expected (key c b)).project (attributes m) (frame q) = body m := by
  let k := (expected (key c b)).project
  let m := Body.pack (markBody hidden q)
  have data : attributes m = details b.decl m.decl.isPrivate q.excludesExplicitFault := by
    rw [←source_.decl];cases hidden <;> rfl
  have decl : restoreLocations k.decl (attributes m) = procedure b.decl := by
    rw [data];exact restore_decl b.decl _ _
  have code : k.code = b.code := rfl
  have assigned : (SSA.build (procedure b.decl) k.code k.signatures).frame = q.code := by
    rw [build_same,code, SSA.build_frame_congr _ _ _ _ _ reads,←source_.graph];rfl
  change build k (attributes m) _ = _
  simp only [build,decl,assigned]
  rw [←source_.decl]
  cases hidden <;> rfl

end ViveProofs.Packages.Codec.Recovery
