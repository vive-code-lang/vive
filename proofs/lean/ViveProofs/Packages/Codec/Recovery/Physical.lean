-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Codec.Recovery.Signatures
import ViveProofs.Packages.Codec.Recovery.Details
import ViveProofs.Packages.Codec.Memo.Rows
import ViveProofs.Packages.Codec.Graph

namespace ViveProofs.Packages.Codec.Recovery
open Lean (Json ToJson FromJson fromJson? toJson)
open Vive.Core

open Vive.Compiler.Package (Body)
open Diagnostics.Cache (key)
open Publication (mark markBody)
open Packages.Memo (frame)

/-- The memo key and header deterministically recover the packaged
    worker from the original allocation inputs. Only signatures of
    actual call targets affect the physical code. -/
theorem issued (source_ : Cost.Cache.Source c b q)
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
