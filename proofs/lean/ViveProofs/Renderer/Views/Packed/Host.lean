-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Mapping.Host
import Vive.C.Views.Worker.Program
import Vive.C.Views.Runtime.Active

/-! The selected native copy has the same values, heap edits and failure behavior as portable lanes. -/
namespace ViveProofs.Renderer.Views.Packed
open Vive.Core

open Vive
open C.Views (Packed)
variable (host : C.ByteIO.Host)

private theorem applies (t : Packed) (vars c m i v) :
    t.apply host vars c m i v = t.apply Packed.portable vars c m i v := by
  simp only [Packed.apply,reads host,writes host]

theorem independent (vars c m t) :
    C.Views.packed host vars c m t = C.Views.packed Packed.portable vars c m t := by
  simp only [C.Views.packed,applies host]

open C.Views (Block)
open C.Views.Program
open C.Views.Runtime (Environment Active active? copies dispatch word)
variable {env : Environment} {big : Bool} (rt : Active env big text)

theorem selected : active? env big text = some rt := by
  obtain ⟨src,read,lit,arg,invalid,h,choice⟩ := rt
  unfold active?
  split <;> rename_i selected
  · cases read.symm.trans selected
  · cases read.symm.trans selected
    rw [dif_pos (And.intro lit (And.intro arg invalid))]
    split <;> rename_i picked
    · cases choice.symm.trans picked
      rfl
    · cases choice.symm.trans picked

theorem expansion (alt : Option C.ByteIO.Word) :
    dispatch env rt.source big alt = some (rt.host.select alt) := by
  have choice := rt.parsed
  generalize rt.source = src, rt.host = h at *
  cases alt with
  | none => rfl
  | some spec =>
    obtain ⟨w,order⟩ := spec
    unfold copies at choice
    split at choice <;> cases choice
    all_goals cases big <;> cases order <;> simp_all [dispatch,C.ByteIO.Host.select]

theorem eval (b : Block) (vars c m) : b.eval vars c m host = b.eval vars c m := by
  cases b <;> simp only [Block.eval,independent host]

private theorem action (a : C.Views.Affine.Action) :
    a.run k host v s m = a.run k Packed.portable v s m := by
  simp only [C.Views.Affine.Action.run,eval host]

private theorem row (path : C.Views.Affine.Sequence find w l xs) :
    path.run host s m = path.run Packed.portable s m := by
  induction path generalizing s m with
  | stop _ => rfl
  | jump _ _ ih => simp only [C.Views.Affine.Sequence.run,ih]
  | row _ _ _ _ _ _ _ path ih | invoke _ _ _ _ _ path ih =>
    have eq : path.run host = path.run Packed.portable := funext fun _ => funext fun _ => ih
    simp only [C.Views.Affine.Sequence.run,action host,eq]

private theorem affine (p : C.Views.Affine.Loop) : p.run find w host f count = p.run find w Packed.portable f count := by
  have cycle (r : C.Views.Affine.Route find w p) (i s m n) :
      r.walk host i s m n = r.walk Packed.portable i s m n := by
    induction n generalizing i s m with
    | zero => rfl
    | succ _ ih => simp only [C.Views.Affine.Route.walk,C.Views.Affine.Route.begin,row host,ih]
  simp only [C.Views.Affine.Loop.run,cycle]

theorem step (w f) : C.Views.step w f host = C.Views.step w f := by
  simp only [C.Views.step,eval host]

theorem inside (w f c ks) : C.Views.Program.inside w f c ks host = C.Views.Program.inside w f c ks := by
  simp only [C.Views.Program.inside,C.Views.Counted.Cursor.step,eval host]

theorem advance (find w f ks) : C.Views.Program.advance find w f ks host = C.Views.Program.advance find w f ks := by
  simp only [C.Views.Program.advance,C.Views.Program.openSeeking,C.Views.Program.openSpanCopy,C.Views.Program.openPrefix,C.Views.Program.openLanes,C.Views.Program.openBatch,C.Views.Program.decideBranch,C.Views.Program.mark,C.Views.Program.opening,C.Views.Program.openMove,C.Views.Program.openRelocation,C.Views.Program.openScan,C.Views.Program.scan,C.Views.Program.openCopy,C.Views.Program.openMap,Mapping.independent host,C.Views.Program.openRectangle,C.Views.Program.openAffine,affine host,C.Views.Program.openPaint,C.Views.Program.startLoop,C.Views.Program.ordinary,step host,inside host]

theorem runFrom (find n st) (prelude : C.Views.Worker → C.Views.Frame → Option C.Views.Frame := fun _ f => some f) :
    C.Views.Program.runFrom find host n st prelude = C.Views.Program.runFrom find C.Views.Packed.portable n st prelude := by
  induction n generalizing st with
  | zero => cases st <;> rfl
  | succ n ih => cases st <;> simp only [C.Views.Program.runFrom,advance host,inside host,C.Views.Program.scan,step host,ih]

theorem execute (find n w f ks) : C.Views.Program.execute find n w f ks host = C.Views.Program.execute find n w f ks :=
  runFrom host find n _

end ViveProofs.Renderer.Views.Packed
