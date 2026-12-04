-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Packed.Memory
import Vive.C.Views.Worker.Program
import Vive.C.Views.Runtime.Active

/-! The selected native copy has the same values, heap edits and failure behavior as portable lanes. -/
namespace ViveProofs.Renderer.Views.Packed
open Vive.Core

open Vive
open C.Views (Packed)
variable (host : C.ByteIO.Host)

private theorem location (p : C.Views.Location) (m : C.Views.Heap) (l : ByteLayout) :
    (C.ByteIO.layout l).read host (fun k => m[p.region]![p.offset + k]!) =
      (C.ByteIO.layout l).read Packed.portable (fun k => m[p.region]![p.offset + k]!) := by
  let v : Reference.ByteView := ⟨p.region,p.offset,l.bytes⟩
  let mem : Reference.Memory := {regions := m}
  exact (ByteIO.read_eq l host v mem 0).trans (ByteIO.read_eq l Packed.portable v mem 0).symm

theorem reads (d m i skip l) : C.Views.Packed.load host d m i skip l = C.Views.Packed.load Packed.portable d m i skip l := by
  unfold C.Views.Packed.load
  cases C.Views.Packed.position d m i skip l with
  | none => rfl
  | some p => exact congrArg some (location host p m l)

theorem writes (d m i skip l v) :
    C.Views.Packed.store host d m i skip l v = C.Views.Packed.store Packed.portable d m i skip l v := by
  simp only [C.Views.Packed.store,ByteIO.write_eq]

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
  obtain ⟨src,read,lit,arg,h,choice⟩ := rt
  unfold active?
  split <;> rename_i selected
  · cases read.symm.trans selected
  · cases read.symm.trans selected
    simp only [lit,arg,↓reduceDIte]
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

theorem step (w f) : C.Views.step w f host = C.Views.step w f := by
  simp only [C.Views.step,eval host]

theorem inside (w f c ks) : C.Views.Program.inside w f c ks host = C.Views.Program.inside w f c ks := by
  simp only [C.Views.Program.inside,C.Views.Counted.Cursor.step,eval host]

theorem advance (find w f ks) : C.Views.Program.advance find w f ks host = C.Views.Program.advance find w f ks := by
  simp only [C.Views.Program.advance,C.Views.Program.decideBranch,C.Views.Program.openMove,C.Views.Program.openRelocation,C.Views.Program.openScan,C.Views.Program.scan,C.Views.Program.openCopy,C.Views.Program.openPaint,C.Views.Program.startLoop,C.Views.Program.ordinary,step host,inside host]

theorem runFrom (find n st) (prelude : C.Views.Worker → C.Views.Frame → Option C.Views.Frame := fun _ f => some f) :
    C.Views.Program.runFrom find host n st prelude = C.Views.Program.runFrom find C.Views.Packed.portable n st prelude := by
  induction n generalizing st with
  | zero => cases st <;> rfl
  | succ n ih => cases st <;> simp only [C.Views.Program.runFrom,advance host,inside host,C.Views.Program.scan,step host,ih]

theorem execute (find n w f ks) : C.Views.Program.execute find n w f ks host = C.Views.Program.execute find n w f ks :=
  runFrom host find n _

end ViveProofs.Renderer.Views.Packed
