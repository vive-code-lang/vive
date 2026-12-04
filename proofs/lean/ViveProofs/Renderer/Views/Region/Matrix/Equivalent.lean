-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Region.Matrix.Rows
import ViveProofs.Renderer.Views.Region.Equivalent

/-!
When the shape test succeeds, the C row loop and the reference invocation have the same final memory, row count and numerical environment. The relation allows an arbitrary host transition at each arithmetic expression.
-/

namespace ViveProofs.Renderer.Views.Region.Matrix

open Vive Core Reference
open C.Views.Region (Args bytes layout width)
open C.Views.Region.Matrix (Kernel sizes Column Rows)
open Native.ViewC.Region.Matrix (recipe)
open IEEE.Ambient (bits wordBits)
open IEEE.Ambient.Reduction (fold)
open Interleaving (Confined)
variable {k : Kernel} {args : Args} {views : Nat → ByteView} {m : Memory} {big : Bool}
variable {host : IEEE.Ambient.Formula.Host σ} {last : σ}
variable (ok : C.Views.Region.Matrix.valid k) (active : k.admits args) (mem : Buffers args views m)
open Reference.Ambient.Region.Matrix (Code)
open ViveProofs.Arithmetic.Ambient.Region (Service Sees)
open ViveProofs.Arithmetic.Ambient.Region.Matrix (reply execution)
open Native.ViewC.Region.Matrix (Selection)
open Compiler.Rendered.Views.Arithmetic (emit configuredEmit)
open Compiler.Rendered.Authority (Preview)
open C.Views.Runtime (Active)

variable {p : Checked} {q : CheckedProc} {oracle : Provider.Oracle σ}
  (code : Code (recipe k) p q) (same : Service code.cycle oracle host)

def Observes (k : Kernel) (p : Checked) (policy : RunPolicy) (oracle : Provider.Oracle σ)
    (q : CheckedProc) (args : Args) (views : Nat → ByteView) (m : Memory) :=
  Sees p policy oracle q 0 (entrySlots q ((recipe k).inner.arguments (input args views m 0))) m

def result (k : Kernel) (args : Args) (views : Nat → ByteView) (m : Memory) :=
  Machine.Stop.returned true (reply (recipe k) (input args views m 0))

include code same ok active mem in
theorem reference :
    Observes k p policy oracle q args views m st res out last ↔
      (recipe k).fold host (input args views m 0) (args.values 2).toNat st out last ∧
        res = result k args views m := execution code same (ready ok active mem 0) rfl

def Changes (m : Memory) (v : ByteView) (out : Memory) (heap : C.Views.Heap) :=
  heap = out.regions ∧ Confined (Interleaving.covers v) m out

include code same ok active mem in
theorem equivalent :
    Observes k p policy oracle q args views m st res out last ↔
      Rows k ⟨some big,true⟩ host args 0 st out.regions last ∧
      Confined (Interleaving.covers (views 1)) m out ∧ res = result k args views m := by
  rw [reference ok active mem code same]
  constructor
  · rintro ⟨h,rfl⟩
    obtain ⟨run,edit⟩ := evaluated (big := big) ok active mem _ rfl h
    exact ⟨run,edit,rfl⟩
  · rintro ⟨ran,edit,rfl⟩
    obtain ⟨out',eq,h,edit'⟩ := (exact_rows ok active mem).mp ran
    have e : out' = out := edit'.frame.trans ((congrArg (fun regions => {m with regions}) eq.symm).trans edit.frame.symm)
    exact ⟨e ▸ h,rfl⟩

include code same ok active mem in
theorem reflected (ran : Rows k ⟨some big,true⟩ host args 0 st heap last) :
    ∃ out, Changes m (views 1) out heap ∧ Observes k p policy oracle q args views m st (result k args views m) out last := by
  obtain ⟨out,eq,h,edit⟩ := (exact_rows ok active mem).mp ran
  exact ⟨out,⟨eq,edit⟩,(reference ok active mem code same).mpr ⟨h,rfl⟩⟩

theorem selected (s : Surface.Selected src text registry root) (preview : Preview req src s.graph root)
    (grants : preview.names ⊆ given) (rt : Active env big header)
    (active_ : C.Preprocessor.Arithmetic.enabled rt.source.macros)
    (speed : C.Preprocessor.Speed.enabled rt.source.macros = fast)
    (made : emit true (some fast) (.ok preview.product) = .ok chosen)
    (e : Selection s.graph key symbol chosen.unit)
    (agrees : Service e.code.cycle oracle host) (supplied : Buffers args views m) (accepted : e.entry.kernel.admits args) :
    configuredEmit env.settings rt.source.macros ((req.withGrants given).emit src root) = .ok chosen ∧
    (Observes e.entry.kernel s.graph policy oracle e.proc args views m st res out last ↔
      Rows e.entry.kernel rt.host host args 0 st out.regions last ∧
      Confined (Interleaving.covers (views 1)) m out ∧ res = result e.entry.kernel args views m) := by
  constructor
  · rw [Exports.Authority.includes preview s.reachableNamed grants,Compiler.Rendered.Views.Arithmetic.issued,active_,speed]
    exact made
  · rw [both_orders rt active_]
    exact equivalent e.entry.binding.shape accepted supplied e.code agrees

end ViveProofs.Renderer.Views.Region.Matrix
