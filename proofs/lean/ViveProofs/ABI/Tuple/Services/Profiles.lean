-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.ABI.Tuple.Services.Law

/-! The preprocessed worker may add private words or skip a
    loop entry. Its public tuple and final host state agree with
    the ordinary implementation in the same original product. -/
namespace ViveProofs.ABI.Tuple.Services
open Vive.C.Scalar
open Vive.C.Scalar.Foreign (Service responses)
open Vive.C.Scalar.Preprocessor (Macros speed)
open Vive.C.Scalar.Scoped (frame)
open Vive.Compiler.ValueABI (Words)
open Vive.Compiler.ValueABI.Rendered.Services (Call Profiled)
open Vive.Core.Native.ScalarC.Hosted (catalog Supplies)
variable {svc : Service σ} {w : Words} {h : Worker} {u : Vive.C.TranslationUnit}
  {c : Call src tgt root n k style emitted}

structure Paired (c : Call src tgt root n k style emitted) (u : Vive.C.TranslationUnit) : Prop where
  end_ : u.definitions.getLast? = some c.wrapper
  units : Motion.Combined.Units u.definitions c.product.unit.definitions

theorem Paired.refl : Paired c c.product.unit := ⟨c.last,Vive.C.Scalar.Profiles.reflexive _ _⟩

theorem field (flag : Bool) : (adapter c).finish dst caller (.returned flag ((frame h (worker c)).cut s)) =
    (adapter c).finish dst caller (.returned flag s) := by
  have eq := Profiles.preserved (h := h) (s := s) c.called
  cases flag <;> simp only [adapter,worker,TupleAdapter.finish,eq]

theorem live (w : Words) (c : Call src tgt root n k style emitted) : Renderer.Motion.Inputs (worker c) (args w n) :=
  Profiles.parameters c.called (Shape.arity c.public_.shape)

theorem logical (p : Paired c u) (resolve : Worker.resolve u.definitions (adapter c).target = some h) :
    Renderer.Hosted.Linked c.product.unit (adapter c).target (storage c w) host st ok dest final ↔
      ∃ store, (frame h (worker c)).cut store = dest ∧
        Foreign.Execution u.definitions host (At u (adapter c).target h (args w n)) st ok store final :=
  Renderer.Motion.Combined.linked_iff p.units resolve (found c) (live w c)

theorem paired (p : Paired c u) (ranges : DestinationsOK (adapter c) dst) :
    Replays c svc w dst caller st (fun fuel => Public u svc (args w n) dst caller fuel st) := by
  intro ok fields store last
  obtain ⟨h,hit,_⟩ := Renderer.Profiles.resolve p.units (found c)
  have calls := Profiles.valid p.units hit (found c) c.called
  rw [Returns,finishes p.end_ c.public_.parsed hit calls (allowed c ranges)]
  constructor
  · rintro ⟨b,s,run_,pub_⟩
    exact ⟨_,_,(logical p hit).mpr ⟨s,rfl,run_⟩,(field b).trans pub_⟩
  · rintro ⟨b,s,run_,pub_⟩
    obtain ⟨s,rfl,hit⟩ := (logical p hit).mp run_
    exact ⟨_,s,hit,(field b).symm.trans pub_⟩

def selected (action : Vive.Core.Result Vive.C.Export) (macros : Macros) (svc : Service σ)
    (xs : List Int) (dst : Destinations) (caller : Store) (st : σ) : Driver σ :=
  match Exports.Target.product macros action with
  | none => fun _ => (.undefined,st)
  | some product => fun fuel => Public product.unit svc xs dst caller fuel st

variable (p : Profiled src tgt root n k style action) (macros : Macros)

theorem active : ∃ product, Exports.Target.product macros action = some product ∧ Paired p.cold product.unit := by
  cases pick : speed macros
  · exact ⟨_,Exports.Target.produced pick p.cold.emitted,.refl⟩
  · exact ⟨_,Exports.Target.produced pick p.other.produced,p.other.same,p.other.units⟩

theorem profiled (host : Supplies (catalog src) (responses svc)) (objects : Objects (adapter p.cold) dst caller)
    (ranges : DestinationsOK (adapter p.cold) dst) :
    Law src root n k style policy svc w m st dst caller (selected action macros svc (args w n) dst caller st) := by
  obtain ⟨product,got,link⟩ := active p macros
  rw [selected,got]
  exact law p.cold host objects ranges (paired link ranges)

end ViveProofs.ABI.Tuple.Services
