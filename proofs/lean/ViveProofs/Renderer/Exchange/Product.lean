-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Exchange.Preservation
import Vive.Compiler.Optimization.Exchange.Unit

/-! The instruction certificate selects an ordinary worker by its
complete signature in the actual product. Execute its parsed block
with the supplied runtime membership helper when it is used. -/
namespace ViveProofs.Renderer.Exchange
open Vive Core Core.Reference Compiler.Optimization.Exchange
open C.Exchange (WordStore Presence Heap Backed)
variable {l : Native.Lowering} {out : Compiler.Rendered.Emitted l} {f : Optimizer.Workers.Frame} {site : Site}

def helper (header : String) : C.Exchange.Condition → Bool
  | .compare _ => true
  | .present name .. => name == "vv_slots_has" && C.Exchange.sparseHas header

def runAt (unit : C.TranslationUnit) (header : String) (profile : C.Service.Profile) (signature label : String)
    (s : WordStore) (live_ : Presence) (h : Heap β) := do
  let b ← C.Exchange.readAt unit profile signature label
  guard (helper header b.guard_)
  b.run s live_ h

def runtime (header : String) : Move → Prop
  | .member .. => C.Exchange.sparseHas header
  | _ => True

private theorem guard_ok {e : Native.Emitter} (moved : Operands e pc m k a) (used : runtime header m)
    (cert : C.Exchange.Match ts ⟨obj,ty,a⟩ b yes no) : helper header b.guard_ := by
  obtain ⟨_,_,_,_,rfl⟩ := cert
  cases moved <;> first | exact used | rfl

theorem origin (d : Linked out f pc site profile) :
    let e := l.emitter f
    let ops := d.checked.body.words
    l.render = .ok out.unit ∧ Selection e pc site.request d.checked.plan ∧
      sourceLeaves e ((declarations out).length+1) d.checked.types.ty [] = some ops.leaves ∧
      ops.Complete (declarations out) ∧
      ∃ text ∈ out.unit.definitions, ∃ labels tokens,
        C.WorkerSource.functionAt profile text (signature e) = some labels ∧
        labels.lookup (C.label pc) = some tokens ∧ C.Exchange.Parser.statement tokens (declarations out) = some (d.block,[]) :=
  ⟨out.issued,selection d.checked.source,d.checked.types.layout,d.checked.body.layout,C.Exchange.origin d.decoded⟩

/-- An admitted unit supplies this linked certificate for every
profile and every such operation in the selected ordinary bodies. -/
theorem execution (d : Linked out f pc site profile) (header_ : runtime header site.request.move)
    (input : Inputs site.request (l.emitter f) d.checked.plan slots s live_)
    (initial : Backed (ports d.checked.plan.expected) d.checked.body.words.paths project h (visible site.request slots)) :
    Refines policy site.request slots mem (ports d.checked.plan.expected) d.checked.body.words.paths project
      (C.label site.yes) (C.label site.no)
      (runAt out.unit header profile (signature (l.emitter f)) (C.label pc) s live_ h) h := by
  have plan := selection d.checked.source
  have ok := guard_ok plan.action header_ d.checked.body
  simp only [runAt,d.decoded,bind,Option.bind,ok,guard,pure]
  exact statement site.request d.checked.plan plan d.checked.body d.checked.separate input initial

end ViveProofs.Renderer.Exchange
