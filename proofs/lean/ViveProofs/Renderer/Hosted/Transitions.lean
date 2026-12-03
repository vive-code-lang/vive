-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Hosted.Response
import ViveProofs.Renderer.Product.Group

/-! Match a C block with the corresponding Core operation or product
    pair. At an external site both executions use the same host response. -/
namespace ViveProofs.Renderer.Hosted
open Vive.Core Native Reference Reference.Machine
open Vive.C.Scalar
open Vive.C.Scalar.Foreign (Reply Host BlockEffect)
open ScalarC.Hosted
open Renderer.Groups (Active Stack Related)
/-- After one C block, there can be one deterministic instruction
left to perform on the Core side. It has no provider interaction. -/
inductive Aligned (img : Image registry p root symbol u n ds) (policy : RunPolicy) (m : Memory) :
    Next → Program.State → Prop where
  | ready (paired : Related img policy m src target) : Aligned img policy m src target
  | pending (step : advance p policy mid stack mem = .ok next) (paired : Related img policy m next target) :
      Aligned img policy m (.next mid stack mem) target

variable {registry : Catalog} {p : Checked} {u : Vive.C.TranslationUnit} {root symbol : String} {n : Typing.Notes}
variable {ds : Option (List String)} {img : Image registry p root symbol u n ds} {b : Bridge registry p u.definitions}
variable {service : Host σ} {st final : σ} {s : Slots} {store : Store} {policy : RunPolicy} {m : Memory}
variable {parents : List Machine.Continuation} {f : ScalarC.Group.Member p u.definitions}

abbrev CStep (u : Vive.C.TranslationUnit) (service : Host σ) (w : Worker) (at_ : Vive.C.Scalar.Exit)
    (stack : List Program.Saved) (st : σ) :=
  Vive.C.Scalar.Foreign.Step service (Vive.C.Scalar.Foreign.effect u.definitions w at_ stack) st

theorem valid_state (rel : Related img policy m source target) : target ≠ .undefined := by
  cases rel <;> intro bad <;> cases bad

theorem Aligned.reached (align : Aligned img policy m src target) : ∃ next, Related img policy m next target := by
  cases align <;> exact ⟨_,by assumption⟩

theorem unique {f : Frame} (known : advance p policy f stack m = .ok next)
    (ran : Src p policy registry service f stack m st actual final) : actual = next ∧ final = st := by
  cases ran with
  | ordinary fired => exact ⟨Except.ok.inj (fired.symm.trans known),rfl⟩
  | foreign h => exact (h.no_ordinary policy _ known).elim

private theorem pure_effect (valid : Program.step xs w cur stack ≠ .undefined) :
    Vive.C.Scalar.Foreign.effect xs w cur stack = .pure (Program.step xs w cur stack) := by
  unfold Vive.C.Scalar.Foreign.effect
  cases h : Program.step xs w cur stack
  case undefined => exact (valid h).elim
  all_goals rfl

private theorem ordinary {frame_ : Frame} (run : advance p policy frame_ parents m = .ok next)
    (same : Aligned img policy m next (Program.step u.definitions w cur stack)) :
    Matched (Src p policy registry service frame_ parents m st) (CStep u service w cur stack st) (Aligned img policy m) := by
  obtain ⟨_,ready⟩ := same.reached
  exact ordinary_match run (pure_effect (valid_state ready)) same

private theorem foreign (sup : Supplies registry service) (valid : b.Valid ds n) (hit : At b)
    (tgt : b.caller.worker.fetch (Vive.C.label b.pc) = some (.call b.site))
    (active : Active img policy b.caller init b.pc s store) (stack : Stack img policy b.caller init parents saved_) :
    Matched (Src p policy registry service ⟨b.caller.proc,b.pc,s⟩ parents m st)
      (CStep u service b.caller.worker ⟨Vive.C.label b.pc,store⟩ saved_ st) (Aligned img policy m) := by
  have offer := ask (stack := saved_) valid (active.objects.at_call hit) active.source.supplied tgt
  exact query_match b.callee sup hit offer (fun _ writes => .ready (response valid hit writes active stack))

theorem transitions (typed : Typing.WellTyped p root n) (sup : Supplies registry service)
    (active : Active img policy f init pc s store) (stack : Stack img policy f init parents saved_) :
    Matched (Src p policy registry service ⟨f.proc,pc,s⟩ parents m st)
      (CStep u service f.worker ⟨Vive.C.label pc,store⟩ saved_ st) (Aligned img policy m) := by
  cases choice : f.projected? (root,symbol) with
  | some leaf =>
    obtain ⟨_,run,rel⟩ := Groups.projected (m := m) choice typed active stack
    exact ordinary run (.ready rel)
  | none =>
    obtain ⟨i,body,src,tgt,rule⟩ := img.blocks f active.member choice pc active.atPC
    cases rule with
    | inl basic =>
      obtain ⟨_,run,rel⟩ := Groups.ordinary (m := m) choice src tgt basic typed active stack
      exact ordinary run (.ready rel)
    | inr h =>
      cases h with
      | checked b valid => exact foreign sup valid src tgt active stack
      | pair h =>
        obtain ⟨_,_,one,two,rel⟩ := Renderer.Product.paired (m := m) choice src tgt h typed active stack
        exact ordinary one (.pending two rel)

end ViveProofs.Renderer.Hosted
