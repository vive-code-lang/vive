-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Hosted.Transitions

/-! Lift one C block and its corresponding Core instructions through
    a finite run. Each external call uses the same service response. -/
namespace ViveProofs.Renderer.Hosted
open Vive.Core Native Reference Reference.Machine
open Vive.C.Scalar
open Vive.C.Scalar.Foreign (Host)
open ScalarC.Hosted
open Renderer.Groups (Stored Related)
variable {registry : Catalog} {p : Checked} {u : Vive.C.TranslationUnit} {root symbol : String} {n : Typing.Notes}
variable {ds : Option (List String)} {img : Image registry p root symbol u n ds}
variable {service : Host σ} {st final : σ} {policy : RunPolicy} {m base : Memory}
variable {src : Next} {target : Program.State} {f : Frame} {dest : Store}

abbrev Source (p : Checked) (policy : RunPolicy) (registry : Catalog) (service : Host σ) :=
  Provider.Execution p policy (oracle registry service)

abbrev Run (u : Vive.C.TranslationUnit) (service : Host σ) := Vive.C.Scalar.Foreign.Execution u.definitions service

abbrev Published (img : Image registry p root symbol u n ds) (ok : Bool) (s : Slots) (store : Store) :=
  Stored img.root store s ∧ Workers.SuppliedExit img.root.proc ok s

private theorem realizedFrom (typed : Typing.WellTyped p root n) (sup : Supplies registry service)
    (ran : Source p policy registry service f stack m st out endMem final)
    (rel : Aligned img policy base (.next f stack m) target) :
    ∃ ok slots dest, out = .returned ok slots ∧ endMem = base ∧ Run u service target st ok dest final ∧
      Published img ok slots dest := by
  induction ran generalizing target with
  | stop last =>
    cases rel with
    | ready cur =>
      have linked := transitions_related typed sup cur
      cases target <;> try contradiction
      case running =>
        obtain ⟨_,hit,paired⟩ := (linked _).forward last
        cases paired with
        | ready pair =>
          cases pair with
          | done objects gives => exact ⟨_,_,_,rfl,rfl,.step hit .done,objects,gives⟩
    | pending finish pair =>
      obtain ⟨eq,rfl⟩ := unique finish last
      rw [←eq] at pair
      cases pair with
      | ready linked =>
        cases linked with
        | done objects gives => exact ⟨_,_,_,rfl,rfl,.done,objects,gives⟩
  | next first _ ih =>
    cases rel with
    | ready cur =>
      have linked := transitions_related typed sup cur
      cases target <;> try contradiction
      case running =>
        obtain ⟨_,hit,paired⟩ := (linked _).forward first
        obtain ⟨ok,s,out,same,mem,body,goal⟩ := ih paired
        exact ⟨ok,s,out,same,mem,.step hit body,goal⟩
    | pending finish pair =>
      obtain ⟨eq,rfl⟩ := unique finish first
      rw [←eq] at pair
      exact ih pair

theorem realized (typed : Typing.WellTyped p root n) (sup : Supplies registry service)
    (ran : Source p policy registry service f stack m st out endMem final)
    (rel : Related img policy base (.next f stack m) target) :
    ∃ ok slots dest, out = .returned ok slots ∧ endMem = base ∧ Run u service target st ok dest final ∧
      Published img ok slots dest :=
  realizedFrom typed sup ran (.ready rel)

def Starting (p : Checked) (policy : RunPolicy) (registry : Catalog) (service : Host σ)
    (src : Next) (st : σ) (out : Stop) (m : Memory) (final : σ) :=
  match src with
  | .stop result mem => result = out ∧ mem = m ∧ st = final
  | .next f stack mem => Source p policy registry service f stack mem st out m final

private theorem before (step_ : Src p policy registry service f stack m st next state)
    (body : Starting p policy registry service next state out base final) :
    Source p policy registry service f stack m st out base final := by
  cases next with
  | stop result mem =>
    obtain ⟨rfl,rfl,rfl⟩ := body
    exact .stop step_
  | next => exact .next step_ body

private theorem recover (rel : Aligned img policy base src target)
    (after : ∀ {tail}, Related img policy base tail target →
      ∃ slots, Starting p policy registry service tail st (.returned ok slots) base final ∧ Published img ok slots dest) :
    ∃ slots, Starting p policy registry service src st (.returned ok slots) base final ∧ Published img ok slots dest := by
  induction rel with
  | ready paired => exact after paired
  | pending step _ ih =>
    obtain ⟨slots,body,out⟩ := ih after
    exact ⟨slots,before (.ordinary step) body,out⟩

theorem reflected (typed : Typing.WellTyped p root n) (sup : Supplies registry service)
    (ran : Run u service target st ok dest final) (rel : Related img policy base src target) :
    ∃ slots, Starting p policy registry service src st (.returned ok slots) base final ∧ Published img ok slots dest := by
  induction ran generalizing src with
  | done =>
    cases rel with
    | done objects gives => exact ⟨_,⟨rfl,rfl,rfl⟩,objects,gives⟩
  | step first _ ih =>
    have linked := transitions_related typed sup rel
    cases src <;> try contradiction
    case next =>
      obtain ⟨_,ran,paired⟩ := (linked _).reverse first
      obtain ⟨slots,body,out⟩ := recover paired ih
      exact ⟨slots,before ran body,out⟩

inductive PrefixWith (u : Vive.C.TranslationUnit) (host : Host σ) (read : Worker.Resolver) :
    Program.State → σ → Program.State → σ → Prop where
  | empty : PrefixWith u host read s h s h
  | step (one : Vive.C.Scalar.Foreign.Step host (Vive.C.Scalar.Foreign.effect u.definitions w cur stack .specified read) startHost next state)
      (more : PrefixWith u host read next state lastState lastHost) :
      PrefixWith u host read (.running w cur stack) startHost lastState lastHost

abbrev Prefix (u : Vive.C.TranslationUnit) (host : Host σ) := PrefixWith u host (Worker.resolve u.definitions)

theorem prefix_safe (typed : Typing.WellTyped p root n) (sup : Supplies registry service)
    (path : Prefix u service target st end_ final) (rel : Related img policy base src target) : end_ ≠ .undefined := by
  induction path generalizing src with
  | empty => exact valid_state rel
  | step first _ ih =>
    have linked := transitions_related typed sup rel
    cases src <;> try contradiction
    case next =>
      obtain ⟨_,_,paired⟩ := (linked _).reverse first
      obtain ⟨_,rel⟩ := paired.reached
      exact ih rel

end ViveProofs.Renderer.Hosted
