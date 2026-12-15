-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Rendered.Aggregates.Incoming
import ViveProofs.ABI.Aggregates.Publication

namespace ViveProofs.ABI.Aggregates.Incoming
open Vive.Core Native.MappedC.Bodies Native.ScalarC.Hosted Reference
open Vive.C.Mapped.Body.Public (Formal)
open Vive.C.Mapped.Body.Snapshots
open Vive.C.Scalar.Foreign (Service responses)
open Vive.Compiler.Rendered.Aggregates.Incoming (Call admission)

theorem ranges (link : Vive.C.Views.Helpers.Linked h) : safeRanges a f h = safeRanges a f := by
  unfold safeRanges
  simp only [link.valid,Vive.C.Views.Helpers.specified]
  let out := f.span a.result
  by_cases valid : ByteRanges.valid out
  · have same : (fun v : Formal => fits v f h out) = (fun v => fits v f .specified out) := by
      funext v
      unfold fits
      cases v.value with
      | none => rfl
      | some _ =>
        by_cases ok : ByteRanges.valid (f.span v)
        · simp [link.valid,link.overlap _ _ ok valid,Vive.C.Views.Helpers.specified]
        · simp [link.valid,ok,Vive.C.Views.Helpers.specified]
    change (_ && a.inputs.all (fits · f h out)) = (_ && a.inputs.all (fits · f .specified out))
    rw [same]
  · simp [out] at valid
    simp [valid]

/-- The caller need only supply the payload bytes of the active arms. -/
def Readable (f : Caller) (check : Check) : List (Vive.C.Objects.Path × Nat) → Prop
  | [] => match check with
    | .ready name => (f.ready name).isSome
    | .tags p _ => (f.tag p).isSome
    | .field p _ => (f.raw p).isSome
  | (obj,tag)::rest => ∃ k, f.tag obj = some k ∧ (k = tag → Readable f check rest)

private theorem tested {check : Check} (read : Readable f check gates) : ∃ b, under f check gates = some b := by
  induction gates with
  | nil =>
    cases check <;> obtain ⟨_,here⟩ := Option.isSome_iff_exists.mp read <;> simp [under,Check.passes,here]
  | cons pair rest ih =>
    obtain ⟨obj,t⟩ := pair
    obtain ⟨k,known,more⟩ := read
    by_cases same : k = t
    · simpa [under,known,same] using ih (more same)
    · exact ⟨true,by simp [under,known,same]⟩

/-- A refusal short-circuits all later reads, including a missing
payload behind a zero ready byte. -/
def Initialized (f : Caller) : List TestCase → Prop
  | [] => True
  | r :: rest => Readable f r.check r.active ∧ (under f r.check r.active = some true → Initialized f rest)

private theorem checked (read : Initialized f rules) : ∃ b, admitted f rules = some b := by
  induction rules with
  | nil => exact ⟨true,rfl⟩
  | cons r rest ih =>
    obtain ⟨head,tail⟩ := read
    obtain ⟨b,test⟩ := tested head
    cases b
    · exact ⟨false,by simp [admitted,test]⟩
    · simpa [admitted,test] using ih (tail test)

variable {src low : Checked} {u : Vive.C.Export} {svc : Service σ} {f : Caller}

theorem source (s : Surface.Selected input text registry root) (a : Call s.graph low root u) :
    Exports.Hosted.Observed s (a.adapter.inputs.length+1) policy svc xs m st =
      Renderer.Hosted.Original s.graph root policy (responses svc) xs m st :=
  Exports.Hosted.retained_result s (Public.original a.worker) a.form.1

section
variable {test : Vive.C.Scalar.StatusTest} (c : Call src low root u test)

theorem preflight : c.adapter.admit f = if safeRanges c.adapter f then
    (admission src c.worker.declaration c.adapter (c.worker.context.types.entries.length+1)).bind (admitted f)
    else some false := by
  rw [c.form.2.2.2.2.2]; rfl

theorem rejected (bad : c.adapter.admit f = some false) :
    invoke u svc f old st k = (.returned false old,st) := by
  simp [invoke,c.parsed,bad]; rfl

theorem accepted (ok : c.adapter.admit f = some true) :
    invoke u svc f old st k = c.adapter.stage.invoke c.adapter.inputs.length u.unit svc c.adapter.target
      (c.adapter.supplied f) old st k test := by
  simp [invoke,c.parsed,ok,c.status]; rfl

theorem decision (read : safeRanges c.adapter f → Initialized f c.adapter.checks) : ∃ b, c.adapter.admit f = some b := by
  unfold Adapter.admit
  split <;> first | exact checked (read (by assumption)) | exact ⟨false,rfl⟩

end

variable (c : Call src low root u)

abbrev Receipt := Publication.Receipt c.worker c.adapter.stage c.adapter.inputs.length c.result

variable (input : Providers.Inputs c.worker xs) (initial : Providers.Initial c.worker.image Public.space m (c.adapter.supplied f) xs)
  (host : Supplies (catalog src) (responses svc)) (ok : c.adapter.admit f = some true)
include input initial host ok

theorem source_to_c (done : Renderer.Hosted.Original src root policy (responses svc) xs m st obs endMem last) :
    endMem = m ∧ ∃ k b cell, invoke u svc f old st k = (.returned b cell,last) ∧ Receipt c m old (.returned b cell) obs := by
  simp only [accepted c ok]
  exact Publication.forward c.worker c.form.2.1 c.form.2.2.1 input initial host done

theorem c_to_source (hit : invoke u svc f old st k = (.returned b cell,last)) :
    ∃ obs, Renderer.Hosted.Original src root policy (responses svc) xs m st obs m last ∧ Receipt c m old (.returned b cell) obs := by
  rw [accepted c ok] at hit
  exact Publication.backward c.worker c.form.2.1 c.form.2.2.1 input initial host hit

omit input initial host ok in
theorem defined (read : safeRanges c.adapter f → Initialized f c.adapter.checks)
    (ready : c.adapter.admit f = some true → Providers.Inputs c.worker xs ∧
      Providers.Initial c.worker.image Public.space m (c.adapter.supplied f) xs ∧ Supplies (catalog src) (responses svc)) :
    (invoke u svc f old st k).1 ≠ .undefined := by
  obtain ⟨b,hit⟩ := decision c read
  cases b
  · rw [rejected c hit]; intro bad; cases bad
  rw [accepted c hit]
  obtain ⟨input,initial,host⟩ := ready hit
  exact Publication.defined c.worker c.form.2.1 c.form.2.2.1 input initial host

end ViveProofs.ABI.Aggregates.Incoming
