-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Acceptance
import ViveProofs.Packages.Codec.Text.Plan
import ViveProofs.Packages.Codec.Text.Emit
import ViveProofs.Packages.Codec.Issued.Loader

namespace ViveProofs.Packages.Codec.Text
open Lean (Json ToJson FromJson fromJson? toJson)
open Vive.Core

open Vive.Compiler.Package (command writeNative LinkPlan LinkRequest Recipe render NativeProduct)
open Diagnostics.Editor (Returned)
namespace Files

/-- After reading the package inputs, check the expanded
    recipe documents against the output of the public planner. -/
structure Planned (r : LinkRequest) (inputs outputs : List String) where
  plan : LinkPlan
  compiled : applyTo LinkRequest.compileSources r inputs = .ok plan
  recipes : Batch native plan.units outputs

def inspectPlan (r : LinkRequest) (inputs outputs : List String) : Result (Planned r inputs outputs) :=
  match ran : applyTo LinkRequest.compileSources r inputs with
  | .error e => .error e
  | .ok plan => do
    let rows ← certifyAll native plan.units outputs
    return ⟨plan, ran, rows.down⟩

theorem inspectPlan_iff (r : LinkRequest) (inputs outputs : List String) :
    (inspectPlan r inputs outputs).isOk ↔
      ∃ p, applyTo LinkRequest.compileSources r inputs = .ok p ∧ Batch native p.units outputs := by
  unfold inspectPlan
  split
  · rename_i e ran
    simp [ran, Except.isOk, Except.toBool]
  · rename_i p ran
    simp only [ran, Except.ok.injEq, exists_eq_left']
    conv => rhs; rw [← certifyAll_iff]
    cases certifyAll native p.units outputs <;> rfl

/-- Publication writes the compact stream. Emission consumes the expanded documents. -/
theorem Planned.issued (p : Planned r inputs outputs) (reads : Captured LinkRequest.packages input u r inputs mid) :
    Returned (command ["plan",input,output]) u 0 v ↔
      ∃ t, Written output p.plan.units mid t ∧ Returned (IO.FS.writeFile output (reported p.plan).compress) t () v := by
  rw [plan_iff]
  constructor
  · rintro ⟨req,docs,pl,s,t,get,ok,write,done⟩
    obtain ⟨rfl,rfl,rfl⟩ := reads.unique get
    cases Except.ok.inj (p.compiled.symm.trans ok)
    exact ⟨t,write,done⟩
  · rintro ⟨t,write,done⟩
    exact ⟨r,inputs,p.plan,mid,t,reads,p.compiled,write,done⟩

private theorem position {i : Nat} (ok : Batch native rs docs) (found : rs[i]? = some x) :
    ∃ d, docs[i]? = some d ∧ (certify native x d).isOk := by
  induction rs generalizing docs i with
  | nil => simp at found
  | cons r rs ih =>
    cases docs with
    | nil => simp [Batch,pure,Except.pure] at ok
    | cons d ds =>
      obtain ⟨first,more⟩ := (batch_cons native r d).mp ok
      cases i with
      | zero => cases found; exact ⟨d,rfl,(certify_iff ..).mpr first⟩
      | succ i => simpa using ih (i:=i) more (by simpa using found)

/-- Each recipe at its planned position is the one consumed by
    emission when the input file contains its captured document. -/
theorem Planned.emission {i : Nat} (p : Planned r inputs outputs) (found : p.plan.units[i]? = some x) :
    ∃ d, outputs[i]? = some d ∧
      ∀ input output u mid v, Returned (contents input) u d mid →
        (Returned (command ["emit",input,output]) u 0 v ↔
          ∃ f, (render (recipe x)).map NativeProduct.files = .ok f ∧ Returned (writeNative output f) mid () v) := by
  obtain ⟨d,hit,ok⟩ := position p.recipes found
  exact ⟨d,hit,fun _ _ _ _ _ read => emit_issued read ok⟩

theorem Planned.archives (p : Planned r inputs outputs) (files : (certifyAll archive us inputs).isOk) :
    LinkRequest.compileSources r (us.map image) = .ok p.plan := by
  have batch : inputs.mapM read = .ok (us.map image) := (certifyAll_iff ..).mp files
  have ok := p.compiled
  unfold applyTo at ok
  rw [batch] at ok
  exact ok

/-- Resolving implicit cleanup calls adds no permissions. The same
    recipe stream is produced by the accepted explicit request. -/
theorem Planned.authority (p : Planned r inputs outputs) (files : (certifyAll archive us inputs).isOk)
    (law : Acceptance.Law) :
    let units := us.map image
    ∃ program expanded, Vive.Compiler.Package.link units = .ok program ∧
      r.explicitRoots program = .ok expanded ∧ expanded.trusted = r.trusted ∧
      Acceptance.Accepted expanded units ∧ expanded.compile units = .ok p.plan := by
  have built := p.archives files
  obtain ⟨_,_,linked,roots,trusted,accepted⟩ := Acceptance.checked_source law built
  rw [Acceptance.resolved_source linked roots] at built
  exact ⟨_,_,linked,roots,trusted,accepted,built⟩

open Vive.Compiler.Package (RunRequest invokeReference readByteFiles admitSources)

/-- An ordinary producer with decoded dependencies followed by a
    Reference command on its certified image and dependency texts. -/
theorem run_admitted {originals : List String} (deps : originals.mapM read = .ok us)
    (producer : Returned (admitSources source us old overlay) start obtained stop)
    (reads : Captured RunRequest.packages input u req docs mid)
    (checked : (certifyAll archive (obtained.product.image :: us) docs).isOk) :
    Returned (command ["run",input,output]) u 0 v ↔
      ∃ bytes last reply, Returned (readByteFiles req.byteFiles) mid bytes last ∧
        invokeReference (obtained.product.image :: us) req.root req.inputs req.entryRanges (bytes := bytes) = .ok reply ∧
        Returned (IO.FS.writeFile output reply.compress) last () v :=
  run_issued (List.forall_mem_cons.mpr ⟨Issued.offered producer, Select.inputs (serialized deps)⟩) reads checked

end Files

end ViveProofs.Packages.Codec.Text
