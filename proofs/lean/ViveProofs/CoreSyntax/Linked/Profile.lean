-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Linked.Ordinary
import ViveProofs.CoreSyntax.Resolved.ResultOrigins

/-! Inspect a typed procedure at the source declaration from
    which it was read. The header retains lexical identity and
    the positional contract; the body reader publishes its labels. -/
namespace ViveProofs.CoreSyntax.Linked
open Vive.Source (Declaration Procedure)
open Vive.Core (Proc)
open Vive.Frontend (Vocabulary Inputs locatedLine)
open Vive.Frontend.Body (start)

/-- A physical frame reaches the body exactly as declared. -/
theorem entry_physical (physical : Header.Physical words src) :
    entry v f d src head = Vive.Frontend.decorate (v.scoped f.path (Vive.Frontend.Inputs.ordinary f.path d src)) head := by
  obtain ⟨_,_,_,_,_,frame⟩ := physical
  have plain : src.frame.logical = none := by generalize src.frame = sig at frame ⊢; cases frame <;> rfl
  simp only [entry, Resolved.physical_origins plain]

def Lexical (f : Inputs) (d : Declaration) (src : Procedure) (p : Proc) :=
  p.origin = f.path ∧ p.location = (locatedLine f.path d.header).location ∧
  p.sourceName = d.sourceName?.getD p.name ∧ p.sourceSlots = d.sourceSlots ∧
  p.isPrivate = d.isPrivate ∧ p.cold = src.cold ∧ p.imports = f.imports

theorem Typed.header (typed : Typed v f d src p) :
    ∃ n h, Contract v f d src n h ∧ BodyRead v f d src h p ∧ Body.header p = entry v f d src h := by
  obtain ⟨n,h,frame,read⟩ := typed
  refine ⟨_,_,frame,read,?_⟩
  rw [(Body.finished read).header,frame.result]
  rfl

theorem Typed.lexical (typed : Typed v f d src p) : Lexical f d src p := by
  obtain ⟨_,h,frame,_,eq⟩ := typed.header
  change Lexical f d src (Body.header p)
  rw [eq,frame.result]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def Signature (v : Vocabulary) (f : Inputs) (d : Declaration) (src : Procedure) (p : Proc) :=
  let resolve := v.types.resolve
  let loc := (locatedLine f.path d.header).location
  Types.Declaration src.name ⟨p.name,p.params,p.keyParams,p.orderParams,p.floatFamily⟩ ∧
  Resolved.Formals resolve p.params loc src.frame p.args ∧
  (p.args.map (·.name)).Nodup ∧
  Resolved.Outputs resolve p.params p.args src.frame.entry src.frame.ok p.yes ∧
  Resolved.Outputs resolve p.params p.args src.frame.entry src.frame.err p.no ∧
  Vive.Frontend.parseCapabilities f.imports src.frame = .ok p.capabilities

theorem Typed.signature (typed : Typed v f d src p) : Signature v f d src p := by
  obtain ⟨n,h,frame,_,eq⟩ := typed.header
  change Signature v f d src (Body.header p)
  rw [eq]
  change Signature v f d src {h with args := Vive.Frontend.Header.resultOrigins src.frame h.args}
  dsimp only [Signature]
  have params : h.params = n.params := congrArg Proc.params frame.result
  refine ⟨frame.parameters,?_,?_,?_,?_,frame.grants⟩
  · rw [params]; exact ⟨_,frame.inputs,rfl⟩
  · rw [Resolved.origin_names]; exact frame.unique
  · rw [params]; exact frame.success.resolved
  · rw [params]; exact frame.refusal.resolved

theorem Typed.labels (typed : Typed v f d src p) :
    let rows := d.body.map (locatedLine f.path)
    p.body ≠ #[] ∧ (∀ x ∈ p.labels, x.2 < p.body.size) ∧ (Body.names rows.toList).Nodup ∧
      ∀ name pc, (name,pc) ∈ Body.visible p.labels ↔
        Body.Position v.types.resolve v.records v.fields (start (Body.header p)) rows.toList name pc := by
  obtain ⟨n,h,frame,read,eq⟩ := typed.header
  have lower := Body.finished read
  exact ⟨lower.nonempty,lower.bounds,lower.unique,fun name pc => by
    rw [eq]
    exact Body.read_positions (by rw [frame.result]; rfl) read⟩

end ViveProofs.CoreSyntax.Linked
