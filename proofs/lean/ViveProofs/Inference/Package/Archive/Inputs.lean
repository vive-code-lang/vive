-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Package.Archive.Fields
import ViveProofs.Inference.Package.Spans
import ViveProofs.Inference.Package.Intervals.Domain

/-! Loading the emitted logical API checks exactly the source text
    in each selected producer entry. Both the recovered declaration
    and its numeric requirements come from checking that input. -/

namespace ViveProofs.Inference.Package.Archive

open Vive.Surface Vive.Surface.Elaboration

open Vive.Surface.Package (Interface SourceScheme schemeRow)
open Parser.Declarations (Document)
open NumericRequirements (Legal)

structure Rechecked (producer consumer : Interface) (key text : String) (decl : Decl) (payload : SourceScheme) : Prop where
  name : decl.name.text = key
  owner : consumer.origin = producer.origin
  stored : consumer.schemes[key]? = some payload
  parsed : Document consumer.path text .source payload.unit
  valid : Required consumer (schemeRow producer.origin key text) decl payload

theorem readback {m n : Interface} {k : String} (stored : m.schemes[k]? = some original)
    (ok : Interface.fromApi m.api = .ok n) : ∃ d t, Rechecked m n k original.source d t := by
  let row := schemeRow m.origin k original.source
  obtain ⟨rows,field,seen⟩ := (present m row).mpr ⟨k,original,stored,rfl⟩
  obtain ⟨d,t,found,req⟩ := archive_entry ok field seen
  have nEq : d.name.text = k := Except.ok.inj (req.name.symm.trans (name ..))
  have owner : n.origin = m.origin := Except.ok.inj (req.origin.symm.trans (origin ..))
  rw [nEq] at found
  obtain ⟨text,raw,document,_⟩ := req.source
  have eq : text = original.source := Except.ok.inj (raw.symm.trans (source ..))
  exact ⟨d,t,nEq,owner,found,eq ▸ document,req⟩

theorem Rechecked.window (h : Rechecked m n key text d t) :
    ∃ pre gap post, Region text d pre gap post ∧ t.source = definition t.unit gap :=
  h.valid.window (source ..)

theorem Rechecked.body (h : Rechecked m n key text d t) :
    ∃ typed, Intervals.Produced n.path t.unit d t.requirements typed ∧
      ∀ domain, Legal domain → (t.requirements.accepts domain ↔ typed.accepts domain) := by
  obtain ⟨_,_,_,_,_,fn,b,c,accepted⟩ := h.valid.source
  obtain ⟨typed,p⟩ := Intervals.produced c accepted
  exact ⟨typed,p,fun _ => p.domains⟩

end ViveProofs.Inference.Package.Archive
