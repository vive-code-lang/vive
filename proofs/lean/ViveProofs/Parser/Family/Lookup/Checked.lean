-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Lookup.Readback
import ViveProofs.Parser.Family.Pass.Origin

/-! Connect the producer and the selected graph. For a certified
    procedure, its observed reference result is determined by the
    exact byte and tag pairs used to prepare the search tables. -/
namespace ViveProofs.Parser.Family
open Vive
open Vive.Surface.Frame.CodeLookup
open Vive.Core.Result (bind_ok)
open Grammar.Lexical (Name)
namespace Lookup
open Codes.Lookup (Certificate Input Returns Origin)

def Built (cert : Certificate files root) (result : List String) (ks : List Key) :=
  let o := cert.source
  ∃ r d, Prepared (Source.codeParts o.doc.header.words).1 r ∧ r.operation = o.name ∧ r.field = o.field ∧
    Labels o.doc o.field o.group.members.toList ks ∧ Library ks.toArray d ∧ result = emitted o.doc r ks d

theorem Built.aligned {cert : Certificate files root} (h : Built cert result ks) :
    Aligned cert.source.doc cert.source.field cert.source.group.members.toList ks := by
  obtain ⟨_,_,_,_,_,labels,_⟩ := h
  have filled := original_present cert.source
  have g := cert.source.indexed
  exact labels.aligned g.numbered filled (numbering_of_valid g labels filled cert.valid)

theorem Built.hit_iff {cert : Certificate files root} (h : Built cert result ks) (a : Input) (tag : UInt64) :
    Returns cert.selected.graph cert.proc a (some tag) ↔ (a.data.toArray,tag.toNat) ∈ ks :=
  (cert.kernel.returns_iff a).trans (h.aligned.query_iff cert.source.indexed cert.valid)

theorem Built.refuses_iff {cert : Certificate files root} (h : Built cert result ks) (a : Input) :
    Returns cert.selected.graph cert.proc a none ↔ a.data.toArray ∉ ks.map Prod.fst := by
  rw [cert.refuses_iff]
  constructor
  · intro absent mem
    obtain ⟨⟨_,tag⟩,item,rfl⟩ := List.mem_map.mp mem
    obtain ⟨name,mem,eq⟩ := h.aligned.member_iff.mp item
    exact absent _ _ ⟨_,cert.source.indexed.numbered,mem⟩ eq
  · intro absent name i hit same
    obtain ⟨es,n,mem⟩ := hit
    rw [n.unique cert.source.indexed.numbered] at mem
    exact absent (List.mem_map.mpr ⟨(a.data.toArray,i),h.aligned.member_iff.mpr ⟨name,mem,same⟩,rfl⟩)

theorem built_iff (cert : Certificate files root) :
    Expansion cert.source.doc result ↔ ∃ ks, Built cert result ks := by
  constructor
  · rintro ⟨r,ks,d,h,⟨es,n,labels⟩,lib,eq⟩
    obtain ⟨op,f⟩ := h.selector cert.source.header
    rw [f,n.unique cert.source.indexed.numbered] at labels
    exact ⟨ks,r,d,h,op,f,labels,lib,eq⟩
  · rintro ⟨ks,r,d,h,_,f,labels,lib,eq⟩
    exact ⟨r,ks,d,h,⟨_,cert.source.indexed.numbered,f.symm ▸ labels⟩,lib,eq⟩

theorem certified_iff (cert : Certificate files root) :
    expand cert.proc.decl.origin (cert.source.text.splitOn "\n").toArray cert.source.index = .ok result ↔
      ∃ ks, Built cert result.toList ks := (source_iff (header_live cert.source)).trans (built_iff cert)

end Lookup

namespace Pass
open Codes.Lookup (Certificate)

theorem Document.worker (h : Document path text deps p lines es last codes) (at_ : e ∈ es) (pick : e.cause = .lookup rs)
    (cert : Certificate files root) (same : Lookup.block path lines e.first = cert.source.doc) :
    ∃ keys, Lookup.Built cert rs keys := by
  obtain ⟨exp,_⟩ := h.lookup at_ pick
  rw [same] at exp
  exact (Lookup.built_iff cert).mp exp

end Pass

end ViveProofs.Parser.Family
