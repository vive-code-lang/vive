-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Physical.Nominal.Inventory
import ViveProofs.CoreSyntax.Physical.Nominal.Collector
import ViveProofs.CoreSyntax.Linked.Source

/-! Every linked record has a unique name and a declaration at the
    corresponding position in the inventory of original source headers. -/
namespace ViveProofs.CoreSyntax.Physical.Nominal
open Vive.Source (Module)
open Vive.Frontend (RecordHeader RecordSource declarations locatedRecord)
open Vive.Core (TypeScope Record)
open Types (Each)
open Linked (Plan)

def Produced (scope : TypeScope) (path : String) (ln : RecordHeader) (out : Record) :=
  ∃ raw, Source path ln raw ∧ Read scope raw out

theorem Produced.unique (a : Produced scope path ln x) (b : Produced scope path ln y) : x = y := by
  obtain ⟨i,one,p⟩ := a
  obtain ⟨j,two,q⟩ := b
  cases Except.ok.inj ((header_iff.mpr one).2.symm.trans (header_iff.mpr two).2)
  exact Except.ok.inj (p.parse.symm.trans q.parse)

structure Collection (scope : TypeScope) (rows : List (String × RecordHeader)) (rs : List Record) : Prop where
  each : Each (fun row => Produced scope row.1 row.2) rows rs
  names : (rs.map Record.name).Nodup

private theorem compose {rows : List (String × RecordHeader)}
    (hs : Each (fun row raw => Source row.1 row.2 raw) rows raw) (rs : Each (Read scope) raw records) :
    Each (fun row => Produced scope row.1 row.2) rows records := by
  induction hs generalizing records with
  | nil => cases rs; exact .nil
  | cons h _ ih =>
    cases rs with | cons r tail => exact .cons ⟨_,h,r⟩ (ih tail)

theorem selected (r : String × RecordHeader) : r ∈ rows ms ↔ ∃ m ∈ ms, ∃ d ∈ m.declarations.toList,
    Start d.header.words ∧ r = (m.file.getD "",locatedRecord (m.file.getD "") d) := by
  simp only [rows,Linked.HeaderRows.source,List.mem_flatMap,List.mem_map,member]
  constructor
  · rintro ⟨m,unit,_,⟨d,src,h,rfl⟩,rfl⟩; exact ⟨m,unit,d,src,h,rfl⟩
  · rintro ⟨m,unit,d,src,h,rfl⟩; exact ⟨m,unit,_,⟨d,src,h,rfl⟩,rfl⟩

theorem plan (h : Plan ms files scope out) : Collection scope.types (rows ms) out.program.records := by
  obtain ⟨raw,start,reads,distinct_⟩ := vocabulary h.types
  change (files.flatMapM fun f => (get f).mapM (readHeader f.path)) = .ok raw at start
  rw [Linked.HeaderRows.flat,Linked.HeaderRows.parsed get lines inventory h.sources,Types.each_iff] at start
  rw [h.records]
  refine ⟨compose (start.imp ?_) reads,distinct_names reads distinct_⟩
  intro row mem r hr
  obtain ⟨m,_,d,_,shape,rfl⟩ := (selected row).mp mem
  exact header_iff.mp ⟨shape,Linked.problem_iff.mp hr⟩

theorem collection (h : declarations ms = .ok out) : ∃ scope, Collection scope (rows ms) out.program.records := by
  obtain ⟨_,_,v,layout,ready⟩ := Linked.declarations_iff.mp h
  rw [←retained (Layouts.resolve layout)]
  exact ⟨v.types,plan ready⟩

def Issued (scope : TypeScope) (ms : List Module) (r : Record) :=
  ∃ m ∈ ms, ∃ d ∈ m.declarations.toList, Produced scope (m.file.getD "") (locatedRecord (m.file.getD "") d) r

theorem Collection.member_iff (c : Collection scope (rows ms) rs) : r ∈ rs ↔ Issued scope ms r := by
  constructor
  · intro mem
    obtain ⟨row,src,read⟩ := c.each.right mem
    obtain ⟨m,unit,d,decl,_,rfl⟩ := (selected row).mp src
    exact ⟨m,unit,d,decl,read⟩
  · rintro ⟨m,unit,d,decl,read⟩
    let row := (m.file.getD "",locatedRecord (m.file.getD "") d)
    obtain ⟨_,src,_⟩ := show Produced _ _ _ _ from read
    obtain ⟨other,mem,ok⟩ := c.each.left ((selected row).mpr ⟨m,unit,d,decl,(header_iff.mpr src).1,rfl⟩)
    rwa [ok.unique read] at mem

end ViveProofs.CoreSyntax.Physical.Nominal
