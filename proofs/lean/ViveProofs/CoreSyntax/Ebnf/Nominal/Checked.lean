-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Load
import Vive.Core.Check.Provenance
import ViveProofs.CoreSyntax.Ebnf.Nominal.Declaration

/-! Successful source linking and Core checking supply the actual
    declaration guards. The checked inventory can be reordered by
    layout dependencies while retaining every original source header. -/
namespace ViveProofs.CoreSyntax.Ebnf.Nominal
open Physical.Nominal (collection rows Issued)
open Vive.Core (check Record)
open Vive.Source (Module)
open Vive.Frontend (declarations)

structure Conforms (g : Grammar.Rules) (ms : List Module) (records : List Record) : Prop where
  grammar : ∀ row ∈ rows ms, Written g nominal (row.2.words ++ ["\n"])
  source : ∃ scope ordered, Physical.Nominal.Collection scope (rows ms) ordered ∧ records.Perm ordered

theorem checked (ok : check p = .ok out) (mem : r ∈ p.records) : Approved r := by
  obtain ⟨unit,read,_⟩ := Vive.Core.check_prepared ok
  obtain ⟨src,_,same,_,h⟩ := Vive.Core.Admission.prepared_records read
  exact approved h (same.symm ▸ mem)

theorem Rules.conforms (r : Rules g) (input : declarations modules = .ok ds) (check_ : check ds.program = .ok out) :
    Conforms g modules out.records := by
  obtain ⟨scope,products⟩ := collection input
  refine ⟨?_,scope,_,products,Vive.Core.check_records check_⟩
  intro row m
  obtain ⟨item,found,source⟩ := products.each.left m
  exact r.written source (checked check_ found)

theorem Rules.compiler (r : Rules g) (ok : Vive.Compiler.check modules = .ok out) :
    Conforms g modules out.records := by
  unfold Vive.Compiler.check at ok
  obtain ⟨ds,read,run⟩ := Header.bind_iff.mp ok
  exact r.conforms read run

theorem Rules.fromFiles (r : Rules g) (ok : Vive.Compiler.fromFiles files = .ok out) :
    ∃ modules, files.modules = .ok modules ∧ Conforms g modules out.records := by
  obtain ⟨modules,read,run⟩ := Header.bind_iff.mp ok
  exact ⟨modules,read,r.compiler run⟩

theorem Rules.fromSource (r : Rules g) (ok : Vive.Compiler.fromSource text = .ok out) :
    ∃ m, Vive.Source.parse text = .ok m ∧ Conforms g [m] out.records := by
  obtain ⟨m,read,run⟩ := Header.bind_iff.mp ok
  exact ⟨m,read,r.compiler run⟩

theorem Conforms.header (h : Conforms g ms records) (unit : m ∈ ms) (row : d ∈ m.declarations.toList)
    (start : Physical.Nominal.Start d.header.words) : Written g nominal (d.header.words ++ ["\n"]) :=
  h.grammar _ ((Physical.Nominal.selected _).mpr ⟨m,unit,d,row,start,rfl⟩)

private theorem size (entries : Types.Each p xs ys) : ys.length = xs.length := by
  induction entries <;> simp_all

theorem Conforms.count (h : Conforms g ms records) : records.length = (rows ms).length := by
  obtain ⟨_,_,src,order⟩ := h.source
  exact order.length_eq.trans (size src.each)

theorem Conforms.original (h : Conforms g ms records) (member : item ∈ records) :
    ∃ m ∈ ms, ∃ d ∈ m.declarations.toList, ∃ scope,
      Physical.Nominal.Produced scope (m.file.getD "") (Vive.Frontend.locatedLine (m.file.getD "") d.header) item ∧
      Written g nominal (d.header.words ++ ["\n"]) := by
  obtain ⟨scope,_,c,order⟩ := h.source
  obtain ⟨m,unit,d,row,raw,src,typed⟩ := c.member_iff.mp (order.subset member)
  exact ⟨m,unit,d,row,scope,⟨raw,src,typed⟩,h.header unit row (Physical.Nominal.header_iff.mpr src).1⟩

end ViveProofs.CoreSyntax.Ebnf.Nominal
