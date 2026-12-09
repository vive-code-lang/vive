-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.Original.Immediate
import ViveProofs.CoreSyntax.Ebnf.Nominal.Reference
import ViveProofs.CoreSyntax.Physical.Bytes.Linked

/-! The literal source row of a nominal, byte layout or method
    binding has the same EBNF derivation as its emitted header. -/
namespace ViveProofs.CoreSyntax.Ebnf.Original
open Grammar (Rules)
open Vive.Source (Module)
open Vive.Core (Record ByteFields MethodBinding)
open Vive.Frontend (declarations locatedLine)
open File.Immediate (Here here)
open File (standalone written)

def NominalSite (g : Rules) (text : String) (file : Option String) (m : Module) (item : Record) :=
  ∃ d ∈ m.declarations.toList, ∃ row scope, Here text file d row ∧
    Physical.Nominal.Produced scope (m.file.getD "") (Vive.Frontend.locatedRecord (m.file.getD "") d) item ∧
    Written g Nominal.nominal (written row ++ ["\n"])

def BindingSite (g : Rules) (text : String) (file : Option String) (m : Module) (b : MethodBinding) :=
  ∃ d ∈ m.declarations.toList, ∃ row scope, Here text file d row ∧
    Physical.Bindings.Binding scope (m.file.getD "") (locatedLine (m.file.getD "") d.header) b ∧
    Accepts g (.ref "storage-binding") (written row ++ ["\n"])

def ByteSite (g : Rules) (text : String) (file : Option String) (m : Module) (out : ByteFields) :=
  ∃ d ∈ m.declarations.toList, ∃ row, Here text file d row ∧ ByteRules.Checked g (written row) out

theorem nominal_site (ok : Nominal.Conforms g [m] records) (format : standalone text)
    (parse : Vive.Source.parse text file = .ok m) (member : item ∈ records) : NominalSite g text file m item := by
  obtain ⟨_,same,d,mem,scope,typed,grammar⟩ := ok.original member
  cases List.mem_singleton.mp same
  have single : ¬File.Immediate.Block d := by
    obtain ⟨_,src,_⟩ := typed
    exact nominal (Physical.Nominal.header_iff.mpr src).1
  obtain ⟨row,site⟩ := here format parse mem single
  rw [site.original.2.1] at grammar
  exact ⟨d,mem,row,scope,site,typed,grammar⟩

theorem binding_site (link : MethodRules g) (format : standalone text) (parse : Vive.Source.parse text file = .ok m)
    (raw : declarations [m] = .ok ds) (member : b ∈ ds.program.bindings) : BindingSite g text file m b := by
  obtain ⟨scope,all⟩ := Physical.Bindings.member_iff raw
  obtain ⟨_,same,d,mem,typed⟩ := (all b).mp member
  cases List.mem_singleton.mp same
  have single : ¬File.Immediate.Block d := by
    obtain ⟨_,_,_,_,words,_⟩ := typed
    exact plain (congrArg List.head? words) (.inl rfl)
  obtain ⟨row,site⟩ := here format parse mem single
  have grammar : Accepts g (.ref "storage-binding") (d.header.words ++ ["\n"]) := link.bound typed
  rw [site.original.2.1] at grammar
  exact ⟨d,mem,row,scope,site,typed,grammar⟩

theorem byte_site (link : ByteRules g) (format : standalone text) (parse : Vive.Source.parse text file = .ok m)
    (raw : declarations [m] = .ok ds) (member : layout ∈ ds.byteLayouts) : ByteSite g text file m layout := by
  obtain ⟨_,same,d,mem,typed⟩ := (Physical.Bytes.member_iff raw).mp member
  cases List.mem_singleton.mp same
  have single : ¬File.Immediate.Block d := by
    obtain ⟨_,_,words,_⟩ := typed
    exact plain (congrArg List.head? words) (.inr rfl)
  obtain ⟨row,site⟩ := here format parse mem single
  rw [site.original.2.1] at typed
  exact ⟨d,mem,row,site,link.bytefields_iff.mp (Physical.Bytes.bytefields_iff.mpr typed)⟩

end ViveProofs.CoreSyntax.Ebnf.Original
