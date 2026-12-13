-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.Original.Reference

/-! At each one-line source site, associate the exact lexical
    words with the typed entity produced in the full import closure. -/
namespace ViveProofs.CoreSyntax.Ebnf.Original
open Vive.Source (Declaration)
open Vive.Source.Rows (Row)
open Vive.Frontend (SourceDeclarations declarations locatedLine)
open Vive.Core (Checked)
open File (written)
open File.Immediate (Here)

structure Issued (g : Grammar.Rules) (ds : SourceDeclarations) (out : Checked) (path : String)
    (d : Declaration) (row : Row) : Prop where
  nominal : Physical.Nominal.Start d.header.words →
    ∃ item ∈ out.records, ∃ scope, Physical.Nominal.Produced scope path (Vive.Frontend.locatedRecord path d) item ∧
      Written g Nominal.nominal (written row ++ ["\n"])
  binding : d.header.words.head? = some "bind" →
    ∃ b ∈ ds.program.bindings, ∃ scope, Physical.Bindings.Binding scope path (Vive.Frontend.locatedBinding path d) b ∧
      Accepts g (.ref "storage-binding") (written row ++ ["\n"])
  bytes : d.header.words.head? = some "bytefields" →
    ∃ layout ∈ ds.byteLayouts, ByteRules.Checked g (written row) layout
  method : MethodPrefix d.header.words → MethodAt g d ds.program.procs row

theorem issued (r : Reference md) (typed : declarations modules = .ok ds)
    (checked : Vive.Core.check ds.program = .ok out) (unit : m ∈ modules) (mem : d ∈ m.declarations.toList)
    (source : Here text file d row) : Issued r.rules ds out (m.file.getD "") d row := by
  let path := m.file.getD ""
  let line := locatedLine path d.header
  constructor
  · intro tag
    have all := r.nominalRules.conforms typed checked
    obtain ⟨scope,_,read,perm⟩ := all.source
    obtain ⟨item,in_,from_⟩ := read.each.left ((Physical.Nominal.selected _).mpr ⟨m,unit,d,mem,tag,rfl⟩)
    have syntax_ := all.header unit mem tag
    rw [nominal_words source tag] at syntax_
    exact ⟨item,perm.symm.subset in_,scope,from_,syntax_⟩
  · intro tag
    obtain ⟨scope,all⟩ := Physical.Bindings.collected typed
    let line := Vive.Frontend.locatedBinding path d
    have member : (path,line) ∈ Physical.Bindings.sourceRows modules := List.mem_flatMap.mpr
      ⟨m,unit,List.mem_map.mpr ⟨line,Linked.RowKind.binding.member.mpr ⟨d,mem,tag,rfl⟩,rfl⟩⟩
    obtain ⟨b,found,read⟩ := all.left member
    refine ⟨b,found,scope,read,?_⟩
    rw [←plain_words source tag (.inl rfl)]
    exact r.methods.bound read
  · intro tag
    have all := Physical.Bytes.collection typed
    have member : line ∈ modules.flatMap Physical.Bytes.lines :=
      List.mem_flatMap.mpr ⟨m,unit,Physical.Bytes.lines_member.mpr ⟨d,mem,tag,rfl⟩⟩
    obtain ⟨layout,found,read⟩ := all.entries.left member
    refine ⟨layout,found,?_⟩
    rw [←plain_words source tag (.inr rfl)]
    exact r.bytes.bytefields_iff.mp (Physical.Bytes.bytefields_iff.mpr read)
  · exact method_at r.methods source typed unit mem

end ViveProofs.CoreSyntax.Ebnf.Original
