-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.Original.Immediate
import ViveProofs.CoreSyntax.Ebnf.Original.MethodName

/-! A method’s physical source line supplies both its complete
    signature derivation and its resolved declaration identity. -/
namespace ViveProofs.CoreSyntax.Ebnf.Original
open Grammar (Rules)
open File.Immediate (Here here)
open File (standalone written)
open Vive.Core (Proc)
open Vive.Source (Declaration)

def MethodAt (g : Rules) (d : Declaration) (ps : List Proc) (row : Vive.Source.Rows.Row) :=
  ∃ sig n, d.procedure = some sig ∧ MethodRules.Checked g d.header.words sig n ∧
    Vive.Source.sourceHeader d.header.words = written row ∧ ∃ p ∈ ps, MethodIdentity n p

def MethodSite (g : Rules) (text : String) (file : Option String) (d : Declaration) (ps : List Proc) :=
  ∃ row, Here text file d row ∧ MethodAt g d ps row

theorem method_at (link : MethodRules g) (pos : Here text file d row)
    (typed : Vive.Frontend.declarations ms = .ok ds) (unit : m ∈ ms) (mem : d ∈ m.declarations.toList)
    (start : MethodPrefix d.header.words) : MethodAt g d ds.program.procs row := by
  have signed := method start
  obtain ⟨sig,stored,frame⟩ := pos.signature signed
  let first := File.header d.header
  rw [←pos.normalized] at frame
  have initial := (Header.declared_iff (d := first) rfl).mpr frame
  have token := token_of_method (d := first) start initial
  obtain ⟨p,pub,n,name,id⟩ := method_published typed unit mem token
  have valid : d.header.words.take 2 ≠ ["private","private"] := by
    obtain ⟨hidden,_,eq⟩ := start
    cases hidden <;> simp [eq,ProcedureLine.visibility]
  refine ⟨sig,n,stored,?_,pos.spelled valid,p,pub,id⟩
  exact (link.checked_iff first).mp ⟨start,initial,Types.declaredProc_iff.mpr name⟩

theorem method_site (link : MethodRules g) (format : standalone text) (parse : Vive.Source.parse text file = .ok m)
    (typed : Vive.Frontend.declarations [m] = .ok ds) (mem : d ∈ m.declarations.toList) (start : MethodPrefix d.header.words) :
    MethodSite g text file d ds.program.procs := by
  obtain ⟨row,pos⟩ := here format parse mem (method start).single
  exact ⟨row,pos,method_at link pos typed (List.mem_singleton_self _) mem start⟩

end ViveProofs.CoreSyntax.Ebnf.Original
