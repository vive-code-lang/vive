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

def MethodSite (g : Rules) (text : String) (file : Option String) (d : Declaration) (ps : List Proc) :=
  ∃ row sig n, Here text file d row ∧ d.procedure = some sig ∧
    MethodRules.Checked g (written row) sig n ∧ ∃ p ∈ ps, MethodIdentity n p

theorem method_site (link : MethodRules g) (format : standalone text) (parse : Vive.Source.parse text file = .ok m)
    (typed : Vive.Frontend.declarations [m] = .ok ds) (mem : d ∈ m.declarations.toList) (start : MethodPrefix d.header.words) :
    MethodSite g text file d ds.program.procs := by
  have signed := method start
  obtain ⟨row,pos⟩ := here format parse mem signed.single
  obtain ⟨sig,stored,frame⟩ := pos.signature signed
  let first := File.header d.header
  have words : d.header.words = written row := congrArg Vive.Source.Line.words pos.original.2.1
  rw [←words] at frame
  have initial := (Header.declared_iff (d := first) rfl).mpr frame
  have token := token_of_method (d := first) start initial
  obtain ⟨p,pub,n,name,id⟩ := method_published typed (List.mem_singleton_self _) mem token
  refine ⟨row,sig,n,pos,stored,?_,p,pub,id⟩
  rw [←words]
  exact (link.checked_iff first).mp ⟨start,initial,Types.declaredProc_iff.mpr name⟩

end ViveProofs.CoreSyntax.Ebnf.Original
