-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.Ordinary.Header
import ViveProofs.CoreSyntax.Ebnf.Reference
import ViveProofs.CoreSyntax.File.Immediate.Loaded

/-! The original procedure intervals of a successfully linked file
    carry their generic storage headers and all three ordinary
    clause derivations under the maintained Core reference. -/
namespace ViveProofs.CoreSyntax.Ebnf
open Vive.Source (Declaration Module)
open Vive.Frontend (SourceDeclarations declarations)
open Linked (AuthoredWorker)
open Grammar (Rules)

namespace Ordinary

def Located (text : String) (file : Option String) (d : Declaration) :=
  ∃ rows stop, File.Document text rows stop ∧ File.Site file rows d

def Headers (g : Rules) (text : String) (file : Option String) (ms : List Module) (m : Module) (ds : SourceDeclarations) :=
  ∃ v, ∀ d ∈ m.declarations.toList, Prefix d → Located text file d ∧ ∃ p ∈ ds.program.procs,
    ∃ w : AuthoredWorker ms v m d p, Nonempty (HeaderProof g d.header.words w.original)

theorem headers (r : Reference md) (typed : declarations ms = .ok ds) (has : m ∈ ms)
    (intervals : ∀ d ∈ m.declarations.toList, File.ProcedureBlock d → Located text file d) :
    Headers r.rules text file ms m ds := by
  obtain ⟨v,workers⟩ := Linked.declarations_prepared typed
  refine ⟨v,fun d mem prefix_ => ?_⟩
  obtain ⟨rows,stop,doc,site⟩ := intervals d mem prefix_.physical.block
  have canonical : Linked.Canonical d := by
    intro src h
    refine ⟨?_,Linked.lexical_fields (literal site h).1⟩
    obtain ⟨_,_,_,_,_,_,interval,_⟩ := site
    simp [Vive.Frontend.Layouts.protectedRoles,interval.labels]
  obtain ⟨p,res,⟨w⟩⟩ := workers _ has d mem prefix_.physical canonical
  exact ⟨⟨rows,stop,doc,site⟩,p,res,w,r.ordinarySyntax.checked r.methods w prefix_ (literal site w.opening)⟩

end Ordinary

theorem Reference.headers (r : Reference md) (format : File.standalone text) (parse : Vive.Source.parse text file = .ok m)
    (typed : declarations [m] = .ok ds) : Ordinary.Headers r.rules text file [m] m ds :=
  Ordinary.headers r typed List.mem_cons_self (fun _ => File.procedure_site format parse)

theorem Reference.loaded_headers (r : Reference md) (format : File.Immediate.originalFile files path text)
    (parse : files.moduleAt path text = .ok m) (typed : declarations ms = .ok ds) (has : m ∈ ms) :
    Ordinary.Headers r.rules text (some path) ms m ds :=
  Ordinary.headers r typed has (fun _ => File.Immediate.loaded_procedure format parse)

end ViveProofs.CoreSyntax.Ebnf
