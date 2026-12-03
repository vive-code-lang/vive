-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.Original.Layout
import ViveProofs.CoreSyntax.Ebnf.Original.Method
import ViveProofs.CoreSyntax.Ebnf.Original.Procedures

/-! For a standalone physical file the emitted storage declarations
    and procedure headers have grammar derivations for their exact
    original Unicode rows, including the source intervals. -/
namespace ViveProofs.CoreSyntax.Ebnf
open Vive.Source (Module)
open Vive.Frontend (SourceDeclarations declarations)
open Vive.Core (Checked Result)
open Vive.Compiler (fromSource)
open File (standalone)
open Original (NominalSite BindingSite ByteSite MethodSite)

structure Sites (g : Grammar.Rules) (text : String) (file : Option String) (m : Module)
    (ds : SourceDeclarations) (out : Checked) : Prop where
  procedures : Ordinary.Headers g text file [m] m ds
  records : ∀ r ∈ out.records, NominalSite g text file m r
  bindings : ∀ b ∈ ds.program.bindings, BindingSite g text file m b
  bytes : ∀ layout ∈ ds.byteLayouts, ByteSite g text file m layout
  methods : ∀ d ∈ m.declarations.toList, MethodPrefix d.header.words → MethodSite g text file d ds.program.procs

theorem Reference.sites (r : Reference md) (format : standalone text) (parse : Vive.Source.parse text file = .ok m)
    (typed : declarations [m] = .ok ds) (check_ : Vive.Core.check ds.program = .ok out) :
    Sites r.rules text file m ds out :=
  ⟨r.headers format parse typed,fun _ mem => Original.nominal_site (r.nominalRules.conforms typed check_) format parse mem,
   fun _ mem => Original.binding_site r.methods format parse typed mem,
   fun _ mem => Original.byte_site r.bytes format parse typed mem,
   fun _ mem start => Original.method_site r.methods format parse typed mem start⟩

def Origin (g : Grammar.Rules) (text : String) (out : Checked) :=
  ∃ m ds, Vive.Source.parse text = .ok m ∧ declarations [m] = .ok ds ∧
    Vive.Core.check ds.program = .ok out ∧ Sites g text none m ds out

theorem Reference.original (r : Reference md) (format : standalone text) (ok : fromSource text = .ok out) :
    Origin r.rules text out := by
  obtain ⟨m,parse,ok⟩ := Header.bind_iff.mp ok
  obtain ⟨ds,typed,run⟩ := Header.bind_iff.mp ok
  exact ⟨m,ds,parse,typed,run,r.sites format parse typed run⟩

/-- The certificate includes all three compiler stages and their source sites. -/
def Reference.readOriginal (r : Reference md) (text : String) : Result {out : Checked // Origin r.rules text out} :=
  if form : standalone text then match ok : fromSource text with
    | .ok out => .ok ⟨out,r.original form ok⟩
    | .error why => .error why
  else .error "expected a standalone physical Core source"

end ViveProofs.CoreSyntax.Ebnf
