-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Composition.Decision
import ViveProofs.CoreSyntax.Ebnf.Provider.Reference
import ViveProofs.CoreSyntax.Ebnf.Maps.Reference
import ViveProofs.CoreSyntax.Composition.Nominal
import ViveProofs.CoreSyntax.Composition.Rows

/-! Each immediate Core declaration has an original Unicode token
    sequence and the corresponding storage-grammar derivation. -/
namespace ViveProofs.CoreSyntax.Composition
open Ebnf (Reference methodStart)
open Vive.Core (TypeScope declaredProc)
open Vive.Source (Declaration)

def header (ws : List String) : Declaration := File.header {number := 1,content := .text ws}

def Provider (g : Grammar.Rules) (ws : List String) := ∃ b, Ebnf.Provider.Declaration g ws b

def provider (r : Reference md) (ws) : Decidable (Provider r.rules ws) := by
  let line : Vive.Source.Line := {number := 1, content := .text ws}
  let d := Ebnf.Provider.declared line
  letI := found d.foreignBinding (fun b => Ebnf.Provider.valid b) (fun _ => inferInstance)
  refine decidable_of_iff (Ebnf.Provider.starts ws ∧ ∃ b, d.foreignBinding = .ok b ∧ Ebnf.Provider.valid b) ?_
  exact ⟨fun ⟨a,b,read,v⟩ => ⟨b,(r.providerRules.declaration_iff line).mp ⟨a,read,v⟩⟩,
    fun ⟨b,h⟩ => let ⟨a,read,v⟩ := (r.providerRules.declaration_iff line).mpr h; ⟨a,b,read,v⟩⟩

def Method (g : Grammar.Rules) (ws : List String) := ∃ p n, Ebnf.MethodRules.Checked g (Vive.Source.visibleHeader ws) p n

def method (r : Reference md) (ws) : Decidable (Method r.rules ws) := by
  let d := header (Vive.Source.visibleHeader ws)
  let next (p : Vive.Source.Procedure) := ∃ n, declaredProc p.name = .ok n
  letI := found d.parseProcedure next (fun _ => existsOk _)
  refine decidable_of_iff (methodStart d.header.words ∧ ∃ p, d.parseProcedure = .ok p ∧ next p) ?_
  constructor
  · rintro ⟨head,p,read,n,name⟩
    exact ⟨p,n,(r.methods.checked_iff d).mp ⟨(Ebnf.methodStart_iff _).mp head,read,name⟩⟩
  · rintro ⟨p,n,h⟩
    obtain ⟨head,read,name⟩ := (r.methods.checked_iff d).mpr h
    exact ⟨(Ebnf.methodStart_iff _).mpr head,p,read,n,name⟩

private def fieldHeader (ws : List String) :=
  if ws.head? = some "pub" then ws.tail else ws

def Fields (g : Grammar.Rules) (ws : List String) := ∃ out, Ebnf.ByteRules.Checked g (fieldHeader ws) out

def fields (r : Reference md) (ws) : Decidable (Fields r.rules ws) :=
  test (Vive.Core.ByteFields.parse (fieldHeader ws)) (fun _ => r.bytes.bytefields_iff)

/-- Keep the original visibility marker in the grammatical derivation. -/
theorem Fields.original (r : Reference md) (h : Fields r.rules ws) :
    ∃ marker name lit groups, ws = marker ++ Ebnf.ByteRules.words name lit groups ∧
      Ebnf.Accepts r.rules (.ref "storage-bytefields") (marker ++ Ebnf.ByteRules.terminals name lit groups) := by
  obtain ⟨out,lit,groups,decl,note,syntax_,_⟩ := h
  unfold fieldHeader at decl
  split at decl
  · rename_i pub
    cases ws with
    | nil => contradiction
    | cons hd tail =>
      have eq := Option.some.inj pub
      refine ⟨["pub"],out.name,lit,groups,by simp_all,?_⟩
      exact r.bytes.notation_iff.mpr ⟨["pub"],lit,groups,out,rfl,.inr rfl,note⟩
  · exact ⟨[],out.name,lit,groups,decl,syntax_⟩

def Binding (g : Grammar.Rules) (scope : TypeScope) (path : String) (ln : Vive.Core.Line) :=
  ∃ out, Ebnf.Accepts g (.ref "storage-binding") (ln.words ++ ["\n"]) ∧ Physical.Bindings.Binding scope path ln out

def binding (r : Reference md) (scope : TypeScope) (path : String) (ln) :
    Decidable (Binding r.rules scope path ln) :=
  test (Vive.Frontend.readBinding scope.resolve path ln) (fun _ => r.methods.binding_iff scope)

def Immediate (cg : Grammar.Rules) (scope : TypeScope) (path : String) (ws : List String) :=
  Provider cg ws ∨ Method cg ws ∨ Fields cg ws ∨ Ebnf.Maps.Request cg ws ∨
  Binding cg scope path (locate path ws) ∨ Nominal cg scope path {toLine := locate path ws}

def immediate (r : Reference md) (scope : TypeScope) (path : String) (ws) :
    Decidable (Immediate r.rules scope path ws) :=
  letI := provider r ws
  letI := method r ws
  letI := fields r ws
  letI := Ebnf.Maps.requestDecision r.mapRules ws
  letI := binding r scope path (locate path ws)
  letI := nominalHeader r scope path {toLine := locate path ws}
  inferInstanceAs (Decidable (_ ∨ _ ∨ _ ∨ _ ∨ _ ∨ _))

def OneLine (g : Grammar.Rules) (scope : TypeScope) (path line : String) :=
  ∃ ws, Unicode.Sentence line.toList ws ∧ Immediate g scope path ws

def oneLine (r : Reference md) (scope : TypeScope) (path line : String) :
    Decidable (OneLine r.rules scope path line) :=
  letI := immediate r scope path (Vive.Source.tokens line)
  decidable_of_iff (Immediate r.rules scope path (Vive.Source.tokens line))
    ⟨fun h => ⟨_,(Unicode.tokens_iff line).mp rfl,h⟩,fun ⟨_,q,h⟩ => ((Unicode.tokens_iff line).mpr q).symm ▸ h⟩

end ViveProofs.CoreSyntax.Composition
