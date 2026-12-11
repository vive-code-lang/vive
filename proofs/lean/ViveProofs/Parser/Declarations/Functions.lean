-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Declarations.Balance
import ViveProofs.Parser.Declarations.Definitions

/-! Ordinary function declarations. The lexical-operation dispatch
uses a balanced lookahead before parsing the first parameter. The
ordinary path reads a signature and one of its allowed endings. -/
namespace ViveProofs.Parser.Declarations
open Vive.Surface (Cursor Token ModuleRole FunctionDecl)
open Vive.Surface.Parser (functionDecl forwarded lexicalOperation lexicalTail operationTail)
open Grammar (Rule Rules Supplies)
open Grammar.Rule (ref literal optional)
local infixr:60 " ⋅ " => Rule.seq

inductive Routes (binders : Array Token) (s : Cursor) : Bool → Prop
  | immediate (no : binders ≠ #[] ∨ (token s).text ≠ "(") : Routes binders s false
  | after (empty : binders = #[]) (op : (token s).text = "(") (close : Extent "(" ")" s n) :
      Routes binders s (s.tokens[n]?.any (·.text == "="))

theorem route_iff : Reads (lexicalOperation bs) s b t ↔ Routes bs s b ∧ s = t := by
  simp [lexicalOperation,balancedEnd_iff,reads_ite,and_assoc,exists_and_left]
  constructor
  · rintro (⟨empty,op,n,cl,rfl,rfl⟩ | ⟨no,rfl,rfl⟩)
    · exact ⟨.after empty op cl,rfl⟩
    · by_cases e : bs = #[]
      · exact ⟨.immediate (.inr (no e)),rfl⟩
      · exact ⟨.immediate (.inl e),rfl⟩
  · rintro ⟨h,rfl⟩
    cases h with
    | immediate no => exact .inr ⟨by rcases no with h | h <;> simp_all,rfl,rfl⟩
    | after empty op close => exact .inl ⟨empty,op,_,close,rfl,rfl⟩

def Ordinary (f : FunctionDecl) : Prop :=
  match f.body with
  | .provider .. | .signature | .statements .. => True
  | _ => False

inductive Procedure (forms : BodyRules) (pub : Bool) (role : ModuleRole) (s : Cursor) : FunctionDecl → Cursor → Prop
  | ordinary (normal : (token s).text ≠ "=") (binders : Binders role s bs u)
      (route : Routes bs u false) (header : Signature pub role bs u f v)
      (tail : Definition forms f v out t) : Procedure forms pub role s out t

theorem Procedure.ordinaryBody (p : Procedure forms pub role s f t) : Ordinary f := by
  obtain ⟨_,_,_,sig,tail⟩ := p
  cases tail <;> cases sig <;> trivial

private theorem operation_special (plain : Ordinary f) : ¬ Reads (operationTail start) s f t := by
  have impossible (xs : Array Token) : ({body := .operation xs} : FunctionDecl) ≠ f := by
    intro eq; subst f; exact plain
  simp [operationTail,reads_ite,impossible]

private theorem lexical_special (plain : Ordinary f) : ¬ Reads (lexicalTail start) s f t := by
  simp [lexicalTail,operation_special plain]

private theorem forwarded_special (plain : Ordinary f) : ¬ Reads (forwarded start) s f t := by
  have impossible (target : Token) (xs : Array (Token × Vive.Surface.Expr)) :
      ({body := .forwarding target xs} : FunctionDecl) ≠ f := by
    intro eq; subst f; exact plain
  simp [forwarded,operation_special plain,reads_ite,impossible]

theorem procedure_iff (plain : Ordinary f) : Reads (functionDecl pub start role) s f t ↔ Procedure parserBodies pub role s f t := by
  simp [functionDecl,forwarded_special plain,lexical_special plain,route_iff,signature_iff,definition_iff,
    binders_iff,and_assoc,exists_and_left]
  constructor
  · rintro ⟨normal,bs,u,bs_,route,g,v,sig,tail⟩
    exact .ordinary normal bs_ route sig tail
  · rintro ⟨normal,bs_,route,sig,tail⟩
    exact ⟨normal,_,_,bs_,route,_,_,sig,tail⟩

theorem procedure_exact : Reads (functionDecl pub start role) s f t ∧ Ordinary f ↔ Procedure parserBodies pub role s f t :=
  ⟨fun ⟨ok,r⟩ => (procedure_iff r).mp ok, fun p => ⟨(procedure_iff p.ordinaryBody).mpr p,p.ordinaryBody⟩⟩

theorem Procedure.span (p : Procedure parserBodies pub role s f t) : Span s t := by
  obtain ⟨_,bs,_,sig,tail⟩ := p
  have header := bs.span.trans sig.span
  exact header.trans tail.span

private def functionShape (ending : Rule) :=
  Rule.token "IDENT" ⋅ optional (ref "parameters") ⋅ valueSignatureShape ⋅ ending

def packageShape := optional (literal "pub") ⋅ Rule.token "IDENT" ⋅ packageSignatureShape ⋅ literal ";"

private def tailShapes := endings.map fun r => ("function",functionShape r)
def functionShapes := signatureShapes ++ (bindingShapes ++ (("package-signature",packageShape) :: tailShapes))

theorem Procedure.syntax (p : Procedure parserBodies pub role u f t) (ordinary : role ≠ .interface)
    (name : LocatedName s n u) (blocks : Blocks g u) (ok : Supplies g functionShapes) (plain : PlainNames s) :
    Syntax g (ref "function") s t := by
  obtain ⟨_,bind,_,sig,finish⟩ := p
  obtain ⟨header,forms⟩ := Grammar.supplies_append.mp ok
  obtain ⟨core,endings_⟩ := Grammar.supplies_append.mp forms
  have before := plain.span name.span
  have params := before.span bind.span
  obtain ⟨tail,mem,last⟩ := finish.syntax (blocks.at_ (bind.span.trans sig.span)) core (params.span sig.span)
  have binder := bind.syntax (signature_rules header).1 before
  have h := sig.syntax ordinary header params
  have allowed : Grammar.Grants g "function" (functionShape tail) := endings_ "function" (functionShape tail)
    (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨tail,mem,rfl⟩))
  exact ((name.syntax plain).seq (binder.seq (h.seq last))).grant allowed

theorem Procedure.package (p : Procedure parserBodies pub .interface u f t) (bare : f.body = .signature)
    (public_ : Syntax g (optional (literal "pub")) base s) (name : LocatedName s n u)
    (ok : Supplies g functionShapes) (plain : PlainNames s) :
    Syntax g (ref "package-signature") base t := by
  obtain ⟨_,bind,_,sig,finish⟩ := p
  cases bind with
  | single => contradiction
  | absent =>
    obtain ⟨header,forms⟩ := Grammar.supplies_append.mp ok
    have h := sig.package header (plain.span name.span)
    have allowed : Grammar.Grants g "package-signature" packageShape := (Grammar.supplies_append.mp forms).2 "package-signature" packageShape (by simp)
    exact (public_.seq ((name.syntax plain).seq (h.seq (finish.bare bare)))).grant allowed

end ViveProofs.Parser.Declarations
