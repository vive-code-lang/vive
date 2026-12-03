-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Operations.Calls

/-! The operation action grammar threads the set of introduced
locals. A call target is a qualified reference. A local binding
selects a single name and an unsigned operand. -/
namespace ViveProofs.Parser.Operations
open Vive.Surface (Token Cursor validName)
open Vive.Surface.Operations (Action)
open Vive.Surface.Operations.Reader (named action)
open Declarations (Name Claims Advancing)
open Std (HashSet)

inductive NamedAction (child : BodyRule) (lexical : Bool) (s : Cursor) : Action → Cursor → Prop
  | call (valid : validName (token s).text) (target : Path s n u) (op : (token u).text = "(")
      (rest : Call child lexical n u a t) : NamedAction child lexical s a t
  | local_ (valid : validName (token s).text) (name : Path s n u) (plain : lexical = false)
      (simple : n.text.contains '.' = false) (bind : (token u).text = ":=") (val : Word (advance u) (tok,z) t)
      (semi : (token t).text = ";") : NamedAction child lexical s (.localWord n z) (advance t)

def Builtin (lexical : Bool) (mark : String) (s : Cursor) :=
  lexical = false ∧ (token s).text = mark ∧ (token s 1).text = "("

inductive ActionForm (child : BodyRule) (lexical : Bool) (s : Cursor) : Action → Cursor → Prop
  | returned (kw : (token s).text = "return") (val : Return lexical (token s) (advance s) a u)
      (semi : (token u).text = ";") : ActionForm child lexical s a (advance u)
  | drop (start : Builtin lexical "drop" s) (name : Name (advance (advance s)) n u)
      (cl : (token u).text = ")") (semi : (token (advance u)).text = ";") :
      ActionForm child lexical s (.drop (token s) n) (advance (advance u))
  | exchange (start : Builtin lexical "exchange" s) (read : Exchange (token s) (advance s) a t) :
      ActionForm child lexical s a t
  | named (no : (token s).text ≠ "return") (notDrop : ¬ Builtin lexical "drop" s)
      (notExchange : ¬ Builtin lexical "exchange" s) (read : NamedAction child lexical s a t) :
      ActionForm child lexical s a t

def localName : Action → List String
  | .localWord n _ => [n.text]
  | _ => []

private theorem Return.noLocal (r : Return l site s a t) : localName a = [] := by cases r <;> rfl
private theorem Call.noLocal (r : Call child l site s a t) : localName a = [] := by cases r <;> rfl
private theorem Exchange.noLocal (r : Exchange site s a t) : localName a = [] := by cases r; rfl

@[local simp] private theorem claims_none : Claims seen [] used ↔ seen = used :=
  ⟨fun h => by cases h; rfl,fun h => h ▸ .nil⟩

@[local simp] private theorem claims_one : Claims seen [x] used ↔ seen.contains x = false ∧ seen.insert x = used := by
  constructor
  · intro h; cases h with | cons fresh tail => exact ⟨fresh,claims_none.mp tail⟩
  · rintro ⟨fresh,rfl⟩; exact .cons fresh .nil

theorem named_iff : Reads (named lexical seen child) s (a,used) t ↔ NamedAction (Reads child) lexical s a t ∧
    Claims seen (localName a) used := by
  simp [named,reference_iff,call_iff,word_iff,reads_ite,Prod.exists,and_assoc,exists_and_left]
  constructor
  · rintro ⟨valid,n,u,name,(⟨op,x,call,rfl,eq⟩ | ⟨_,bind,plain,simple,fresh,tok,z,v,value,semi,rfl,updated,rfl⟩)⟩
    · exact ⟨.call valid name op call,by simp [call.noLocal,eq]⟩
    · exact ⟨.local_ valid name plain simple bind value semi,claims_one.mpr ⟨fresh,updated⟩⟩
  · rintro ⟨form,unique_⟩
    cases form with
    | call valid name op call => exact ⟨valid,_,_,name,.inl ⟨op,_,call,rfl,by simpa [call.noLocal] using unique_⟩⟩
    | local_ valid name plain simple bind val semi =>
      obtain ⟨fresh,eq⟩ := claims_one.mp unique_
      exact ⟨valid,_,_,name,.inr ⟨by simp [bind],bind,plain,simple,fresh,_,_,_,val,semi,rfl,eq,rfl⟩⟩

theorem action_iff : Reads (action lexical seen child) s (a,used) t ↔
    ActionForm (Reads child) lexical s a t ∧ Claims seen (localName a) used := by
  have after : token (advance s) = token s 1 := token_advance ..
  simp [action,return_iff,exchange_iff,Declarations.name_iff,-reads_identifier,reads_ite,named_iff,
    and_assoc,exists_and_left,after]
  constructor
  · rintro (⟨no,(⟨raw,kw,op,n,u,name,cl,semi,rfl,rfl,eq⟩ | ⟨nd,rest⟩)⟩ | ⟨kw,a,u,val,semi,rfl,rfl,eq⟩)
    · exact ⟨.drop ⟨raw,kw,op⟩ name cl semi,claims_none.mpr eq⟩
    · rcases rest with ⟨raw,kw,op,a,read,rfl,eq⟩ | ⟨ne,read,claims⟩
      · exact ⟨.exchange ⟨raw,kw,op⟩ read,by simp [read.noLocal,eq]⟩
      · exact ⟨.named no (by simpa [Builtin] using nd) (by simpa [Builtin] using ne) read,claims⟩
    · exact ⟨.returned kw val semi,by simp [val.noLocal,eq]⟩
  · rintro ⟨form,claims⟩
    cases form with
    | returned kw val semi =>
      exact .inr ⟨kw,_,_,val,semi,rfl,rfl,by simpa [val.noLocal] using claims⟩
    | drop start name cl semi =>
      obtain ⟨raw,kw,op⟩ := start
      exact .inl ⟨by simp [kw],.inl ⟨raw,kw,op,_,_,name,cl,semi,rfl,rfl,claims_none.mp claims⟩⟩
    | exchange ex read =>
      obtain ⟨raw,kw,op⟩ := ex
      exact .inl ⟨by simp [kw],.inr ⟨by simp [kw],.inl ⟨raw,kw,op,_,read,rfl,by simpa [read.noLocal] using claims⟩⟩⟩
    | named no nd ne read =>
      exact .inl ⟨no,.inr ⟨by simpa [Builtin] using nd,.inr ⟨by simpa [Builtin] using ne,read,claims⟩⟩⟩

theorem NamedAction.span (h : NamedAction child lex s a t) (move : Advancing child) : Span s t := by
  cases h with
  | call _ target _ rest => exact target.span.1.trans (rest.span move)
  | local_ _ n _ _ _ v => exact ((n.span.1.trans .advance).trans v.span).trans .advance

theorem ActionForm.span (h : ActionForm child lex s a t) (move : Advancing child) : Span s t := by
  cases h with
  | returned _ val _ => exact (Span.advance.trans val.span).trans .advance
  | drop _ name => exact (((Span.advance.trans .advance).trans name.span).trans .advance).trans .advance
  | exchange _ read => exact Span.advance.trans read.span
  | named _ _ _ read => exact read.span move

theorem NamedAction.map (h : NamedAction raw lex s a t) (f : ∀ s xs t, raw s xs t → rule s xs t) :
    NamedAction rule lex s a t := by
  cases h with
  | call v n op read => exact .call v n op (read.map f)
  | local_ v n p simple bind val semi => exact .local_ v n p simple bind val semi

theorem ActionForm.map (h : ActionForm raw lex s a t) (f : ∀ s xs t, raw s xs t → rule s xs t) :
    ActionForm rule lex s a t := by
  cases h with
  | returned kw val semi => exact .returned kw val semi
  | drop start n cl semi => exact .drop start n cl semi
  | exchange start read => exact .exchange start read
  | named no nd ne read => exact .named no nd ne (read.map f)

end ViveProofs.Parser.Operations
