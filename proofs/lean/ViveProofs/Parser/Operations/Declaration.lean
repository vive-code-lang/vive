-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Operations.Bodies
import ViveProofs.Parser.Declarations.Items

/-! Consuming an operation declaration from its retained token slice.
Lexical inputs require a success and a refusal continuation. The root
retains its selected provider and the form of its nested action tree. -/
namespace ViveProofs.Parser.Operations
open Vive.Surface (Token Cursor)
open Vive.Surface.Operations (Input Action Form)
open Vive.Surface.Operations.Reader (Arms incomingList alternatives declaration classification nestedAction)
open Declarations (Visibility Name)

abbrev Parsed := Vive.Surface.Operations.Syntax

inductive IncomingList (s : Cursor) : Bool → Array Input → Cursor → Prop
  | absent (no : (token s).text ≠ "(") : IncomingList s false #[] s
  | given (op : (token s).text = "(") (read : IncomingRoles s extra t) : IncomingList s true extra t

inductive Alternatives (lexical : Bool) (s : Cursor) : Vive.Surface.Operations.Reader.Arms → Cursor → Prop
  | success (raw : lexical = false) (ok : Body lexical false s yes u) (no : (token u).text ≠ "else") :
      Alternatives lexical s (some yes,none) u
  | refusal (raw : lexical = false) (alt : (token s).text = "else") (err : Body lexical false (advance s) no t) :
      Alternatives lexical s (none,some no) t
  | both (ok : Body lexical false s yes u) (alt : (token u).text = "else") (err : Body lexical false (advance u) no t) :
      Alternatives lexical s (some yes,some no) t

def Structured (actions : Option (Array Action)) : Prop :=
  ∃ xs, actions = some xs ∧ ∃ a ∈ xs, nestedAction a

inductive Kind : Bool → Option (Array Action) → Option (Array Action) → Form → Prop
  | lexical : Kind true yes no .lexical
  | branch (plain : ¬Structured yes ∧ ¬Structured no) : Kind false yes no .branch
  | tree (nested : Structured yes ∨ Structured no) : Kind false yes no .tree

inductive Declaration (s : Cursor) : Parsed → Cursor → Prop
  | declared (vis : Visibility s public_ u) (name : Name u n v) (params : IncomingList v lexical extra w)
      (eq : (token w).text = "=") (target : Path (advance w) provider x)
      (values : BoundWords x args y) (branches : Alternatives lexical y (yes,no) t) (kind : Kind lexical yes no form) :
      Declaration s ⟨n,provider,args,extra,yes,no,form⟩ t

theorem incomingList_iff : Reads incomingList s (lex,extra) t ↔ IncomingList s lex extra t := by
  simp [incomingList,inputs_iff,reads_ite,and_assoc,exists_and_left]
  constructor
  · rintro (⟨op,roles,rfl⟩ | ⟨no,rfl,rfl,rfl⟩)
    · exact .given op roles
    · exact .absent no
  · intro h
    cases h with
    | absent no => exact .inr ⟨no,rfl,rfl,rfl⟩
    | given op roles => exact .inl ⟨op,roles,rfl⟩

theorem Body.starts (b : Body lex nested s acts t) : (token s).text = "{" := by
  cases b.layer; assumption

theorem alternatives_iff : Reads (alternatives lex name target) s pair t ↔ Alternatives lex s pair t := by
  simp [alternatives,body_iff,reads_ite,and_assoc,exists_and_left]
  constructor
  · rintro (⟨_,yes,u,ok,(⟨no,raw,rfl,rfl⟩ | ⟨alt,no,err,rfl⟩)⟩ | ⟨_,alt,no,v,err,raw,rfl,rfl⟩)
    · exact .success raw ok no
    · exact .both ok alt err
    · exact .refusal raw alt err
  · intro h
    cases h with
    | success raw ok no => exact .inl ⟨ok.starts,_,_,ok,.inl ⟨no,raw,rfl,rfl⟩⟩
    | both ok alt err => exact .inl ⟨ok.starts,_,_,ok,.inr ⟨alt,_,err,rfl⟩⟩
    | refusal raw alt err => exact .inr ⟨by simp [alt],alt,_,_,err,raw,rfl,rfl⟩

private theorem structured_iff : (xs : Option (Array Action)).any (·.any nestedAction) ↔ Structured xs := by
  cases xs <;> simp [Structured,←Array.any_toList,-Array.any_eq_true]

theorem kind_iff : classification lexical yes no = form ↔ Kind lexical yes no form := by
  have structured : (yes.any (·.any nestedAction) || no.any (·.any nestedAction)) = true ↔
      Structured yes ∨ Structured no := by rw [Bool.or_eq_true,structured_iff,structured_iff]
  cases lexical
  · unfold classification
    simp only [Bool.false_eq_true,↓reduceIte]
    constructor
    · split
      · rename_i h; rintro rfl; exact .tree (structured.mp h)
      · rename_i h; rintro rfl; exact .branch (not_or.mp (fun e => h (structured.mpr e)))
    · intro h
      cases h with
      | tree yes => exact if_pos (structured.mpr yes)
      | branch no => exact if_neg (fun h => not_or.mpr no (structured.mp h))
  · exact ⟨fun e => e ▸ .lexical,fun h => by cases h; rfl⟩

theorem declaration_iff : Reads declaration s op t ↔
    ∃ last, Declaration s op last ∧ (token last).text = "<eof>" ∧ advance last = t := by
  simp only [declaration,reads_bind,reads_expect,reads_discard,reads_pure,Declarations.visibility_iff,
    Declarations.name_iff,reference_iff,alternatives_iff,incomingList_iff,literals_iff,
    and_assoc,exists_and_left,exists_eq_left',Prod.exists]
  constructor
  · rintro ⟨_,u,⟨pub,vis⟩,n,v,name,lex,extra,w,args,eq,_,provider,x,target,lits,y,values,yes,no,z,arms,eof,rfl,_,rfl⟩
    exact ⟨z,.declared vis name args eq target values arms (kind_iff.mp rfl),eof,rfl⟩
  · rintro ⟨z,⟨vis,name,args,eq,target,values,arms,kind⟩,eof,rfl⟩
    exact ⟨(),_,⟨_,vis⟩,_,_,name,_,_,_,args,eq,(),_,_,target,_,_,values,_,_,_,arms,eof,by rw [kind_iff.mpr kind],(),rfl⟩

def start (path : String) (ts : Array Token) : Cursor := {path, tokens := ts.push {ts.back! with text := "<eof>"}}

def Captured (path : String) (ts : Array Token) (op : Parsed) :=
  ∃ end_, Declaration (start path ts) op end_ ∧ (token end_).text = "<eof>"

theorem parse_iff : Vive.Surface.Operations.parse path ts = .ok op ↔ Captured path ts op := by
  change (Vive.Surface.Pass.finish declaration (start path ts) >>= fun p => pure p.1) = .ok op ↔ _
  constructor
  · intro h
    cases r : Vive.Surface.Pass.finish declaration (start path ts) with
    | error _ => simp [r,bind,Except.bind] at h
    | ok p =>
      obtain ⟨val,c⟩ := p
      simp [r,bind,Except.bind,pure,Except.pure] at h
      subst val
      obtain ⟨u,decl,stop,_⟩ := declaration_iff.mp (finish_iff.mp r)
      exact ⟨u,decl,stop⟩
  · rintro ⟨u,decl,stop⟩
    rw [finish_iff.mpr (declaration_iff.mpr ⟨u,decl,stop,rfl⟩)]
    rfl

theorem Captured.unique (x : Captured path ts a) (y : Captured path ts b) : a = b :=
  Except.ok.inj ((parse_iff.mpr x).symm.trans (parse_iff.mpr y))

theorem IncomingList.span (h : IncomingList s lex inputs t) : Span s t := by
  cases h with
  | absent => exact .refl
  | given _ vals => exact vals.span

theorem Alternatives.span (h : Alternatives lex s arms t) : Span s t := by
  cases h with
  | success _ yes => exact yes.span
  | refusal _ _ no => exact Span.advance.trans no.span
  | both yes _ no => exact (yes.span.trans .advance).trans no.span

theorem Declaration.span (h : Declaration s decl t) : Span s t := by
  obtain ⟨vis,n,args,_,target,values,tail,_⟩ := h
  have header := ((vis.span.trans n.span).trans args.span).trans .advance
  exact ((header.trans target.span.1).trans values.span).trans tail.span

end ViveProofs.Parser.Operations
