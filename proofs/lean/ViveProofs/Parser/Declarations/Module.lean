-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Declarations.Sections
import ViveProofs.Parser.Declarations.Sentinel

/-! A value module reads a qualified name, its ordered import section
and its ordered declarations. Successful reads preserve the occurrence
metadata from the cursor and terminate at an EOF marker. -/
namespace ViveProofs.Parser.Declarations

open Vive.Surface (Token Cursor ModuleRole ImportDecl Decl ParsedModule ModuleParts Parse parseModule)
open Vive.Surface.Parser (readParts parseParts valueTokens)
open Grammar (Rule Rules Supplies)
open Grammar.Rule (literal ref many)
local infixr:60 " ⋅ " => Rule.seq

def start (path : String) (tokens : Array Token) : Cursor := {path,tokens,recordHeads := true}

def recordCalls (role : ModuleRole) (imports : Array ImportDecl) (s : Cursor) :=
  if !imports.isEmpty || role == .implementation then {s with collectedCalls := some []} else s

theorem recordCalls_span : Span s (recordCalls role imports s) := by
  unfold recordCalls
  split
  · exact ⟨rfl,by simp⟩
  · exact .refl

def assembled (name : Token) (imports : Array ImportDecl) (declarations : Array Decl) (t : Cursor) : ParsedModule :=
  {name, imports, declarations, statementHeads := t.statementHeads, calledValues := t.collectedCalls.getD []}

inductive ModuleForm (forms : BodyRules) (path : String) (role : ModuleRole) (s : Cursor) : ParsedModule → Cursor → Prop
  | source (kw : (token s).text = "module") (name : Path (advance s) n u) (semi : (token u).text = ";")
      (imports : Imports (advance u) imps.toList v) (items : Items forms path role (recordCalls role imps v) ds.toList t)
      (distinct_ : Distinct ds.toList) : ModuleForm forms path role s (assembled n imps ds t) t

private theorem calls_iff (p : Parse α) : Reads (if !imports.isEmpty || role == .implementation then
    modify (fun s : Cursor => {s with collectedCalls := some []}) >>= (fun _ => p) else p) s a t ↔
    Reads p (recordCalls role imports s) a t := by
  unfold recordCalls
  split <;> rfl

theorem module_iff : Reads (readParts path role file false) s m t ↔
    ModuleForm parserBodies path role s m.values t ∧ initialPlaces file = m.places := by
  cases m
  simp only [readParts,reads_bind,reads_expect,reference_iff,reads_pure,imports_iff,items_iff,Prod.exists,
    reads_get,Bool.false_or,pure_bind,calls_iff,and_assoc,exists_and_left,exists_eq_left',ModuleParts.mk.injEq]
  simp
  constructor
  · rintro ⟨kw,n,u,name,semi,imps,first,v,deps,rfl,ds,frames,w,decls,distinct_,rfl,rfl,rfl,rfl⟩
    exact ⟨.source kw name semi deps decls distinct_,rfl⟩
  · rintro ⟨⟨kw,name,semi,deps,decls,distinct_⟩,rfl⟩
    exact ⟨kw,_,_,name,semi,_,_,_,deps,rfl,_,_,_,decls,distinct_,rfl,rfl,rfl,rfl⟩

theorem ModuleForm.distinct (h : ModuleForm parserBodies path role s m t) : Distinct m.declarations.toList := by
  cases h; assumption

theorem ModuleForm.eof (h : ModuleForm parserBodies path role s m t) : (token t).text = "<eof>" := by
  cases h with | source _ _ _ _ ds _ => exact ds.eof

theorem parseParts_iff : parseParts path ts role file false = .ok m ↔
    (∃ t, ModuleForm parserBodies path role (start path ts) m.values t) ∧ initialPlaces file = m.places := by
  unfold parseParts
  constructor
  · intro h
    cases eq : Vive.Surface.Pass.finish (readParts path role file false) (start path ts) with
    | error e => simp [start] at eq; simp [eq,bind,Except.bind] at h
    | ok p =>
      obtain ⟨out,t⟩ := p
      have reads := module_iff.mp (finish_iff.mp eq)
      unfold start at eq
      simp [eq,bind,Except.bind,pure,Except.pure] at h
      subst m
      exact ⟨⟨t,reads.1⟩,reads.2⟩
  · rintro ⟨⟨t,form⟩,places⟩
    have h := finish_iff.mpr (module_iff.mpr ⟨form,places⟩)
    unfold start at h
    simp [h,bind,Except.bind,pure,Except.pure]

theorem except_bind_ok (r : Except String α) (f : α → Except String β) :
    (r >>= f) = .ok b ↔ ∃ a, r = .ok a ∧ f a = .ok b := by
  cases r <;> simp [bind,Except.bind]

theorem parseModule_iff : parseModule path source role = .ok m ↔
    ∃ ts t, valueTokens path source = .ok ts ∧ ModuleForm parserBodies path role (start path ts) m t := by
  simp only [parseModule,except_bind_ok,parseParts_iff,pure,Except.pure,Except.ok.injEq]
  constructor
  · rintro ⟨ts,lex,p,⟨⟨t,h⟩,_⟩,rfl⟩
    exact ⟨ts,t,lex,h⟩
  · rintro ⟨ts,t,lex,h⟩
    exact ⟨ts,lex,{values := m,places := initialPlaces (some path)},⟨⟨t,h⟩,rfl⟩,rfl⟩

theorem parseModule_distinct (h : parseModule path source role = .ok m) : Distinct m.declarations.toList := by
  obtain ⟨_,_,_,form⟩ := parseModule_iff.mp h
  exact form.distinct

def programShape := literal "module" ⋅ ref "path" ⋅ literal ";" ⋅ many (ref "import-decl") ⋅ many (ref "declaration")

def programShapes := ("program",ref "value-program") :: ("value-program",programShape) :: declShapes

private theorem recorded (h : Syntax g r (recordCalls role imps s) t) : Syntax g r s t := by
  unfold recordCalls at h
  split at h <;> exact h

theorem ModuleForm.project (h : ModuleForm parserBodies path .source s m t) (plain : PlainNames s)
    (ok : Supplies g programShapes) (view : ∀ d ∈ m.declarations.toList, ProjectionAt g path s d) :
    Syntax g (ref "value-program") s t := by
  have forms : Supplies g declShapes := fun n r mem => ok n r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mem))
  cases h with
  | source kw path semi imports items distinct_ =>
    have header := (Span.advance.trans path.span.1).trans .advance
    have before := header.trans imports.span
    have prefix_ := path.grammar (decl_types forms) plain.advance
    have deps := imports.syntax forms (plain.span header)
    have decls := items.project (before.trans recordCalls_span) view
    exact ((Syntax.literal kw).seq (prefix_.seq ((Syntax.literal semi).seq (deps.seq (recorded decls))))).grant
      (ok "value-program" programShape (by simp [programShapes]))

theorem ModuleForm.syntax (h : ModuleForm parserBodies path .source s m t) (plain : PlainNames s)
    (ordinary : Plain m.declarations.toList) (ok : Supplies g programShapes) (blocks : Blocks g s) (mode : s.logicalFrame = false) :
    Syntax g (ref "value-program") s t := by
  have forms : Supplies g declShapes := fun n r mem => ok n r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mem))
  exact h.project plain ok (fun d member => projection_plain (ordinary d member) forms blocks plain mode)

theorem start_plain : PlainNames (start path ts) := by
  intro name h
  simpa [Named,Vive.Surface.Cursor.hasPlace,start] using h

theorem ModuleForm.derives (h : ModuleForm parserBodies path .source (start path ts) m t)
    (ordinary : Plain m.declarations.toList) (ok : Supplies g programShapes) (safe : excludesSentinel g)
    (blocks : Blocks g (start path ts)) (terminated : Terminated ts) :
    t.pos + 1 = ts.size ∧ Grammar.Derives g Grammar.Lexical.vocabulary (ref "program") ts.toList.dropLast := by
  have form := h.syntax start_plain ordinary ok blocks rfl
  exact closed_segment (form.grant (ok "program" (ref "value-program") (by simp [programShapes])))
    safe rfl h.eof terminated

end ViveProofs.Parser.Declarations
