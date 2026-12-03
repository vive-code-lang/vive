-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Declarations.Source

/-!
# AST semantics of a value module

`SourceModule` uses longest-match tokenization, the recursive statement
grammar and the independent scalar literal grammar. It retains the
source slice of a deferred operation at the declaration boundary.
`parseModule_tree_iff` relates this judgment to the production parser
on every input in each module role, through the returned AST and its
source ranges. A framed procedure goes through separate lowering.
-/
namespace ViveProofs.Parser.Declarations
open Vive.Surface (Cursor Decl DeclValue ModuleRole ParsedModule parseModule)
open Grammar.Lexer (ParserInput)

def valueBodies : BodyRules := ⟨Block,Literal,fun _ _ _ _ => False⟩

def WithoutFrames (ds : List Decl) := ∀ d ∈ ds, Unframed d.value

def SourceModule (path text : String) (role : ModuleRole) (output : ParsedModule) :=
  ∃ ts t, ParserInput path text false ts ∧ ModuleForm valueBodies path role (start path ts) output t

private structure Translate (src dst : BodyRules) : Prop where
  blocks : ∀ {s xs t}, Parser.Ordinary s → src.block s xs t → dst.block s xs t
  bindings : ∀ {s xs t}, s.logicalFrame = false → Bindings src.scalar s xs t → Bindings dst.scalar s xs t

private theorem describe : Translate parserBodies valueBodies :=
  ⟨fun ctx => (block_iff ctx).mp,fun mode => (Bindings.literal mode).mp⟩

private theorem interpret : Translate valueBodies parserBodies :=
  ⟨fun ctx => (block_iff ctx).mpr,fun mode => (Bindings.literal mode).mpr⟩

private theorem Definition.convert (h : Definition a f s out t) (to_ : Translate a b) (ctx : Parser.Ordinary s) :
    Definition b f s out t := by
  cases h with
  | provider eq t roles semi => exact .provider eq t roles semi
  | terminator semi => exact .terminator semi
  | statements no nonempty body => exact .statements no nonempty (to_.blocks ctx body)

private theorem Procedure.convert (h : Procedure a pub role s out t) (to_ : Translate a b) (ctx : Parser.Ordinary s) :
    Procedure b pub role s out t := by
  obtain ⟨no,binders,route,header,definition⟩ := h
  have before := ctx.next (binders.span.trans header.span)
  exact .ordinary no binders route header (definition.convert to_ before)

private theorem Implementation.convert (h : Implementation a s v t) (to_ : Translate a b) (ctx : Parser.Ordinary s) :
    Implementation b s v t := by
  obtain ⟨kw,name,args,body⟩ := h
  have before := ctx.next ((Span.advance.trans name.span).trans (args.span (fun n => n.span)))
  exact .defined kw name args (to_.blocks before body)

private theorem Redirect.convert (h : Redirect a i s out t) (to_ : Translate a b) (ctx : Parser.Ordinary s) :
    Redirect b i s out t := by
  cases h with
  | operation target close cont roles tail => exact .operation target close cont roles tail
  | forwarding target close no args semi =>
    exact .forwarding target close no (to_.bindings (ctx.next target.span).mode args) semi

private theorem Call.convert (h : Call a pub i role s out t) (to_ : Translate a b) (ctx : Parser.Ordinary s) :
    Call b pub i role s out t := by
  cases h with
  | redirect eq r => exact .redirect eq (r.convert to_ (ctx.next .advance))
  | lexical no binders dispatch tail => exact .lexical no binders dispatch tail
  | value body => exact .value (body.convert to_ ctx)

private theorem Call.unframed (c : Call a pub i role s f t) : Unframed (.function f) := by
  cases c with
  | value proc =>
    have ordinary := proc.ordinaryBody
    cases body : f.body <;> simp_all [Ordinary,Unframed]
  | lexical _ _ _ tail => rw [tail.tokens]; trivial
  | redirect _ r =>
    cases r with
    | operation _ _ _ _ tail => rw [tail.2]; trivial
    | forwarding => trivial

private theorem Nominal.unframed (h : Nominal k s v t) : Unframed v := by
  cases h with
  | domain r | record r | sum r | resource r => cases r; trivial

private theorem body_tree (ctx : Parser.Ordinary s) :
    Body parserBodies path role pub i s v t ∧ Unframed v.2.1 ↔ Body valueBodies path role pub i s v t := by
  constructor
  · rintro ⟨p,unframed⟩
    cases p with
    | frame _ read => exact (frame_special read unframed).elim
    | implementation role impl => exact .implementation role (impl.convert describe ctx)
    | nominal kw n body => exact .nominal kw n body
    | projection priv p => exact .projection priv p
    | callable ok n f => exact .callable ok n (f.convert describe (ctx.next .advance))
  · intro p
    cases p with
    | frame _ bad => exact bad.elim
    | implementation role impl => exact ⟨.implementation role (impl.convert interpret ctx),by cases impl; trivial⟩
    | nominal kw n body => exact ⟨.nominal kw n body,body.unframed⟩
    | projection priv p => exact ⟨.projection priv p,by cases p; trivial⟩
    | callable ok n f => exact ⟨.callable ok n (f.convert interpret (ctx.next .advance)),f.unframed⟩

private theorem item_tree (ctx : Parser.Ordinary s) :
    Item parserBodies path role s d t ∧ Unframed d.value ↔ Item valueBodies path role s d t := by
  constructor
  · rintro ⟨⟨vis,body⟩,yes⟩
    exact .defined vis ((body_tree (ctx.next vis.span)).mp ⟨body,yes⟩)
  · rintro ⟨vis,body⟩
    obtain ⟨b,yes⟩ := (body_tree (ctx.next vis.span)).mpr body
    exact ⟨.defined vis b,yes⟩

private theorem items_tree (ctx : Parser.Ordinary s) :
    Items parserBodies path role s ds t ∧ WithoutFrames ds ↔ Items valueBodies path role s ds t := by
  constructor
  · rintro ⟨seq,valid⟩
    induction seq with
    | stop no => exact .stop no
    | next go x xs ih =>
      obtain ⟨head,tail⟩ := List.forall_mem_cons.mp valid
      exact .next go ((item_tree ctx).mp ⟨x,head⟩) (ih (ctx.next (x.span head)) tail)
  · intro seq
    induction seq with
    | stop no => exact ⟨.stop no,by simp [WithoutFrames]⟩
    | next go x xs ih =>
      obtain ⟨item,yes⟩ := (item_tree ctx).mpr x
      obtain ⟨rest,tail⟩ := ih (ctx.next (item.span yes))
      exact ⟨.next go item rest,List.forall_mem_cons.mpr ⟨yes,tail⟩⟩

theorem module_tree (ctx : Parser.Ordinary s) :
    ModuleForm parserBodies path role s output t ∧ WithoutFrames output.declarations.toList ↔
      ModuleForm valueBodies path role s output t := by
  constructor
  · rintro ⟨⟨kw,n,semi,imports,ds,distinct_⟩,valid⟩
    have header := (Span.advance.trans n.span.1).trans .advance
    have before := ctx.next (header.trans imports.span)
    exact .source kw n semi imports ((items_tree (before.next recordCalls_span)).mp ⟨ds,valid⟩) distinct_
  · rintro ⟨kw,n,semi,imports,ds,distinct_⟩
    have header := (Span.advance.trans n.span.1).trans .advance
    have before := ctx.next (header.trans imports.span)
    obtain ⟨items,valid⟩ := (items_tree (before.next recordCalls_span)).mpr ds
    exact ⟨.source kw n semi imports items distinct_,valid⟩

theorem parseModule_tree_iff :
    parseModule path text role = .ok m ∧ WithoutFrames m.declarations.toList ↔ SourceModule path text role m := by
  have context {ts} (input : ParserInput path text false ts) : Parser.Ordinary (start path ts) :=
    ⟨rfl,lexMixed_ranked (Grammar.Lexer.lexMixed_ok_iff.mpr input.1)⟩
  rw [source_iff]
  constructor
  · rintro ⟨⟨ts,t,input,parsed⟩,valid⟩
    exact ⟨ts,t,input,(module_tree (context input)).mp ⟨parsed,valid⟩⟩
  · rintro ⟨ts,t,input,tree⟩
    obtain ⟨parsed,valid⟩ := (module_tree (context input)).mpr tree
    exact ⟨⟨ts,t,input,parsed⟩,valid⟩

theorem SourceModule.unique (a : SourceModule path text role x) (b : SourceModule path text role y) : x = y :=
  Except.ok.inj ((parseModule_tree_iff.mpr a).1.symm.trans (parseModule_tree_iff.mpr b).1)

theorem SourceModule.syntax (source : SourceModule path text .source m) (ordinary : Plain m.declarations.toList)
    (rules : ProgramRules g) : Grammar.Lexer.Syntax g "program" path text (readerProfile path text) :=
  parseModule_syntax (parseModule_tree_iff.mpr source).1 ordinary rules

end ViveProofs.Parser.Declarations
