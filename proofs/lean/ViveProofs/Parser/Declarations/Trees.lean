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
open Vive.Surface (Token Cursor Decl DeclValue ModuleRole ParsedModule parseModule)
open Grammar.Lexer (ParserInput)

abbrev FrameRule := String → ReadRule (Token × DeclValue)

def treeBodies (frame : FrameRule) : BodyRules := ⟨Block,AuthoredBody,Literal,frame⟩

def valueBodies : BodyRules := treeBodies (fun _ _ _ _ => False)

def WithoutFrames (ds : List Decl) := ∀ d ∈ ds, Unframed d.value

def SourceModule (path text : String) (role : ModuleRole) (output : ParsedModule) :=
  ∃ ts t, ParserInput path text false ts ∧ ModuleForm valueBodies path role (start path ts) output t

private structure Translate (src dst : BodyRules) : Prop where
  blocks : ∀ {s xs t}, Parser.Ordinary s → src.block s xs t → dst.block s xs t
  definitions : ∀ {s xs t}, Parser.Ordinary s → src.definition s xs t → dst.definition s xs t
  bindings : ∀ {s xs t}, s.logicalFrame = false → Bindings src.scalar s xs t → Bindings dst.scalar s xs t

private theorem describe : Translate parserBodies (treeBodies frame) :=
  ⟨fun ctx => (block_iff ctx).mp,fun ctx => (definitionBody_iff ctx).mp,fun mode => (Bindings.literal mode).mp⟩

private theorem interpret : Translate (treeBodies frame) parserBodies :=
  ⟨fun ctx => (block_iff ctx).mpr,fun ctx => (definitionBody_iff ctx).mpr,fun mode => (Bindings.literal mode).mpr⟩

private theorem Definition.convert (h : Definition a f s out t) (to_ : Translate a b) (ctx : Parser.Ordinary s) :
    Definition b f s out t := by
  cases h with
  | provider eq t roles semi => exact .provider eq t roles semi
  | terminator semi => exact .terminator semi
  | statements no nonempty body => exact .statements no nonempty (to_.definitions ctx body)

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

theorem Call.unframed (c : Call a pub i role s f t) : Unframed (.function f) := by
  cases c with
  | value proc =>
    have ordinary := proc.ordinaryBody
    cases body : f.body <;> simp_all [Ordinary,Unframed]
  | lexical _ _ _ tail => rw [tail.tokens]; trivial
  | redirect _ r =>
    cases r with
    | operation _ _ _ _ tail => rw [tail.2]; trivial
    | forwarding => trivial

theorem Nominal.unframed (h : Nominal k s v t) : Unframed v := by
  cases h with
  | domain r | record r | sum r | resource r => cases r <;> trivial

/-- To interpret a module tree, supply the meaning of a framed
    declaration and the class of supported declaration results. -/
structure FrameMeaning (rule : FrameRule) (supported : DeclValue → Prop) (tokens : Array Token) : Prop where
  ordinary : ∀ {v}, Unframed v → supported v
  framed : ∀ {path s name v t}, s.tokens = tokens → IsFrame s →
    (parserBodies.frame path s (name,v) t ∧ supported v ↔ rule path s (name,v) t)
  move : ∀ {path s x t}, rule path s x t → Span s t

theorem FrameMeaning.next (m : FrameMeaning rule ok s.tokens) (span : Span s t) : FrameMeaning rule ok t.tokens :=
  span.tokens.symm ▸ m

private theorem value_meaning : FrameMeaning valueBodies.frame Unframed tokens :=
  ⟨id,fun _ _ => ⟨fun ⟨r,valid⟩ => frame_special r valid,False.elim⟩,False.elim⟩

private theorem body_tree (ctx : Parser.Ordinary s) (m : FrameMeaning rule ok s.tokens) :
    Body parserBodies path role pub i s v t ∧ ok v.2.1 ↔ Body (treeBodies rule) path role pub i s v t := by
  constructor
  · rintro ⟨p,supported⟩
    cases p with
    | frame at_ read => exact .frame at_ ((m.framed rfl at_).mp ⟨read,supported⟩)
    | implementation role impl => exact .implementation role (impl.convert describe ctx)
    | nominal kw n body => exact .nominal kw n body
    | projection priv p => exact .projection priv p
    | callable valid n f => exact .callable valid n (f.convert describe (ctx.next .advance))
  · intro p
    cases p with
    | frame at_ meaning =>
      obtain ⟨read,supported⟩ := (m.framed rfl at_).mpr meaning
      exact ⟨.frame at_ read,supported⟩
    | implementation role impl =>
      exact ⟨.implementation role (impl.convert interpret ctx),m.ordinary (by cases impl; trivial)⟩
    | nominal kw n body => exact ⟨.nominal kw n body,m.ordinary body.unframed⟩
    | projection priv p => exact ⟨.projection priv p,m.ordinary (by cases p; trivial)⟩
    | callable valid n f => exact ⟨.callable valid n (f.convert interpret (ctx.next .advance)),m.ordinary f.unframed⟩

theorem Item.supportedSpan (h : Item parserBodies path role s d t) (m : FrameMeaning rule ok s.tokens)
    (valid : ok d.value) : Span s t := by
  by_cases plain : Unframed d.value
  · exact h.span plain
  obtain ⟨vis,body⟩ := h
  cases body with
  | frame at_ read => exact vis.span.trans (m.move ((m.framed vis.span.tokens at_).mp ⟨read,valid⟩))
  | implementation _ impl => cases impl; exact (plain trivial).elim
  | nominal _ _ read => exact (plain read.unframed).elim
  | projection _ p => cases p; exact (plain trivial).elim
  | callable _ _ f => exact (plain f.unframed).elim

theorem item_tree (ctx : Parser.Ordinary s) (m : FrameMeaning rule ok s.tokens) :
    Item parserBodies path role s d t ∧ ok d.value ↔ Item (treeBodies rule) path role s d t := by
  constructor
  · rintro ⟨⟨vis,body⟩,yes⟩
    exact .defined vis ((body_tree (ctx.next vis.span) (m.next vis.span)).mp ⟨body,yes⟩)
  · rintro ⟨vis,body⟩
    obtain ⟨b,yes⟩ := (body_tree (ctx.next vis.span) (m.next vis.span)).mpr body
    exact ⟨.defined vis b,yes⟩

private theorem items_tree (ctx : Parser.Ordinary s) (m : FrameMeaning rule ok s.tokens) :
    Items parserBodies path role s ds t ∧ (∀ d ∈ ds, ok d.value) ↔ Items (treeBodies rule) path role s ds t := by
  constructor
  · rintro ⟨seq,valid⟩
    induction seq with
    | stop no => exact .stop no
    | next go x xs ih =>
      obtain ⟨head,tail⟩ := List.forall_mem_cons.mp valid
      have span := x.supportedSpan m head
      exact .next go ((item_tree ctx m).mp ⟨x,head⟩) (ih (ctx.next span) (m.next span) tail)
  · intro seq
    induction seq with
    | stop no => exact ⟨.stop no,by simp⟩
    | next go x xs ih =>
      obtain ⟨item,yes⟩ := (item_tree ctx m).mpr x
      have span := item.supportedSpan m yes
      obtain ⟨rest,tail⟩ := ih (ctx.next span) (m.next span)
      exact ⟨.next go item rest,List.forall_mem_cons.mpr ⟨yes,tail⟩⟩

theorem module_meaning (ctx : Parser.Ordinary s) (m : FrameMeaning rule ok s.tokens) :
    ModuleForm parserBodies path role s output t ∧ (∀ d ∈ output.declarations.toList, ok d.value) ↔
      ModuleForm (treeBodies rule) path role s output t := by
  constructor
  · rintro ⟨⟨kw,n,semi,imports,ds,distinct_⟩,valid⟩
    have header := (Span.advance.trans n.span.1).trans .advance
    let before := header.trans imports.span
    exact .source kw n semi imports ((items_tree (ctx.next (before.trans recordCalls_span))
      (m.next (before.trans recordCalls_span))).mp ⟨ds,valid⟩) distinct_
  · rintro ⟨kw,n,semi,imports,ds,distinct_⟩
    have header := (Span.advance.trans n.span.1).trans .advance
    let before := header.trans imports.span
    obtain ⟨items,valid⟩ := (items_tree (ctx.next (before.trans recordCalls_span))
      (m.next (before.trans recordCalls_span))).mpr ds
    exact ⟨.source kw n semi imports items distinct_,valid⟩

theorem module_tree (ctx : Parser.Ordinary s) :
    ModuleForm parserBodies path role s output t ∧ WithoutFrames output.declarations.toList ↔
      ModuleForm valueBodies path role s output t := module_meaning ctx value_meaning

theorem parseModule_tree_iff :
    parseModule path text role = .ok m ∧ WithoutFrames m.declarations.toList ↔ SourceModule path text role m := by
  rw [source_iff]
  constructor
  · rintro ⟨⟨ts,t,input,parsed⟩,valid⟩
    exact ⟨ts,t,input,(module_tree (source_ordinary input)).mp ⟨parsed,valid⟩⟩
  · rintro ⟨ts,t,input,tree⟩
    obtain ⟨parsed,valid⟩ := (module_tree (source_ordinary input)).mpr tree
    exact ⟨⟨ts,t,input,parsed⟩,valid⟩

theorem SourceModule.unique (a : SourceModule path text role x) (b : SourceModule path text role y) : x = y :=
  Except.ok.inj ((parseModule_tree_iff.mpr a).1.symm.trans (parseModule_tree_iff.mpr b).1)

theorem SourceModule.syntax (source : SourceModule path text .source m) (ordinary : Plain m.declarations.toList)
    (rules : ProgramRules g) : Grammar.Lexer.Syntax g "program" path text (readerProfile path text) :=
  parseModule_syntax (parseModule_tree_iff.mpr source).1 ordinary rules

end ViveProofs.Parser.Declarations
