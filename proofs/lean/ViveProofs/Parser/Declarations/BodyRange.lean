-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Declarations.Ranges

/-! The editable interval in an ordinary function declaration begins
    at its statement block. The optional effect annotation precedes
    that block, including when the annotation itself has braces. -/
namespace ViveProofs.Parser.Declarations
open Vive.Surface (Cursor Token Decl DeclValue FunctionDecl)
open Grammar.Lexer (ParserInput Window)

private def Peels (s : Cursor) (f : FunctionDecl) (t : Cursor) :=
  ∃ u v, Span s u ∧ Effects u f.effects v ∧ Span (advance v) t ∧
    (token v).text = "{" ∧ Closes t ∧ f.bodySpan = some (token v,t.tokens[t.pos-1]!)

private theorem Peels.left (p : Peels s f t) (before : Span x s) : Peels x f t := by
  obtain ⟨u,v,a,rest⟩ := p
  exact ⟨u,v,before.trans a,rest⟩

private theorem peel_call (call : Call completeBodies pub idx .source s f t) (h : Statements f) : Peels s f t := by
  cases call with
  | redirect _ tail =>
    cases tail with
    | operation _ _ _ _ decl => rw [decl.2] at h; simp [Statements] at h
    | forwarding => simp [Statements] at h
  | lexical _ _ _ tail =>
    cases tail with
    | body _ _ _ _ decl => rw [decl.2] at h; simp [Statements] at h
  | value body =>
    obtain ⟨_,bind,_,sig,ending⟩ := body
    cases ending with
    | terminator _ => cases sig; simp [Statements] at h
    | provider => simp [Statements] at h
    | statements _ _ block =>
      have span := (Lifts.steps (lo := s) (hi := s) (Lifts.item (Lifts.id (p := Statement) StatementAt.framed)) block.2).span
      cases sig with
      | declared params result _ eff exits _ =>
        cases exits with
        | package pkg _ => cases pkg
        | source _ =>
          exact ⟨_,_,(bind.span.trans (params.span (fun p => p.span))).trans result.span,
            eff,span,block.1,block_closes block.2,rfl⟩

private theorem peel_body (body : Body completeBodies path .source pub idx s v t)
    (eq : v.2.1 = .function f) (stmt : Statements f) : Peels s f t := by
  have h : Braced v.2.1 := ⟨f,eq,stmt⟩
  cases body with
  | nominal _ _ decl => cases decl <;> rename_i form <;> cases form <;> simp [Braced] at h
  | implementation _ decl => cases decl; simp [Braced] at h
  | projection _ decl => cases decl; simp [Braced] at h
  | frame _ decl => cases decl; simp [Braced,Frames.project,Statements] at h
  | callable _ _ read =>
    cases DeclValue.function.inj eq
    exact (peel_call read stmt).left .advance

/-- The end of the effect reader is the start of the body reader on
    the same tokens. The endpoint pair is the one stored on the function. -/
structure BodyRange (ts : Array Token) (f : FunctionDecl) (a b : Token) : Prop where
  saved : f.bodySpan = some (a,b)
  first : a.text = "{"
  last : b.text = "}"
  order : ∃ u v : Cursor, u.tokens = ts ∧ Effects u f.effects v ∧
    ∃ j : Nat, v.pos < j ∧ ts[v.pos]? = some a ∧ ts[j]? = some b

theorem Item.bodyRange (h : Item completeBodies path .source s d t)
    (term : Terminated s.tokens) (eq : d.value = .function f) (stmt : Statements f) :
    ∃ a b, BodyRange s.tokens f a b := by
  obtain ⟨vis,body⟩ := h
  obtain ⟨u,v,span,eff,after,word,cl,saved⟩ := (peel_body body eq stmt).left vis.span
  have before := span.trans eff.span
  have end_ := (before.trans .advance).trans after
  obtain ⟨endHit,last⟩ := cl.endpoint (end_.tokens.symm ▸ term)
  have beginHit := physical_token (before.tokens.symm ▸ term) (show (token v).text ≠ "<eof>" by simp [word])
  let a := token v
  let b := t.tokens[t.pos-1]!
  have first : s.tokens[v.pos]? = some a := by rw [←before.tokens]; exact beginHit
  have final_ : s.tokens[t.pos-1]? = some b := by rw [←end_.tokens]; exact endHit
  have ne : v.pos ≠ t.pos-1 := by
    intro same
    rw [same,final_] at first
    have different := congrArg Token.text (Option.some.inj first)
    change t.tokens[t.pos-1]!.text = (token v).text at different
    simp [word,last] at different
  have lt : v.pos < t.pos-1 := by
    have step : v.pos+1 ≤ t.pos := after.forward
    omega
  exact ⟨a,b,saved,word,last,u,v,span.tokens,eff,t.pos-1,lt,first,final_⟩

private theorem all_bodies (seq : Items completeBodies path .source s ds t) (ctx : Parser.Ordinary s)
    (mark : Terminated s.tokens) (mem : d ∈ ds) (eq : d.value = .function f) (stmt : Statements f) :
    ∃ a b, BodyRange s.tokens f a b := by
  induction seq with
  | stop _ => cases mem
  | next _ x _ ih =>
    rcases List.mem_cons.mp mem with rfl | tail
    · exact x.bodyRange mark eq stmt
    have span := x.completeSpan ctx mark
    rw [←span.tokens]
    exact ih (ctx.next span) (span.tokens.symm ▸ mark) tail

theorem Document.bodyRange (h : Document path text .source m) (mem : d ∈ m.declarations)
    (eq : d.value = .function f) (stmt : Statements f) :
    ∃ ts a b, ParserInput path text false ts ∧ BodyRange ts f a b := by
  obtain ⟨ts,t,input,kw,name,semi,imports,decls,unique⟩ := h
  rename_i n u v imps ds
  have span : Span (start path ts) (recordCalls .source imps v) :=
    (((Span.advance.trans name.span.1).trans .advance).trans imports.span).trans recordCalls_span
  have ctx := source_ordinary input
  have mark := terminated input
  obtain ⟨a,b,ok⟩ := all_bodies decls (ctx.next span) (span.tokens.symm ▸ mark) (Array.mem_toList.mpr mem) eq stmt
  rw [span.tokens] at ok
  exact ⟨ts,a,b,input,ok⟩

/-- With an authored annotation, its closing brace occupies the token
    immediately before the block, and its grant, when present, is
    the token before that brace. -/
def Annotation (ts : Array Token) (xs : Array Token) (start : Nat) :=
  ∃ i : Nat, ∃ bang brace close : Token,
    ts[i]? = some bang ∧ bang.text = "!" ∧ ts[i+1]? = some brace ∧ brace.text = "{" ∧
    ts[i+2+xs.size]? = some close ∧ close.text = "}" ∧ start = i+3+xs.size ∧
    (xs = #[] ∨ ∃ grant, xs = #[grant] ∧ ts[i+2]? = some grant ∧ grant.text = "spawn")

private theorem actual (valid : (token s).text = word) (h : Terminated s.tokens) (real : word ≠ "<eof>") :
    s.tokens[s.pos]? = some (token s) := physical_token h (by rw [valid]; exact real)

theorem Effects.annotation (h : Effects u (some xs) v) (term : Terminated u.tokens) :
    Annotation u.tokens xs v.pos := by
  cases h with
  | empty bang brace close _ =>
    exact ⟨_,_,_,_,actual bang term (by decide),bang,actual brace term (by decide),brace,
      actual close term (by decide),close,rfl,.inl rfl⟩
  | spawn bang brace grant close _ =>
    exact ⟨_,_,_,_,actual bang term (by decide),bang,actual brace term (by decide),brace,
      actual close term (by decide),close,rfl,.inr ⟨_,rfl,actual grant term (by decide),grant⟩⟩

theorem BodyRange.annotated (h : BodyRange ts f a b) (term : Terminated ts) (marked : f.effects = some xs) :
    ∃ i : Nat, ts[i]? = some a ∧ Annotation ts xs i := by
  obtain ⟨u,v,rfl,eff,_,_,start,_⟩ := h.order
  rw [marked] at eff
  exact ⟨_,start,eff.annotation term⟩

structure Editable (text : String) (f : FunctionDecl) (a b : Token) : Prop where
  saved : f.bodySpan = some (a,b)
  first : a.text = "{"
  last : b.text = "}"
  window : Window (.atPosition 1 1) text.toList a b
  annotated : ∀ xs, f.effects = some xs → ∃ bang close : Token, bang.text = "!" ∧ close.text = "}" ∧
    Window (.atPosition 1 1) text.toList bang close ∧ Window (.atPosition 1 1) text.toList close a ∧
    ∀ grant ∈ xs, grant.text = "spawn" ∧ Window (.atPosition 1 1) text.toList bang grant ∧
      Window (.atPosition 1 1) text.toList grant close

theorem BodyRange.editable (h : BodyRange ts f a b) (input : ParserInput path text mode ts) :
    Editable text f a b := by
  obtain ⟨_,_,_,_,j,lt,x,y⟩ := h.order
  refine ⟨h.saved,h.first,h.last,input.window lt x y (by simp [h.last]),?_⟩
  intro xs eff
  obtain ⟨i,at_,k,bang,_,close,bhit,begin_,_,_,chit,end_,start,grant⟩ := h.annotated (terminated input) eff
  have real : close.text ≠ "<eof>" := by simp [end_]
  refine ⟨bang,close,begin_,end_,input.window (by omega) bhit chit real,
    input.window (by omega) chit at_ (by simp [h.first]),?_⟩
  intro g mem
  rcases grant with rfl|⟨n,rfl,loc,word⟩
  · simp at mem
  simp at mem
  subst g
  exact ⟨word,input.window (by omega) bhit loc (by simp [word]),
    input.window (by simp) loc chit real⟩

theorem Document.editable (h : Document path text .source m) (mem : d ∈ m.declarations)
    (eq : d.value = .function f) (stmt : Statements f) : ∃ a b, Editable text f a b := by
  obtain ⟨ts,a,b,input,range⟩ := h.bodyRange mem eq stmt
  exact ⟨a,b,range.editable input⟩

end ViveProofs.Parser.Declarations
