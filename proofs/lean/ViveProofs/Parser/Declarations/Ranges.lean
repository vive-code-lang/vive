-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Declarations.Document
import ViveProofs.Grammar.Lexer.Windows

/-! The parser records a public statement function's first and last
    consumed tokens. They are the visibility keyword and the body's final
    delimiter at ordered positions in the original input. -/
namespace ViveProofs.Parser.Declarations

open Vive.Surface (Cursor Token Decl DeclValue FunctionDecl)
open Vive.Surface.Parser (located)
open Grammar.Lexer (ParserInput Window)

def Statements (f : FunctionDecl) := ∃ xs, f.body = .statements xs
def ValueDefinition (v : DeclValue) := ∃ f, v = .function f ∧ Statements f
def Delimited (opening closing : String) :=
  (opening = "{" ∧ closing = "}") ∨ (opening = "=>" ∧ closing = ";")

theorem Delimited.start (h : Delimited a b) : a ≠ "<eof>" := by
  rcases h with ⟨rfl,_⟩|⟨rfl,_⟩ <;> decide

theorem Delimited.stop (h : Delimited a b) : b ≠ "<eof>" := by
  rcases h with ⟨_,rfl⟩|⟨_,rfl⟩ <;> decide

theorem Delimited.distinct (h : Delimited a b) : a ≠ b := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide

def Closing (v : DeclValue) (b : Token) :=
  ∃ f a, v = .function f ∧ f.bodySpan = some (a,b) ∧ Delimited a.text b.text

theorem Closing.real (h : Closing v b) : b.text ≠ "<eof>" := by
  obtain ⟨_,_,_,_,markers⟩ := h; exact markers.stop

def Closes (t : Cursor) (word : String := "}") := ∃ s, (token s).text = word ∧ t = advance s

private theorem Closes.saved (h : Closes t word) : Closes (Commands.remember site head t) word := by
  obtain ⟨s,last,rfl⟩ := h
  refine ⟨Commands.remember site head s,?_,?_⟩
  · unfold Commands.remember; split <;> exact last
  · unfold Commands.remember; by_cases heads : s.recordHeads <;> simp [advance,heads]

theorem block_closes {driver : ReadRule α} (h : Steps (Parser.Item driver) xs s ys t) : Closes t := by
  induction h with
  | done last => cases last with | done cl => exact ⟨_,cl,rfl⟩
  | more _ _ ih => exact ih

/-- The opening and closing tokens of a function belong to the same body form. -/
theorem delimiters (read : AuthoredBody s xs t) :
    ∃ word, Span (advance s) t ∧ Delimited (token s).text word ∧ Closes t word := by
  cases read with
  | braced _ block =>
    have span := (Lifts.steps (lo := s) (hi := t) (Lifts.item (Lifts.id (p := Statement) StatementAt.framed)) block.2).span
    exact ⟨"}",span,.inl ⟨block.1,rfl⟩,block_closes block.2⟩
  | concise arrow read =>
    have f := Lifts.parts (p := Statement) (q := Statement) (lo := s) (hi := s) (Lifts.id (p := Statement) StatementAt.framed)
    refine ⟨";",(f.returned read).span.trans (Commands.remembered _ _ _),.inr ⟨arrow,rfl⟩,Closes.saved ?_⟩
    cases read <;> exact ⟨_,by assumption,rfl⟩

private def EndsAt (f : FunctionDecl) (t : Cursor) :=
  ∃ a word, f.bodySpan = some (a,t.tokens[t.pos-1]!) ∧ Delimited a.text word ∧ Closes t word

private theorem end_call (call : Call completeBodies pub idx role s f t) (h : Statements f) : EndsAt f t := by
  cases call with
  | redirect _ tail =>
    cases tail with
    | operation _ _ _ _ decl => rw [decl.2] at h; simp [Statements] at h
    | forwarding => simp [Statements] at h
  | lexical _ _ _ tail =>
    cases tail with
    | body _ _ _ _ decl => rw [decl.2] at h; simp [Statements] at h
  | value body =>
    obtain ⟨_,_,_,sig,ending⟩ := body
    cases ending with
    | statements _ _ body =>
      obtain ⟨_,_,markers,close⟩ := delimiters body
      exact ⟨_,_,rfl,markers,close⟩
    | terminator _ => cases sig; simp [Statements] at h
    | provider => simp [Statements] at h

private theorem end_body (body : Body completeBodies path role pub idx s v t) (h : ValueDefinition v.2.1) :
    ∃ f, v.2.1 = .function f ∧ EndsAt f t := by
  cases body with
  | nominal _ _ decl => cases decl <;> rename_i form <;> cases form <;> simp [ValueDefinition] at h
  | implementation _ decl => cases decl; simp [ValueDefinition] at h
  | projection _ decl => cases decl; simp [ValueDefinition] at h
  | frame _ decl => cases decl; simp [ValueDefinition,Frames.project,Statements] at h
  | callable _ _ read => exact ⟨_,rfl,end_call read (by simpa [ValueDefinition] using h)⟩

theorem physical_token (h : Terminated s.tokens) (real : (token s).text ≠ "<eof>") :
    s.tokens[s.pos]? = some (token s) := by
  unfold token at *
  simp only [Nat.add_zero] at *
  cases hit : s.tokens[s.pos]? with
  | some t => rfl
  | none =>
    obtain ⟨last,back,word⟩ := Option.map_eq_some.mp h.back
    obtain ⟨bound,val⟩ := Array.getElem?_eq_some_iff.mp back
    have tail : s.tokens.back! = last := by rw [Array.back!,getElem!_pos s.tokens _ bound,val]
    simp [hit,tail,word] at real

theorem Closes.endpoint (h : Closes t stop) (term : Terminated t.tokens) (real : stop ≠ "<eof>") :
    t.tokens[t.pos-1]? = some t.tokens[t.pos-1]! ∧ t.tokens[t.pos-1]!.text = stop := by
  obtain ⟨s,word,rfl⟩ := h
  have first := physical_token (s := s) term (word ▸ real)
  obtain ⟨b,e⟩ := Array.getElem?_eq_some_iff.mp first
  change s.tokens[s.pos]? = some s.tokens[s.pos]! ∧ s.tokens[s.pos]!.text = stop
  rw [getElem!_pos s.tokens _ b,e,word]
  exact ⟨first,rfl⟩

def DefinitionRange (ts : Array Token) (d : Decl) :=
  d.span.1.text = "pub" ∧ Closing d.value d.span.2 ∧
    ∃ i j : Nat, i < j ∧ ts[i]? = some d.span.1 ∧ ts[j]? = some d.span.2

private theorem starts (h : Item parserBodies path role s d t) (pub : d.isPublic) (stmt : ValueDefinition d.value) :
    (token s).text = "pub" ∧ s.pos < t.pos := by
  have valid : Unframed d.value := by
    obtain ⟨f,eq,xs,body⟩ := stmt
    simp [Unframed,eq,body]
  obtain ⟨vis,read⟩ := h
  cases vis with
  | private_ => cases pub
  | public_ name => exact ⟨name, (read.span valid).forward⟩

theorem Item.range (h : Item completeBodies path role s d t) (ctx : Parser.Ordinary s)
    (mark : Terminated s.tokens) (pub : d.isPublic) (stmt : ValueDefinition d.value) : DefinitionRange s.tokens d := by
  have span := h.completeSpan ctx mark
  obtain ⟨word,lt⟩ := starts ((item_complete ctx mark).mpr h) pub stmt
  obtain ⟨vis,body⟩ := h
  have start := physical_token mark (by simp [word])
  obtain ⟨f,eq,a,stop,saved,markers,cl⟩ := end_body body stmt
  have ends : stop = "}" ∨ stop = ";" := markers.imp And.right And.right
  obtain ⟨e,last⟩ := cl.endpoint (by rw [span.tokens];exact mark) markers.stop
  rw [span.tokens] at e last saved
  have first : s.tokens[s.pos]! = token s := by
    obtain ⟨b,eq⟩ := Array.getElem?_eq_some_iff.mp start
    rwa [getElem!_pos s.tokens _ b]
  have ne : s.pos ≠ t.pos-1 := by
    intro same
    rw [←same,first,word] at last
    rcases ends with h|h <;> simp [h] at last
  unfold DefinitionRange located
  simp only [span.tokens,first]
  exact ⟨word,⟨f,a,eq,saved,by rw [last]; exact markers⟩,s.pos,t.pos-1,by omega,start,e⟩

private theorem ranges (seq : Items completeBodies path role s ds t) (ctx : Parser.Ordinary s)
    (mark : Terminated s.tokens) (mem : d ∈ ds) (pub : d.isPublic) (stmt : ValueDefinition d.value) : DefinitionRange s.tokens d := by
  induction seq with
  | stop _ => cases mem
  | next _ x _ ih =>
    rcases List.mem_cons.mp mem with rfl | tail
    · exact x.range ctx mark pub stmt
    have span := x.completeSpan ctx mark
    rw [←span.tokens]
    exact ih (ctx.next span) (span.tokens.symm ▸ mark) tail

theorem Document.range (h : Document path text role m) (mem : d ∈ m.declarations) (pub : d.isPublic) (stmt : ValueDefinition d.value) :
    ∃ ts, ParserInput path text false ts ∧ DefinitionRange ts d := by
  obtain ⟨ts,t,input,kw,name,semi,imports,decls,unique⟩ := h
  rename_i n u v imps ds
  have span : Span (start path ts) (recordCalls role imps v) :=
    (((Span.advance.trans name.span.1).trans .advance).trans imports.span).trans recordCalls_span
  have ctx := source_ordinary input
  have mark := terminated input
  have valid := ranges decls (ctx.next span) (span.tokens.symm ▸ mark) (Array.mem_toList.mpr mem) pub stmt
  rw [span.tokens] at valid
  exact ⟨ts,input,valid⟩

theorem Document.window (h : Document path text role m) (mem : d ∈ m.declarations) (pub : d.isPublic) (stmt : ValueDefinition d.value) :
    d.span.1.text = "pub" ∧ Closing d.value d.span.2 ∧ Window (.atPosition 1 1) text.toList d.span.1 d.span.2 := by
  obtain ⟨ts,input,first,last,i,j,lt,a,b⟩ := h.range mem pub stmt
  exact ⟨first,last,input.window lt a b last.real⟩

end ViveProofs.Parser.Declarations
