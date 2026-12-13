-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Named.Arguments
import ViveProofs.Parser.Family.Whole

/-! Named templates have two contexts. A family defines declarations
    and a fragment defines statements. The parameter names within
    each template form an ordered distinct sequence. -/
namespace ViveProofs.Parser.Family
open Vive.Surface
open Frame.DeclarationFamily (header)

namespace Declared

def tag (statements : Bool) := if statements then "fragment" else "family"

def name (s : Cursor) := token (advance s)

def Prefix (word : String) (s : Cursor) :=
  (token s).text = word ∧ Vive.Surface.validName (name s).text

def afterName (s : Cursor) := advance (advance s)

theorem afterName_span : Span s (afterName s) := Span.advance.trans .advance

def more (s : Cursor) := (token s).text != "local" && (token s).text != "<eof>"

def More (s : Cursor) (flag : Bool) (t : Cursor) := flag = more s ∧ s = t

theorem more_iff : Reads Frame.DeclarationFamily.moreParameters s flag t ↔ More s flag t := by
  simp [Frame.DeclarationFamily.moreParameters,More,more,eq_comm]
  constructor
  · rintro ⟨_,⟨rfl,e⟩,eq⟩; exact ⟨eq,e⟩
  · rintro ⟨eq,e⟩; exact ⟨_,⟨rfl,e⟩,eq⟩

def Mode (k : Bool) (s : Cursor) (m : Option Frame.TemplateInput) (t : Cursor) :=
  if k then m = Frame.DeclarationFamily.mode? (token s).text ∧
    (if (Frame.DeclarationFamily.mode? (token s).text).isSome then advance s else s) = t
  else m = some .text ∧ s = t

private theorem mode_iff : Reads (Frame.DeclarationFamily.mode k) s m t ↔ Mode k s m t := by
  cases k
  · simp [Frame.DeclarationFamily.mode,Mode,eq_comm (a:=m)]
  · cases h : Frame.DeclarationFamily.mode? (token s).text <;>
      simp [Frame.DeclarationFamily.mode,Mode,h,and_assoc,exists_and_left,eq_comm (a:=m)] <;> exact and_comm

theorem Mode.span (h : Mode k s m t) : Span s t := by
  unfold Mode at h
  split at h <;> rw [←h.2]
  · split <;> first | exact .advance | exact .refl
  · exact .refl

def TypeRead (s : Cursor) (ty : Frame.TemplateType) (t : Cursor) :=
  ∃ n, Frame.DeclarationFamily.inputType? s = some (ty,n) ∧ {s with pos:=s.pos+n} = t

theorem typeRead_iff : Reads Frame.DeclarationFamily.typedInput s ty t ↔ TypeRead s ty t := by
  unfold Frame.DeclarationFamily.typedInput TypeRead
  simp only [reads_bind,reads_get,and_assoc,exists_and_left,exists_eq_left']
  cases got : Frame.DeclarationFamily.inputType? s with
  | none => simp
  | some pair =>
    obtain ⟨v,n⟩ := pair
    change EStateM.Result.ok v {s with pos := s.pos+n} = .ok ty t ↔ _
    simp [and_assoc,exists_and_left]

theorem TypeRead.progress (h : TypeRead s ty t) : Run s t ∧ s.pos < t.pos := by
  obtain ⟨n,pick,rfl⟩ := h
  unfold Frame.DeclarationFamily.inputType? at pick
  obtain ⟨_,_,q⟩ := Option.bind_eq_some.mp pick
  obtain ⟨last,step,r⟩ := Option.bind_eq_some.mp q
  obtain ⟨_,positive,value⟩ := Option.bind_eq_some.mp r
  have moved : s.pos < last := by
    by_cases forward : s.pos < last
    · exact forward
    · simp [guard,forward] at positive
  dsimp only at value
  split at value
  · have width := congrArg Prod.snd (Option.some.inj value)
    have same : s.pos + n = last := by simp only at width; omega
    rw [same]
    exact ⟨stopped s step,moved⟩
  · contradiction

def Input (chosen : Option Frame.TemplateInput) (s : Cursor) (v : Frame.TemplateInput) (t : Cursor) :=
  if chosen.isNone ∧ (token s).text = ":" then
    ∃ ty, TypeRead (advance s) ty t ∧ v = .capture (.value (some ty))
  else v = chosen.getD (.capture (.value none)) ∧ s = t

private theorem input_iff :
    Reads (Frame.DeclarationFamily.formalInput chosen) s v t ↔ Input chosen s v t := by
  cases chosen
  · by_cases mark : (token s).text = ":" <;>
      simp [Frame.DeclarationFamily.formalInput,Input,mark,typeRead_iff,and_assoc,exists_and_left,eq_comm (a:=v)]
  · simp [Frame.DeclarationFamily.formalInput,Input,eq_comm (a:=v)]

def Fallback (s : Cursor) (v : Option String) (t : Cursor) :=
  if (token s).text = "=" then ∃ text, Textual (advance s) text t ∧ v = some text
  else v = none ∧ s = t

private theorem fallback_iff : Reads Frame.DeclarationFamily.fallback s v t ↔ Fallback s v t := by
  by_cases mark : (token s).text = "=" <;>
    simp [Frame.DeclarationFamily.fallback,Fallback,mark,textual_iff,and_assoc,exists_and_left,eq_comm (a:=v)]

def Key (chosen : Option Frame.TemplateInput) (s : Cursor) (key : String) (t : Cursor) :=
  if Frame.DeclarationFamily.placeBinder chosen (token s).text then
    let name := Vive.Source.memberName (token s).text
    Grammar.Lexical.Name name true ∧ Frame.DeclarationFamily.placeKey name = key ∧ advance s = t
  else Binder false s key t

theorem key_iff : Reads (Frame.DeclarationFamily.formalKey chosen) s key t ↔ Key chosen s key t := by
  by_cases quote : Frame.DeclarationFamily.placeBinder chosen (token s).text <;>
    simp [Frame.DeclarationFamily.formalKey,Key,quote,reads_ite,binder_iff,Grammar.Lexical.name_iff,and_assoc,and_comm]

theorem Key.span (h : Key chosen s key t) : Span s t ∧ s.pos < t.pos := by
  unfold Key at h
  split at h
  · rw [←h.2.2]; exact ⟨.advance,Nat.lt_succ_self _⟩
  · exact h.span

def Formal (kind : Bool) (s : Cursor) (f : Frame.TemplateFormal) (t : Cursor) :=
  ∃ m p u w, Mode kind s m p ∧ Key m p f.key u ∧ Input m u f.input w ∧ Fallback w f.default? t

theorem formal_iff : Reads (Frame.DeclarationFamily.formal kind) s f t ↔ Formal kind s f t := by
  cases f
  simp only [Frame.DeclarationFamily.formal,Formal,reads_bind,mode_iff,key_iff,input_iff,fallback_iff,
    reads_pure,Frame.TemplateFormal.mk.injEq]
  constructor
  · rintro ⟨m,p,a,_,u,b,_,w,c,_,_,d,⟨rfl,rfl,rfl⟩,rfl⟩
    exact ⟨m,p,u,w,a,b,c,d⟩
  · rintro ⟨m,p,u,w,a,b,c,d⟩
    exact ⟨m,p,a,_,u,b,_,w,c,_,t,d,⟨rfl,rfl,rfl⟩,rfl⟩

theorem Formal.span (h : Formal k s f t) : Span s t ∧ s.pos < t.pos := by
  obtain ⟨m,p,u,w,mode,key,tag,tail⟩ := h
  have middle : Span u w := by
    unfold Input at tag
    split at tag
    · obtain ⟨_,read,_⟩ := tag
      exact Span.advance.trans read.progress.1.span
    · rw [←tag.2]; exact .refl
  have rest : Span w t := by
    unfold Fallback at tail
    split at tail
    · obtain ⟨_,text,_⟩ := tail; exact Span.advance.trans text.progress.1
    · rw [←tail.2]; exact .refl
  exact ⟨((mode.span.trans key.span.1).trans middle).trans rest,
    Nat.lt_of_le_of_lt mode.span.forward (Nat.lt_of_lt_of_le key.span.2 (middle.trans rest).forward)⟩

def Continue (paren : Bool) := if paren then Probe true "," else More

theorem continue_iff : Reads (Frame.DeclarationFamily.moreFormals paren) s flag t ↔ Continue paren s flag t := by
  cases paren
  · exact more_iff
  · exact probe_iff (enabled:=true)

theorem Continue.span (h : Continue paren s b t) : Span s t := by
  cases paren
  · rw [←h.2]; exact .refl
  · exact Probe.span h

/-- Once a parameter has a default, every later parameter has one. -/
def Trailing (fs : List Frame.TemplateFormal) :=
  fs.Pairwise (fun a b => (∃ src, a.default? = some src) → ∃ src, b.default? = some src)

private theorem optional_iff (f : Frame.TemplateFormal) :
    Frame.DeclarationFamily.optional f ↔ ∃ src, f.default? = some src := by
  unfold Frame.DeclarationFamily.optional
  cases f.default? <;> simp

theorem trailing_iff (fs : List Frame.TemplateFormal) :
    Frame.DeclarationFamily.trailing fs ↔ Trailing fs := by
  unfold Frame.DeclarationFamily.trailing Trailing
  simp only [←optional_iff]
  induction fs with
  | nil => simp
  | cons f fs ih =>
    by_cases h : Frame.DeclarationFamily.optional f
    · simp [h,List.all_eq_true,List.pairwise_cons]
      exact fun yes => List.pairwise_of_forall_mem_list (fun _ _ b hb _ => yes b hb)
    · simpa [h,List.pairwise_cons] using ih

def Members (kind paren : Bool) (s : Cursor) (ns : Array Frame.TemplateFormal) (t : Cursor) :=
  (ns.toList.map (fun x => Frame.Family.unbraced x.key)).Nodup ∧ Trailing ns.toList ∧ ∃ u,
    Series (Formal kind) (Continue paren) s ns.toList u ∧ Required paren ")" u t

private theorem unique (ns : Array Frame.TemplateFormal) :
    Reads (do
      unless Vive.allDistinct (ns.toList.map (fun x => Frame.Family.unbraced x.key)) do syntaxError (← peek) "duplicate family parameter"
      unless Frame.DeclarationFamily.trailing ns.toList do
        syntaxError (← peek) "required family parameters must precede defaults"
      return ns) s xs t ↔ (ns.toList.map (fun x => Frame.Family.unbraced x.key)).Nodup ∧
        Trailing ns.toList ∧ ns = xs ∧ s = t := by
  by_cases ok : Vive.allDistinct (ns.toList.map (fun x => Frame.Family.unbraced x.key)) <;>
    by_cases tail : Frame.DeclarationFamily.trailing ns.toList <;>
    simp [←CoreSyntax.allDistinct_iff,←trailing_iff,ok,tail]

theorem members_iff : Reads (Frame.DeclarationFamily.listFormals k p) s ns t ↔ Members k p s ns t := by
  unfold Frame.DeclarationFamily.listFormals Members
  rw [reads_bind]
  simp only [series_as formal_iff continue_iff,require_then,unique]
  constructor
  · rintro ⟨xs,u,items,_,close,nd,tail,rfl,rfl⟩; exact ⟨nd,tail,u,items,close⟩
  · rintro ⟨nd,tail,u,items,close⟩; exact ⟨ns,u,items,t,close,nd,tail,rfl,rfl⟩

def FormalList (k : Bool) (s : Cursor) (ns : Array Frame.TemplateFormal) (t : Cursor) :=
  if (token s).text = "(" then
    if (token (advance s)).text = ")" then ns = #[] ∧ advance (advance s) = t
    else Members k true (advance s) ns t
  else if more s then Members k false s ns t else ns = #[] ∧ s = t

theorem formals_iff : Reads (Frame.DeclarationFamily.formals k) s ns t ↔ FormalList k s ns t := by
  by_cases left : (token s).text = "("
  · by_cases right : (token (advance s)).text = ")" <;>
      simp [Frame.DeclarationFamily.formals,FormalList,left,right,members_iff] <;> exact and_comm
  · simp [Frame.DeclarationFamily.formals,FormalList,left,more_iff,More,members_iff,and_assoc,exists_and_left]
    cases more s <;> simp [members_iff]

def Signature (statements assembly : Bool) (s : Cursor) (pair : Token × Array Frame.TemplateFormal) (t : Cursor) :=
  Prefix (tag statements) s ∧ name s = pair.1 ∧ FormalList (statements && !assembly) (afterName s) pair.2 t

theorem signature_iff : Reads (header statements assembly) s pair t ↔ Signature statements assembly s pair t := by
  cases pair
  simp only [Signature,Prefix,tag,name,afterName,header,reads_bind,reads_expect,reads_declaredName,reads_pure,
    Prod.mk.injEq,and_assoc,exists_and_left,exists_eq_left',formals_iff]
  simp [and_comm,and_left_comm]
  intro _
  constructor
  · rintro ⟨id,_,_,⟨⟨rfl,rfl⟩,nm⟩,xs⟩; exact ⟨nm,id,xs⟩
  · rintro ⟨nm,id,xs⟩; exact ⟨id,_,_,⟨⟨rfl,rfl⟩,nm⟩,xs⟩

theorem Members.distinct (h : Members k p s ns t) : (ns.map (·.key)).toList.Nodup := by
  have nd := h.1
  simp only [Array.toList_map,List.Nodup,List.pairwise_map] at nd ⊢
  exact nd.imp (by intro a b ne eq; exact ne (congrArg _ eq))

theorem FormalList.distinct (h : FormalList k s ns t) : (ns.map (·.key)).toList.Nodup := by
  unfold FormalList at h
  split at h <;> split at h <;> first | exact Members.distinct h | simp [h.1]

theorem FormalList.trailing (h : FormalList k s ns t) : Trailing ns.toList := by
  unfold FormalList at h
  split at h <;> split at h <;> first | exact h.2.1 | simp [h.1,Trailing]

theorem Members.span (h : Members k p s ns t) : Span s t := by
  obtain ⟨_,_,u,names,last⟩ := h
  exact (names.span Formal.span Continue.span).1.trans last.span

theorem FormalList.span (h : FormalList k s ns t) : Span s t := by
  unfold FormalList at h
  split at h <;> split at h
  · rw [←h.2]; exact Span.advance.trans .advance
  · exact Span.advance.trans h.span
  · exact h.span
  · rw [←h.2]; exact .refl

theorem Signature.span (h : Signature statements assembly s pair t) : Span s t :=
  afterName_span.trans h.2.2.span

theorem Signature.distinct (h : Signature statements assembly s pair t) : (pair.2.map (·.key)).toList.Nodup := h.2.2.distinct

def MoreLocals (s : Cursor) (more : Bool) (t : Cursor) :=
  if more then (token s).text ≠ "<eof>" ∧ ∃ comma, Probe true "," s comma t
  else (token s).text = "<eof>" ∧ s = t

theorem moreLocals_iff : Reads Frame.DeclarationFamily.moreLocals s b t ↔ MoreLocals s b t := by
  by_cases stop : (token s).text = "<eof>" <;> cases b <;>
    simp [Frame.DeclarationFamily.moreLocals,MoreLocals,stop,Probe,and_assoc,exists_and_left]

abbrev LocalNames := Series (Binder false) MoreLocals

def Suffix (stmts : Bool) (args : Array Frame.TemplateFormal) (s : Cursor) (locals : Option (Array String)) (t : Cursor) :=
  if stmts && (token s).text == "local" then
    ∃ keys, locals = some keys ∧ LocalNames (advance s) keys.toList t ∧
     (args.toList.map (fun x => Frame.Family.unbraced x.key) ++ keys.toList.map Frame.Family.unbraced).Nodup
  else locals = none ∧ s = t

def Description (stmts assembly : Bool) (s : Cursor) (out : Token × Array Frame.TemplateFormal × Option (Array String)) (t : Cursor) :=
  ∃ u, Signature stmts assembly s (out.1,out.2.1) u ∧ Suffix stmts out.2.1 u out.2.2 t

private theorem description_iff : Reads (Frame.DeclarationFamily.definition stmts assembly) s out t ↔ Description stmts assembly s out t := by
  rcases out with ⟨nm,args,locals⟩
  unfold Frame.DeclarationFamily.definition Description
  rw [reads_bind]
  simp only [signature_iff,Prod.exists]
  cases stmts <;> simp [Suffix,LocalNames,series_as binder_iff moreLocals_iff,reads_ite,CoreSyntax.allDistinct_iff,and_assoc,exists_and_left]

  · constructor
    · rintro ⟨_,_,_,h,rfl,rfl,rfl,rfl⟩; exact ⟨h,rfl⟩
    · rintro ⟨h,rfl⟩; exact ⟨_,_,_,h,rfl,rfl,rfl,rfl⟩
  · constructor
    · rintro ⟨_,_,u,h,(⟨no,rfl,rfl,rfl,rfl⟩|⟨yes,k,_,keys,distinct,rfl,rfl,rfl,rfl⟩)⟩
      · exact ⟨_,h,by simp [no]⟩
      · exact ⟨_,h,by simp [yes,keys,distinct]⟩
    · rintro ⟨u,h,suffix⟩
      refine ⟨_,_,_,h,?_⟩
      split at suffix
      · obtain ⟨k,rfl,keys,distinct⟩ := suffix
        exact .inr ⟨by assumption,k,t,keys,distinct,rfl,rfl,rfl,rfl⟩
      · exact .inl ⟨by assumption,rfl,rfl,suffix.1.symm,suffix.2⟩

def Definition (stmts assembly exported : Bool) (s : Cursor) (out : Token × Array Frame.TemplateFormal × Option (Array String)) (t : Cursor) :=
  ∃ a, Required exported "pub" s a ∧ ∃ u, Required assembly "asm" a u ∧ Description stmts assembly u out t

theorem definition_iff : Reads (Frame.DeclarationFamily.reader stmts assembly exported) s out t ↔
    Definition stmts assembly exported s out t := by
  simp only [Frame.DeclarationFamily.reader,require_then,description_iff,Definition]

end Declared

end ViveProofs.Parser.Family
