-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Codes.Rewrite
import ViveProofs.Codes.Qualified

namespace ViveProofs.Codes

open Vive.Surface.Frame
open Vive.Source (labelName)
open Vive.Surface (Token)

theorem Group.member_iff (h : Group g decl) : g.byName[key]? = some n ↔ Has decl key n := by
  rw [h.index.get]
  refine ⟨fun hit => ⟨_,h.numbered,hit⟩,?_⟩
  rintro ⟨_,numbered,hit⟩
  rwa [h.numbered.unique numbered]

namespace Subset

/-- A comma passes through with its original site. Each member token
    supplies the wire value assigned to its name by the declaration. -/
inductive Items (decl : List String) : List Token → List Token → Prop where
  | nil : Items decl [] []
  | sep (comma : t.text = ",") (more : Items decl ts ys) : Items decl (t::ts) (t::ys)
  | item (name : t.text ≠ ",") (wire : Has decl (labelName t.operandName.text) n) (more : Items decl ts ys) :
      Items decl (t::ts) (token t n::ys)

def Interior (t : Token) := labelName t.operandName.text ≠ "[" ∧ t.text ≠ "]" ∧ labelName t.operandName.text ≠ "*"

theorem Items.sites (part : Items decl ts ys) : ys.map Token.toSite = ts.map Token.toSite := by
  induction part <;> simp [token, *]

variable {g : CodeGroup} {codes : Codes} {decl : List String} {f path : String}
  {key : Token} (group : group? (codes.atSite key.toSite) f = some g) (model : Group g decl)
include group model

private theorem hit (t : Token) (ok : Interior t) :
    fragment (codes.atSite key.toSite) path pre t f (labelName t.operandName.text) = .ok xs ↔ ∃ n, Has decl (labelName t.operandName.text) n ∧ xs = [token t n] := by
  simp only [fragment,group,ok.1,ok.2.2,false_and,↓reduceIte,←model.member_iff]
  cases g.byName[labelName t.operandName.text]? <;> simp [unknown,Vive.Surface.failAt,eq_comm]

omit group model in
private theorem plain (eq : reference codes sub t ts = none) :
    RewriteFrom codes path sub pre (t::ts) (.ok out) ↔
      RewriteFrom codes path (if t.text == "]" then none else sub) (pre ++ [t]) ts (.ok out) := by
  constructor
  · intro h
    cases h with
    | plain _ more => exact more
    | named other => rw [eq] at other; contradiction
  · exact .plain eq

omit group model in
private theorem named (eq : reference codes sub t ts = some ⟨fam,k,e,.ordinal⟩) :
    RewriteFrom codes path sub pre (t::ts) (.ok out) ↔ ∃ xs, fragment (atRef codes sub t) path pre t fam k = .ok xs ∧
      RewriteFrom codes path (if k == "[" then some (fam,t.toSite) else sub) (pre ++ xs) (ts.drop e) (.ok out) := by
  constructor
  · intro h
    cases h with
    | plain other => rw [eq] at other; contradiction
    | named other entry tail => cases Option.some.inj (eq.symm.trans other); exact ⟨_,entry,tail⟩
  · rintro ⟨xs,x,y⟩; exact .named eq x y

theorem items_iff (ts : List Token) (body : ∀ t ∈ ts, Interior t) (close : end_.text = "]") :
    RewriteFrom codes path (some (f,key.toSite)) pre (ts ++ end_::rest) (.ok out) ↔ ∃ ys, Items decl ts ys ∧
      Rewrite codes path (pre ++ ys ++ [end_]) rest (.ok out) := by
  induction ts generalizing pre with
  | nil =>
    rw [List.nil_append,plain (by simp [reference,close])]
    simp [close]
    refine ⟨fun done => ⟨[],.nil,by simpa using done⟩,?_⟩
    rintro ⟨ys,part,tail⟩
    cases part; simpa using tail
  | cons t ts ih =>
    have ok := body t (List.mem_cons_self ..)
    have loop {pre : List Token} := ih (pre:=pre) (fun u mem => body u (List.mem_cons_of_mem _ mem))
    rw [List.cons_append]
    by_cases comma : t.text = ","
    · rw [plain (by simp [reference,comma]),if_neg (by simp [comma]),loop]
      constructor
      · rintro ⟨ys,part,done⟩
        exact ⟨_,.sep comma part,by simpa [List.append_assoc] using done⟩
      · rintro ⟨ys,part,done⟩
        cases part with
        | sep _ tail => exact ⟨_,tail,by simpa [List.append_assoc] using done⟩
        | item not_ => contradiction
    · rw [named (fam:=f) (k:=labelName t.operandName.text) (e:=0) (by simp [reference,comma,ok.2.1])]
      simp only [atRef,Option.elim,beq_iff_eq,ok.1,↓reduceIte,List.drop_zero,hit group model t ok,loop]
      constructor
      · rintro ⟨xs,⟨n,wire,rfl⟩,ys,part,done⟩
        exact ⟨_,.item comma wire part,by simpa [List.append_assoc] using done⟩
      · rintro ⟨ys,part,done⟩
        cases part with
        | sep eq => contradiction
        | item _ h part => exact ⟨_,⟨_,h,rfl⟩,_,part,by simpa [List.append_assoc] using done⟩

theorem expand_iff (name : labelName key.operandName.text = f)
    (simple : CodeLabel.joined? key.operandName.text (codes.atSite key.toSite) = none)
    (start : pre.getLast?.any (·.text == "in")) (sep opening end_ : Token)
    (selector : sep.text = "::") (opened : opening.text = "[") (close : end_.text = "]")
    (body : ∀ t ∈ ts, Interior t) :
    Rewrite codes path pre (key::sep::opening::(ts ++ end_::tail)) (.ok out) ↔
    ∃ ys, Items decl ts ys ∧ Rewrite codes path (pre ++ [{key with text := "["}] ++ ys ++ [end_]) tail (.ok out) := by
  unfold Rewrite
  have marker : Vive.Identifier.valid "[" true = false := by decide
  rw [named (fam:=f) (k:="[") (e:=2) (by
    simp [reference,atRef,label,name,simple,selector,opened,show labelName "[" = "[" from rfl,marker])]
  simp only [atRef,Option.elim,fragment,group,start,and_self,↓reduceIte,Except.ok.injEq,beq_self_eq_true,List.drop_succ_cons,List.drop_zero]
  simp only [items_iff group model ts body close,exists_eq_left']

omit group model in
/-- Actual reader result for a qualified subset starting with
    the membership keyword. The rest resumes in the ordinary scope. -/
theorem resolved {d : Vive.Source.Declaration} (head : d.header.words = "codes" :: f :: opts)
    (keyword key sep opening end_ : Token) (declared : Codes.add prior d = .ok (codes.atSite key.toSite))
    (use_ : keyword.text = "in") (name : key.operandName.text = f)
    (selector : sep.text = "::") (opened : opening.text = "[") (close : end_.text = "]")
    (body : ∀ t ∈ ts, Interior t) :
    (codes.resolve path (keyword::key::sep::opening::(ts ++ end_::tail)).toArray).map Array.toList = .ok out ↔
      ∃ ys, Items (names d.body) ts ys ∧
        Rewrite codes path ([keyword,{key with text := "["}] ++ ys ++ [end_]) tail (.ok out) := by
  obtain ⟨g,scope,model⟩ := family head declared
  have valid := (added head declared).1.1
  have raw (t : Token) (k : String) (eq : t.text = k) (plain : Vive.Identifier.privateName k = false) :
      t.operandName.text = k := by simp [Token.operandName,Token.privateSpelling?,eq,plain]
  have keywordName := raw keyword "in" use_ (by decide)
  have miss : key.text ≠ "::" := by
    intro e
    rw [← name, raw key _ e (by decide)] at valid
    exact (by unfold Grammar.Lexical.Initial; decide : ¬ Grammar.Lexical.Initial ':') valid.1
  have dot : key.text ≠ "." := by
    intro e
    rw [← name, raw key _ e (by decide)] at valid
    exact (by unfold Grammar.Lexical.Initial; decide : ¬ Grammar.Lexical.Initial '.') valid.1
  rw [resolve_iff, List.toList_toArray]
  unfold Rewrite
  rw [plain (by simp [reference,label,keywordName,miss,dot,unjoinedLabel (show Grammar.Lexical.Name "in" by unfold Grammar.Lexical.Name Grammar.Lexical.Subsequent Grammar.Lexical.Initial; simp)])]
  simp only [ite_self,List.nil_append]
  exact expand_iff (pre:=[keyword]) scope model (by rw [name,symbolLabel valid])
    (by rw [name]; exact unjoinedSymbol valid) (by simp [use_]) sep opening end_ selector opened close body

end Subset

end ViveProofs.Codes
