-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Headers.Origin

/-! A logical header starts on its original declaration keyword
    after the optional public marker. On one source line its
    recorded position is the exact Unicode column of that token. -/
namespace ViveProofs.Parser.Headers
open Vive.Source (Line)
open Vive.Surface (Site Token)
open Grammar.Lexer (Located Scan advance)

def Keyword (x : Token) := x.text ∈ ["policy","fn","proc","signature","extern","asm"]

theorem Initial.member (h : Initial ts t) : t ∈ ts.toList := by
  rcases h with ⟨hit,_⟩|⟨_,hit⟩ <;> exact Array.mem_toList_iff.mpr (Array.mem_of_getElem? hit)

theorem Initial.spelled (h : Initial ts x) : (spelling ts)[0]? = some x := by
  rcases h with ⟨hit,no⟩ | ⟨pub,hit⟩
  · simp [spelling,exported,hit,no]
  obtain ⟨_,at_,eq⟩ := Option.map_eq_some.mp pub
  have bound := (Array.getElem?_eq_some_iff.mp hit).1
  have live : 0 < ts.size-1 := by omega
  simp [spelling,exported,at_,eq,Array.getElem?_extract,live,hit]
  exact (Array.getElem?_eq_some_iff.mp hit).2

theorem Procedure.keyword (h : Procedure public_ file scope roles s val t) : Keyword (token s) := by
  cases h with
  | proc access _ body =>
    unfold Access at access
    split at access
    next yes => simp only [Bool.and_eq_true,beq_iff_eq] at yes; simp [Keyword,yes.2]
    next => have kw := body.keyword; rw [←access.2] at kw; simpa [Keyword] using List.mem_cons_of_mem "policy" (List.mem_append_left ["extern","asm"] kw)

private theorem kept (h : Preparation path ts prep) (start : (spelling ts)[0]? = some x) (local_ : x.text ≠ "extern") :
    prep.tokens[0]? = some x := by
  unfold Preparation at h
  dsimp only at h
  rw [if_neg (by simp [Direct.word,start,local_])] at h
  obtain ⟨_,_,_,_,_,permit,raw,rfl⟩ := h
  exact raw.first (readPeer_first permit start)

theorem Tokens.keyword (h : Tokens path file ts table defaults qualifier out #[] types?) (start : (spelling ts)[0]? = some x) : Keyword x := by
  by_cases ext : x.text = "extern"
  · simp [Keyword,ext]
  obtain ⟨_,prep,norm,selected,subst,_,_,read,_⟩ := h
  change Procedure (exported ts) file _ _ {path,tokens := norm,typeName? := types?,
    signatureTypes? := Vive.Surface.Frame.Logical.borrowedTypes? norm 0 selected} _ _ at read
  have some_ : norm[0]? = some x := subst.first (kept prep start ext)
  simpa [token,some_] using read.keyword

def Spelling (path : String) (n : Nat) (text : String) (col : Nat) :=
  ∃ ts t pre tail, Scanned path n text ts ∧ Initial ts t ∧ Keyword t ∧
    Located (.atPosition n 1) text.toList t ∧ text.toList = pre ++ t.text.toList ++ tail ∧
    t.line = n ∧ t.column = col ∧ col = pre.length+1

structure Point (path : String) (file : Option String) (n : Nat) (text : String) (row : Line) : Prop where
  file : row.file = file
  number : row.number = n
  spelling : Spelling path n text row.column

theorem Point.column (h : Point path f n text row) : 0 < row.column ∧ row.column ≤ text.length := by
  obtain ⟨_,t,p,tail,_,_,kw,_,eq,_,_,col⟩ := h.spelling
  have len : 0 < t.text.toList.length := by
    simp only [Keyword,List.mem_cons,List.not_mem_nil,or_false] at kw
    rcases kw with h|h|h|h|h|h <;> rw [h] <;> decide
  change 0 < row.column ∧ row.column ≤ text.toList.length
  rw [eq,col]
  simp only [List.length_append]
  omega

theorem Tokens.point (h : Tokens path file changed table defaults q out #[] types?) (raw : Scanned path n text ts)
    (one : '\n' ∉ text.toList)
    (same : ∀ x, Initial ts x → ∃ y, Initial changed y ∧ y.toSite = x.toSite ∧ (Keyword y → Keyword x)) :
    Point path file n text out.declaration.header := by
  obtain ⟨x,orig,_⟩ := initial raw.terminated
  obtain ⟨y,marker,site,kind⟩ := same x orig
  have start := marker.spelled
  obtain ⟨source,row,col⟩ := h.site start
  rw [site] at row col
  have kw := kind (h.keyword start)
  have ne : x.text ≠ "<eof>" := by intro e; simp [Keyword,e] at kw
  have loc : Located (.atPosition n 1) text.toList x := by
    obtain ⟨body,eq,all⟩ := Scan.locations raw
    have m := orig.member
    rw [eq] at m
    rcases List.mem_append.mp m with here | last
    · exact all x here
    exact (ne (by rw [List.mem_singleton.mp last]; rfl)).elim
  obtain ⟨pre,tail,eq,site⟩ := loc.source
  have before : Grammar.Lexer.SingleLine pre := by
    intro c m same
    cases same; rw [eq] at one
    exact one (List.mem_append_left _ m)
  rw [Grammar.Lexer.advance_same _ _ before, Nat.add_comm] at site
  have number : x.line = n := by rw [site]; rfl
  have column : x.column = pre.length+1 := by rw [site]; rfl
  exact ⟨source,row.trans number,ts,x,pre,tail,raw,orig,kw,loc,by rw [eq,List.append_assoc],number,col.symm,col.trans column⟩

theorem Source.point (h : Source path file n text table defaults q out) (one : '\n' ∉ text.toList) :
    Point path file n text out.declaration.header := by
  obtain ⟨_,scan,tokens⟩ := h
  exact tokens.point scan one (fun x h => ⟨x,h,rfl,id⟩)

end ViveProofs.Parser.Headers
