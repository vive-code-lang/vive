-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Lists
import Vive.Surface.Frame.Family.Paths
import ViveProofs.Text.Scan

/-! A selected component beginning with `<` ends after that one byte.
    Splitting a row cannot introduce the lexer’s end marker. -/
namespace ViveProofs.Parser.Layout.Template.Selector
open Vive.Surface
open Frame.Selector (inName parts endAt origins indexPart)

private theorem openMark (h : Text.Suffix s k cs)
    (eq : String.extract.go₁ cs ⟨k⟩ ⟨i⟩ ⟨j⟩ = '<' :: tail) :
    ∃ rest, Text.Suffix s i ('<' :: rest) := by
  induction cs generalizing k with
  | nil => simp [String.extract.go₁] at eq
  | cons c cs ih =>
    rw [String.extract.go₁] at eq
    split at eq
    · rename_i hit
      cases String.Pos.mk.inj hit
      rw [String.extract.go₂] at eq
      split at eq
      · contradiction
      · cases (List.cons.inj eq).1
        exact ⟨_,h⟩
    · exact ih h.tail eq

private theorem component (s : String) (i : Nat) (live : i < s.utf8ByteSize) :
    s.extract ⟨i⟩ ⟨(endAt s i live).val⟩ ≠ "<eof>" := by
  intro eq
  have more := (endAt s i live).property
  have read := congrArg String.toList eq
  simp only [String.extract,if_neg (Nat.not_le.mpr more)] at read
  obtain ⟨tail,h⟩ := openMark (Text.Suffix.start s) read
  have stop : (endAt s i live).val = i+1 := by
    simp +decide [endAt,Id.run,h.getByte,h.scan,inName,Lexer.Offset.first]
  rw [stop] at eq
  have single := Text.Suffix.extract (xs := ['<']) (ys := tail) h
  change s.extract ⟨i⟩ ⟨i+1⟩ = "<" at single
  rw [single] at eq
  contradiction

structure Selected (t u : Token) : Prop where
  site : u.toSite = t.toSite
  role : u.role = t.role ∨ ∃ ty, u.role = .integer ty
  marker : u.text = "<eof>" → t.text = "<eof>"

private theorem selected (t : Token) (s : String) (role : TokenRole) (i : Nat) (out : List Token)
    (first : role = t.role ∨ ∃ ty, role = .integer ty) :
    (∀ u ∈ out, Selected t u) → ∀ u ∈ parts t s role i out, Selected t u := by
  fun_induction parts t s role i out with
  | case1 k acc live next txt token ih =>
    intro ok
    rw [parts,dif_pos live]
    apply ih
    intro a mem
    rcases List.mem_cons.mp mem with rfl | rest
    · refine ⟨rfl,?_,fun eq => False.elim (component s k live eq)⟩
      dsimp only [token]
      split
      · exact first
      · exact .inl rfl
    · exact ok _ rest
  | case2 k acc done =>
    rw [parts,dif_neg done]
    simp

private theorem plain (mem : u ∈ Frame.Selector.plain t) : Selected t u := by
  unfold Frame.Selector.plain at mem
  dsimp only at mem
  split at mem
  · have parsed (text : String) (role : TokenRole)
        (hit : u ∈ (if text.front.isDigit then [{t with text, role}] else parts t text role 0 []))
        (first : role = t.role ∨ ∃ ty, role = .integer ty) : Selected t u := by
      split at hit
      · obtain rfl := List.mem_singleton.mp hit
        refine ⟨rfl,first,?_⟩
        change text = "<eof>" → _
        rintro rfl
        contradiction
      · exact selected _ _ _ _ _ first (by simp) _ hit
    apply parsed _ _ mem
    split <;> simp
  · obtain rfl := List.mem_singleton.mp mem
    exact ⟨rfl,.inl rfl,id⟩

/-- The next bracket takes its supplier from the first index site. -/
theorem next_index (before : ∀ t ∈ pre, t.text ≠ "[") (bracket : b.text = "[") :
    origins (pre ++ b :: k :: rest) (site :: keys) =
      pre ++ b ::
        {k with sourceLine := site.sourceLine, sourceColumn := site.sourceColumn, part := indexPart k site} ::
        origins rest keys := by
  induction pre with
  | nil => simp [origins,bracket]
  | cons t ts ih =>
    have no := before t (by simp)
    have tail_ := ih (fun k h => before k (by simp [h]))
    cases ts <;> simp_all [origins]

private theorem provenance (mem : u ∈ origins ts keys) :
    ∃ v ∈ ts, u = v ∨ ∃ site ∈ keys,
      u = {v with sourceLine := site.sourceLine, sourceColumn := site.sourceColumn, part := indexPart v site} := by
  fun_induction origins ts keys with
  | case1 t key rest site sites mark ih =>
    rw [origins,if_pos mark] at mem
    simp only [List.mem_cons] at mem
    rcases mem with rfl | rfl | hit
    · exact ⟨_,by simp,.inl rfl⟩
    · exact ⟨key,by simp,.inr ⟨site,by simp,rfl⟩⟩
    obtain ⟨v,hv,rfl | ⟨where_,hs,rfl⟩⟩ := ih hit
    · exact ⟨_,by simp [hv],.inl rfl⟩
    · exact ⟨v,by simp [hv],.inr ⟨where_,by simp [hs],rfl⟩⟩
  | case2 t key rest site sites no ih =>
    rw [origins,if_neg no] at mem
    rcases List.mem_cons.mp mem with rfl | hit
    · exact ⟨_,by simp,.inl rfl⟩
    obtain ⟨v,hv,ok⟩ := ih hit
    exact ⟨v,List.mem_cons_of_mem _ hv,ok⟩
  | case3 ts keys stop =>
    rw [origins] at mem <;> try exact stop
    exact ⟨_,mem,.inl rfl⟩

private theorem restored {t : Token} (clean : ∀ v ∈ ts, Selected {t with role := .ordinary} v)
    (mem : u ∈ origins ts keys) : ∃ site ∈ t.toSite :: keys,
      Selected {t with role := .ordinary, sourceLine := site.sourceLine,
                       sourceColumn := site.sourceColumn, part := indexPart t site} u := by
  obtain ⟨v,hv,at_⟩ := provenance mem
  have h := clean v hv
  rcases at_ with rfl | ⟨site,at_,rfl⟩
  · refine ⟨t.toSite,by simp,?_⟩
    simpa [indexPart] using h
  · refine ⟨site,by simp [at_],?_,h.role,h.marker⟩
    change {v.toSite with sourceLine := site.sourceLine, sourceColumn := site.sourceColumn, part := indexPart v site} = _
    have eq : v.toSite = t.toSite := h.site
    have parts : indexPart v site = indexPart t site := by
      simp only [indexPart,Token.atCell,eq]
    rw [parts,h.site]

/-- An index takes its site from the packed path. A quoted root keeps
    its alternate place through selection while its fields stay ordinary. -/
theorem part (mem : u ∈ Frame.selectorParts t) :
    Selected t u ∨ ∃ keys, (t.role = .indexed keys ∨ ∃ place cell, t.role = .catalog place cell keys) ∧
      ∃ site ∈ t.toSite :: keys,
        Selected {t with role := .ordinary, sourceLine := site.sourceLine,
                         sourceColumn := site.sourceColumn, part := indexPart t site} u := by
  have clean := selected {t with role := .ordinary} t.text .ordinary 0 [] (.inl rfl) (by simp)
  unfold Frame.selectorParts at mem
  split at mem
  · rename_i keys eq
    exact .inr ⟨keys,.inl eq,restored clean mem⟩
  · rename_i place cell keys eq
    split at mem
    · contradiction
    · rename_i first tail split_
      rw [split_] at clean
      rcases List.mem_cons.mp mem with rfl | hit
      · have head := clean first (by simp)
        exact .inl ⟨head.site,.inl rfl,head.marker⟩
      · refine .inr ⟨keys,.inr ⟨place,cell,eq⟩,restored ?_ hit⟩
        exact fun v hv => clean v (List.mem_cons_of_mem _ hv)
  · exact .inl (plain mem)

theorem split_order (ts : Array Token) :
    (Frame.splitOperands ts).toList = ts.toList.foldl
      (fun (out : List Token) t => out ++ Frame.Selector.following out.getLast? t) [] := by
  unfold Frame.splitOperands
  rw [←Array.foldl_toList]
  symm
  apply List.foldl_hom (fun (out : Array Token) => out.toList)
  intro out t
  simp [List.foldl_push]

theorem split_part (ts : Array Token) :
    ∀ u ∈ (Frame.splitOperands ts).toList, ∃ t ∈ ts.toList,
      u ∈ Frame.selectorParts t ∨ Selected {t with role := .ordinary} u := by
  unfold Frame.splitOperands
  apply Array.foldl_induction (as := ts) (fun _ (out : Array Token) =>
    ∀ u ∈ out.toList, ∃ t ∈ ts.toList, u ∈ Frame.selectorParts t ∨ Selected {t with role := .ordinary} u)
  · change ∀ u ∈ [], _
    simp
  · intro i out prev u hit
    simp only [List.foldl_push,Array.toList_append,List.toList_toArray,List.mem_append] at hit
    rcases hit with mem | part
    · exact prev _ mem
    · refine ⟨ts[i],by simp,?_⟩
      unfold Frame.Selector.following at part
      split at part
      · split at part
        · exact .inr (selected _ _ _ _ _ (.inl rfl) (by simp) _ part)
        · exact .inl part
      · exact .inl part

theorem operands {ts : Array Token} (ok : ∀ t ∈ ts.toList, t.text ≠ "<eof>") :
    ∀ t ∈ (Frame.selectOperands ts).toList, t.text ≠ "<eof>" := by
  unfold Frame.selectOperands
  split
  · intro t hit eof
    obtain ⟨s,mem,raw | field⟩ := split_part ts t hit
    · rcases part raw with h | ⟨_,_,_,_,h⟩ <;> exact ok s mem (h.marker eof)
    · exact ok s mem (field.marker eof)
  · exact ok

end ViveProofs.Parser.Layout.Template.Selector
