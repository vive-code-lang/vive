-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.Cells
import ViveProofs.Parser.Path
import ViveProofs.Parser.Layout.Template.Parts
import ViveProofs.Parser.Number

/-! A literal family cell retains its spelling. A symbol collects
    its maximal dotted path and any code member or wildcard. -/
namespace ViveProofs.Parser.Family
open Vive.Surface

def Member (word : String) := word = "*" ∨ Vive.Identifier.valid word

open scoped Pass.Recursion

abbrev CellFields (actual : Bool) := Links (if actual then Named else fun _ name => validName name)

theorem cellFields_iff : Reads (Frame.Family.cellFields actual root) s v t ↔
    ∃ xs, CellFields actual s xs t ∧ spelling root xs = v := by
  cases actual
  · exact referenceFields_iff
  · exact selectorFields_iff

def IndexKey (s : Cursor) (v : String) (t : Cursor) (actual := false) :=
  let key := (token s).text
  let next := advance s
  if (token next).text = "." ∨ (token next).text = "::" then
    Vive.Identifier.valid key ∧ ∃ xs u, DeclaredFields next xs u ∧
      (token u).text = "::" ∧
      Vive.Identifier.valid (token (advance u)).text ∧
      spelling key xs ++ "::" ++ (token (advance u)).text = v ∧ advance (advance u) = t
  else (Frame.Family.indexSymbol key actual ∨ Grammar.Lexical.integer key) ∧ key = v ∧ next = t

theorem indexKey_iff : Reads (Frame.Family.indexKey actual) s v t ↔ IndexKey s v t actual := by
  simp only [Frame.Family.indexKey,IndexKey,reads_bind,reads_take,reads_peek]
  by_cases colon : (token (advance s)).text = "." ∨ (token (advance s)).text = "::"
  · simp [colon,reads_ite,Parser.fieldLabel,referenceFields_iff,and_assoc,exists_and_left]
    constructor
    · rintro (⟨valid,_,u,⟨xs,fs,rfl⟩,a,b,stop,spelled⟩ | ⟨no,no',_⟩)
      · exact ⟨valid,xs,u,fs,a,b,spelled,stop⟩
      · exact (colon.elim no no').elim
    · rintro ⟨valid,xs,u,fs,a,b,spelled,stop⟩
      exact .inl ⟨valid,_,u,⟨xs,fs,rfl⟩,a,b,stop,spelled⟩
  · have nd : (token (advance s)).text ≠ "." := fun h => colon (.inl h)
    have nc : (token (advance s)).text ≠ "::" := fun h => colon (.inr h)
    by_cases named : Frame.Family.indexSymbol (token s).text actual <;>
      simp [nd,nc,named,reads_ite,reads_discard,integer_read,Grammar.Lexical.integer_iff,and_assoc,exists_and_left]
    intros; exact and_comm

theorem IndexKey.span (h : IndexKey s v t actual) : Span s t := by
  simp only [IndexKey] at h
  split at h
  · obtain ⟨_,_,_,fields,_,_,_,rfl⟩ := h
    exact ((Span.advance.trans fields.span).trans .advance).trans .advance
  · rw [←h.2.2]; exact .advance

def Index (s : Cursor) (v : String) (t : Cursor) (actual := false) :=
  if (token s).text = "@" then ∃ key, IndexKey (advance s) key t actual ∧ "@" ++ key = v
  else IndexKey s v t actual

theorem index_iff : Reads (Frame.Family.index actual) s v t ↔ Index s v t actual := by
  by_cases marked : (token s).text = "@" <;>
    simp [Frame.Family.index,Index,marked,reads_ite,indexKey_iff,and_assoc,exists_and_left]

theorem Index.span (h : Index s v t actual) : Span s t := by
  unfold Index at h
  split at h
  · obtain ⟨_,key,_⟩ := h
    exact Span.advance.trans key.span
  · exact h.span

def OpenIndex (bare : Bool) (s : Cursor) :=
  (!bare || Frame.Template.adjacent s.tokens (s.pos-1)) && (token s).text == "["

private theorem nextIndex_iff : Reads (Frame.Family.nextIndex bare) s v t ↔
    if OpenIndex bare s then true = v ∧ advance s = t else false = v ∧ s = t := by
  cases v <;> cases bare <;> by_cases gap : Frame.Template.adjacent s.tokens (s.pos-1) <;>
    by_cases op : (token s).text = "[" <;>
    simp [Frame.Family.nextIndex,OpenIndex,gap,op,reads_bind,reads_ite,and_assoc]

def IndexStep (bare actual : Bool) (stem : String) (s : Cursor) (v : ForInStep String) (t : Cursor) :=
  if OpenIndex bare s then
    ∃ index u, Index (advance s) index u actual ∧ (token u).text = "]" ∧
      ∃ xs, CellFields actual (advance u) xs t ∧ .yield (spelling (stem ++ "[" ++ index ++ "]") xs) = v
  else .done stem = v ∧ s = t

abbrev Indices (bare : Bool) (stem : String) (s : Cursor) (v : String) (t : Cursor) (actual := false) :=
  Steps (IndexStep bare actual) stem s v t

private def step (bare actual : Bool) (stem : String) : Parse (ForInStep String) := do
  if ← Frame.Family.nextIndex bare then
    let i ← Frame.Family.index actual
    expect "]"
    return .yield (← Frame.Family.cellFields actual (stem ++ "[" ++ i ++ "]"))
  return .done stem

private theorem step_eq : Reads (step bare actual stem) s v t ↔ IndexStep bare actual stem s v t := by
  simp only [step,IndexStep,reads_bind,nextIndex_iff]
  by_cases bracket : OpenIndex bare s <;>
    simp [bracket,reads_ite,index_iff,cellFields_iff,and_assoc,exists_and_left]
  constructor
  · rintro ⟨index,u,hit,close,_,⟨xs,fields,rfl⟩,eq⟩; exact ⟨index,u,hit,close,xs,fields,eq⟩
  · rintro ⟨index,u,hit,close,xs,fields,eq⟩; exact ⟨index,u,hit,close,_,⟨xs,fields,rfl⟩,eq⟩

theorem indices_iff : Reads (Frame.Family.indices stem bare actual) s v t ↔ Indices bare stem s v t actual := by
  have eq : Frame.Family.indices stem bare actual = Pass.Recursion.loop (step bare actual) stem := by
    unfold Frame.Family.indices step
    simp only [pure_bind,bind_pure]
    rfl
  rw [eq,loop_iff]
  have same : (fun arg => Reads (step bare actual arg)) = IndexStep bare actual := by
    funext a b c d
    exact propext step_eq
  rw [same]

theorem Indices.span (h : Indices bare stem s v t actual) : Span s t := by
  induction h with
  | done last =>
    simp [IndexStep] at last
    obtain ⟨_,_,rfl⟩ := last
    exact .refl
  | more next _ ih =>
    simp [IndexStep] at next
    obtain ⟨_,_,_,index,_,_,fields,_⟩ := next
    exact ((Span.advance.trans index.span).trans .advance).trans (fields.span.trans ih)

def Qualified (bare : Bool) (stem : String) (s : Cursor) (value : String) (t : Cursor) (actual := false) :=
  if (token s).text = "::" then
    let word := (token (advance s)).text
    Member word ∧
      ∃ fs, DeclaredFields (advance (advance s)) fs t ∧ spelling (stem ++ "::" ++ word) fs = value
  else Indices bare stem s value t actual

theorem qualified_iff : Reads (Frame.Family.qualified stem bare actual) s v t ↔ Qualified bare stem s v t actual := by
  simp only [Frame.Family.qualified,Qualified,Member,reads_bind]
  by_cases cp : (token s).text = "::" <;> simp [cp,indices_iff,referenceFields_iff,reads_ite,and_assoc,exists_and_left]

theorem Qualified.span (q : Qualified bare stem s v t actual) : Span s t := by
  unfold Qualified at q
  split at q
  · obtain ⟨_,_,fields,_⟩ := q
    exact (Span.advance.trans .advance).trans fields.span
  · exact q.span

abbrev Quoted := Vive.Core.ByteLiterals.quoted
def NumericOrBound (word : String) :=
  (word.front.isDigit ∨ (Frame.Codes.qualified? word).isSome) ∨
    (word.front = '[' ∧ word.back = ']') ∨ (word.front = '(' ∧ word.back = ')')

def Value (s : Cursor) (v : String) (t : Cursor) (bare actual := false) : Prop :=
  let w := (token s).text
  if Quoted w then (Vive.Core.ByteLiterals.decode w).isOk ∧ w = v ∧ advance s = t
  else if Vive.Surface.Frame.Family.placeCell w actual then
    ∃ fields u, CellFields actual (advance s) fields u ∧ Qualified bare (spelling w fields) u v t actual
  else NumericOrBound w ∧ w = v ∧ advance s = t

theorem value_iff : Reads (Frame.Family.value bare actual) s v t ↔ Value s v t bare actual := by
  simp only [Frame.Family.value,Value,Quoted,NumericOrBound,reads_bind,reads_take]
  simp only [and_assoc,exists_and_left,exists_eq_left']
  by_cases q : Vive.Core.ByteLiterals.quoted (token s).text
  · simp only [q,↓reduceIte]
    cases Vive.Core.ByteLiterals.decode (token s).text <;> simp [Except.isOk,Except.toBool]
  · simp only [if_neg q,pure_bind]
    by_cases id : Vive.Surface.Frame.Family.placeCell (token s).text actual
    · simp only [id,↓reduceIte,reads_bind,cellFields_iff,qualified_iff]
      constructor
      · rintro ⟨_,u,⟨xs,f,rfl⟩,member⟩; exact ⟨xs,u,f,member⟩
      · rintro ⟨xs,u,f,member⟩; exact ⟨_,u,⟨xs,f,rfl⟩,member⟩
    · simp [id,reads_ite,Frame.Family.groupCell]

theorem Value.span (v : Value s word t bare actual) : Span s t ∧ s.pos < t.pos := by
  simp only [Value] at v
  split at v
  · rw [←v.2.2]; exact ⟨.advance,Nat.lt_succ_self _⟩
  split at v
  · obtain ⟨xs,u,fields,label⟩ := v
    have tail := fields.span.trans label.span
    exact ⟨Span.advance.trans tail,tail.2⟩
  · rw [←v.2.2]; exact ⟨.advance,Nat.lt_succ_self _⟩

def Isolated (s : Cursor) (last : Nat) : Prop :=
  let i := s.pos - 1
  let left := s.pos = 0 ∨ ¬Layout.Template.Touch s.tokens i ∨ s.tokens[i]!.text ∈ ["[","(",","]
  let right := ¬Layout.Template.Touch s.tokens (s.pos+last) ∨ (token s (last+1)).text ∈ [",","]",")","<eof>"]
  left ∧ right

private theorem isolated_iff : Frame.Family.isolated s last ↔ Isolated s last := by
  simp [Frame.Family.isolated,Isolated,← Layout.Template.adjacent_iff,or_assoc,token,Cursor.tokenAt,Nat.add_assoc]

def NumberFits (s : Cursor) (n : Frame.Family.NumberCell) : Prop :=
  ∀ i ∈ n.typeAt?, ∃ r, Frame.StaticWord.integer? (token s i).text = some r ∧
    r.lower ≤ n.number ∧ n.number ≤ r.upper

private theorem admits_iff (s : Cursor) (n : Frame.Family.NumberCell) :
    n.admits s ↔ NumberFits s n := by
  unfold Frame.Family.NumberCell.admits NumberFits
  cases n.typeAt? with
  | none => simp
  | some i =>
    have at_i : s.tokenAt (s.pos+i) = token s i := rfl
    cases h : Frame.StaticWord.integer? (token s i).text <;>
      simp [at_i,h,Vive.Core.IntDomain.contains,Vive.Core.IntDomain.full]

def RowValue (s : Cursor) (v : String) (t : Cursor) : Prop :=
  if (token s).text.front.isDigit then (token s).text = v ∧ advance s = t else
  if let some n := Frame.Family.numberCell? s then
    n.spelling s = v ∧ {s with pos := s.pos+n.last+1} = t ∧ NumberFits s n ∧ Isolated s n.last
  else if Parser.power (token s).text = 0 then Value s v t else
    Isolated s 0 ∧ (token s).text = v ∧ advance s = t

theorem rowValue_iff : Reads Frame.Family.rowValue s v t ↔ RowValue s v t := by
  unfold Frame.Family.rowValue RowValue
  simp only [reads_bind,reads_get,and_assoc,exists_and_left,exists_eq_left']
  have here : s.tokenAt = token s := rfl
  simp only [here]
  by_cases natural : (token s).text.front.isDigit
  · simp [natural,and_assoc,exists_eq_left',and_comm]
  simp only [natural,Bool.false_eq_true,↓reduceIte]
  cases Frame.Family.numberCell? s with
  | some c =>
    simp only [← admits_iff]
    by_cases valid : c.admits s <;> simp [valid,reads_ite,isolated_iff,and_left_comm,and_assoc,exists_and_left,and_comm]
  | none =>
    by_cases plain : Parser.power (token s).text = 0 <;>
      simp [plain,value_iff,isolated_iff,reads_ite,
        and_assoc,exists_and_left,and_comm,or_assoc]

theorem RowValue.span (cell : RowValue s w t) : Span s t ∧ s.pos < t.pos := by
  unfold RowValue at cell
  split at cell
  · rw [←cell.2]; exact ⟨.advance,Nat.lt_succ_self _⟩
  split at cell
  · rw [←cell.2.1]; exact ⟨⟨rfl,by dsimp; omega⟩,by dsimp; omega⟩
  split at cell
  · exact cell.span
  · rw [←cell.2.2]; exact ⟨.advance,Nat.lt_succ_self _⟩

end ViveProofs.Parser.Family
