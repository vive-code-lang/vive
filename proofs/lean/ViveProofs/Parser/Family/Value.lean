-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.Cells
import ViveProofs.Parser.Path
import ViveProofs.Parser.Layout.Template.Parts
import ViveProofs.Parser.Number
import ViveProofs.Grammar.ByteLiterals

/-! A literal family cell retains its spelling. A symbol collects
    its maximal dotted path and any code member or wildcard. -/
namespace ViveProofs.Parser.Family
open Vive.Surface

def Member (word : String) := word = "*" ∨ Frame.placeWord word

open scoped Pass.Recursion

abbrev CellFields := Links (fun _ word => Frame.placeWord word)

theorem cellLabel_iff : Reads Frame.Family.cellLabel s n t ↔
    token s = n ∧ Frame.placeWord n.text ∧ advance s = t := by
  unfold Frame.Family.cellLabel readName
  simp only [reads_bind,reads_take,reads_get,and_assoc,exists_and_left,exists_eq_left']
  by_cases eq : token s = n <;> split <;> simp_all

def cellPath (root : String) (fields : List Token) :=
  fields.foldl (fun s t => s ++ "." ++ t.operandName.text) root

theorem cellFields_iff : Reads (Frame.Family.cellFields root) s v t ↔
    ∃ xs, CellFields s xs t ∧ cellPath root xs = v := by
  let add := fun (s : String) (t : Token) => s ++ "." ++ t.operandName.text
  have eq : Frame.Family.cellFields root = Pass.Recursion.loop (fieldStep Frame.Family.cellLabel add) root := by
    unfold Frame.Family.cellFields dottedFields fieldStep
    simp only [pure_bind,bind_pure,map_eq_pure_bind,bind_assoc]
    rfl
  rw [eq,fieldLoop_iff (allowed := fun _ word => Frame.placeWord word) (fun _ _ _ => cellLabel_iff)]
  rfl

def MemberKey (symbol : String) (s : Cursor) (v : String) (t : Cursor) :=
  Member (token s).text ∧ ∃ fs, CellFields (advance s) fs t ∧
    cellPath (symbol ++ "::" ++ (token s).text) fs = v

theorem memberKey_iff : Reads (Frame.Family.memberKey name) s v t ↔ MemberKey name s v t := by
  simp [Frame.Family.memberKey,MemberKey,Member,reads_ite,cellFields_iff,and_assoc,exists_and_left]

theorem MemberKey.span (q : MemberKey name s v t) : Span s t := by
  obtain ⟨_,_,fields,_⟩ := q
  exact Span.advance.trans fields.span

def IndexKey (s : Cursor) (v : String) (t : Cursor) :=
  let key := (token s).text
  let next := advance s
  if (token next).text = "." ∧ Vive.Text.hasPair key ':' ∧ Frame.Family.pathCell key true then
    ∃ xs, CellFields next xs t ∧ cellPath key xs = v
  else if (token next).text = "." ∨ (token next).text = "::" then
    Frame.Family.placeCell key ∧ ∃ xs u, CellFields next xs u ∧
      (token u).text = "::" ∧
      MemberKey (cellPath key xs) (advance u) v t
  else (Frame.Family.placeCell key ∨ Grammar.Lexical.integer key) ∧ (token s).placeKey.text = v ∧ next = t

theorem indexKey_iff : Reads (Frame.Family.indexKey) s v t ↔ IndexKey s v t := by
  simp only [Frame.Family.indexKey,IndexKey,reads_bind,reads_take,reads_peek]
  by_cases supplied : (token (advance s)).text = "." ∧ Vive.Text.hasPair (token s).text ':' ∧ Frame.Family.pathCell (token s).text true
  · simp [supplied,and_assoc,exists_and_left,cellFields_iff]
  simp [supplied,and_assoc,exists_and_left]
  by_cases colon : (token (advance s)).text = "." ∨ (token (advance s)).text = "::"
  · simp [colon,reads_ite,memberKey_iff,cellFields_iff,and_assoc,exists_and_left]
    intro _
    constructor
    · rintro ⟨_,u,⟨xs,fs,rfl⟩,a,b⟩
      exact ⟨xs,u,fs,a,b⟩
    · rintro ⟨xs,u,fs,a,b⟩
      exact ⟨_,u,⟨xs,fs,rfl⟩,a,b⟩
  · have nd : (token (advance s)).text ≠ "." := fun h => colon (.inl h)
    have nc : (token (advance s)).text ≠ "::" := fun h => colon (.inr h)
    by_cases named : Frame.Family.placeCell (token s).text <;>
      simp [nd,nc,named,reads_ite,reads_discard,integer_read,Grammar.Lexical.integer_iff,and_assoc,exists_and_left]
    intros; exact and_comm

theorem IndexKey.span (h : IndexKey s v t) : Span s t := by
  simp only [IndexKey] at h
  split at h
  · obtain ⟨_,fields,_⟩ := h
    exact Span.advance.trans fields.span
  split at h
  · obtain ⟨_,_,_,fields,_,member⟩ := h
    exact ((Span.advance.trans fields.span).trans .advance).trans member.span
  · rw [←h.2.2]; exact .advance

def IndexValue (s : Cursor) (v : String) (t : Cursor) :=
  if let some n := Frame.Family.indexNumber? s then
    (token s).text ≠ "(" ∧ n.admits s ∧ 0 ≤ n.number ∧
      toString n.number = v ∧ {s with pos := s.pos+n.last+1} = t
  else IndexKey s v t

theorem indexValue_iff : Reads Frame.Family.indexValue s v t ↔ IndexValue s v t := by
  unfold Frame.Family.indexValue IndexValue
  simp only [reads_bind,reads_get,and_assoc,exists_and_left,exists_eq_left']
  have here : s.tokenAt = token s := rfl
  simp only [here]
  cases Frame.Family.indexNumber? s <;>
    simp [indexKey_iff,reads_ite,and_assoc,and_left_comm,and_comm]

theorem IndexValue.span (h : IndexValue s v t) : Span s t := by
  unfold IndexValue at h
  split at h
  · rw [←h.2.2.2.2]; exact ⟨rfl,by dsimp; omega⟩
  · exact h.span

def Index (s : Cursor) (v : String) (t : Cursor) :=
  if (token s).text = "@" then ∃ key, IndexValue (advance s) key t ∧ "@" ++ key = v
  else IndexValue s v t

theorem index_iff : Reads (Frame.Family.index) s v t ↔ Index s v t := by
  by_cases marked : (token s).text = "@" <;>
    simp [Frame.Family.index,Index,marked,reads_ite,indexValue_iff,and_assoc,exists_and_left]

theorem Index.span (h : Index s v t) : Span s t := by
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

def IndexStep (bare : Bool) (stem : String) (s : Cursor) (v : ForInStep String) (t : Cursor) :=
  if OpenIndex bare s then
    ∃ index u, Index (advance s) index u ∧ (token u).text = "]" ∧
      ∃ xs, CellFields (advance u) xs t ∧ .yield (cellPath (stem ++ "[" ++ index ++ "]") xs) = v
  else .done stem = v ∧ s = t

abbrev Indices (bare : Bool) (stem : String) (s : Cursor) (v : String) (t : Cursor) :=
  Steps (IndexStep bare) stem s v t

private def step (bare : Bool) (stem : String) : Parse (ForInStep String) := do
  if ← Frame.Family.nextIndex bare then
    let i ← Frame.Family.index
    expect "]"
    return .yield (← Frame.Family.cellFields (stem ++ "[" ++ i ++ "]"))
  return .done stem

private theorem step_eq : Reads (step bare stem) s v t ↔ IndexStep bare stem s v t := by
  simp only [step,IndexStep,reads_bind,nextIndex_iff]
  by_cases bracket : OpenIndex bare s <;>
    simp [bracket,reads_ite,index_iff,cellFields_iff,and_assoc,exists_and_left]
  constructor
  · rintro ⟨index,u,hit,close,_,⟨xs,fields,rfl⟩,eq⟩; exact ⟨index,u,hit,close,xs,fields,eq⟩
  · rintro ⟨index,u,hit,close,xs,fields,eq⟩; exact ⟨index,u,hit,close,_,⟨xs,fields,rfl⟩,eq⟩

theorem indices_iff : Reads (Frame.Family.indices stem bare) s v t ↔ Indices bare stem s v t := by
  have eq : Frame.Family.indices stem bare = Pass.Recursion.loop (step bare) stem := by
    unfold Frame.Family.indices step
    simp only [pure_bind,bind_pure]
    rfl
  rw [eq,loop_iff]
  have same : (fun arg => Reads (step bare arg)) = IndexStep bare := by
    funext a b c d
    exact propext step_eq
  rw [same]

theorem Indices.span (h : Indices bare stem s v t) : Span s t := by
  induction h with
  | done last =>
    simp [IndexStep] at last
    obtain ⟨_,_,rfl⟩ := last
    exact .refl
  | more next _ ih =>
    simp [IndexStep] at next
    obtain ⟨_,_,_,index,_,_,fields,_⟩ := next
    exact ((Span.advance.trans index.span).trans .advance).trans (fields.span.trans ih)

/-- Joining a field or index preserves its suffix and the root's physical place. -/
theorem private_selector (root : Vive.Surface.Token) (suffix : String) (nonempty : suffix ≠ "") :
    Frame.Family.placePath root (root.text ++ suffix) = root.placeKey.text ++ suffix := by
  have neq : root.text ++ suffix ≠ root.text := by
    intro eq
    exact nonempty (String.ext (by simpa using congrArg String.data eq))
  have rest : (root.text ++ suffix).drop root.text.length = suffix := by
    apply String.ext
    simp [Text.drop_eq,String.length]
  unfold Frame.Family.placePath Vive.Surface.Token.placeKey
  split <;> simp_all

def Opened (s : Cursor) (product : Bool) (t : Cursor) :=
  if product then
    (token s).text = "(" ∧ (token (advance s)).text = ".." ∧
      (token (advance (advance s))).text = ")" ∧ advance (advance (advance s)) = t
  else ((token s).text ≠ "(" ∨ (token (advance s)).text ≠ "..") ∧ s = t

theorem opened_iff : Reads Frame.Family.opened s product t ↔ Opened s product t := by
  have next : token s 1 = token (advance s) := rfl
  by_cases left : (token s).text = "(" <;> by_cases dots : (token (advance s)).text = ".." <;>
    cases product <;> simp [Frame.Family.opened,Opened,next,left,dots,and_assoc,exists_and_left]

theorem Opened.span (h : Opened s product t) : Span s t := by
  unfold Opened at h
  split at h
  · rw [←h.2.2.2]
    exact (Span.advance.trans .advance).trans .advance
  · rw [←h.2]
    exact .refl

def Qualified (root : Vive.Surface.Token) (bare : Bool) (stem : String) (s : Cursor) (value : String) (t : Cursor) :=
  if (token s).text = "::" then
    ∃ member u, MemberKey stem (advance s) member u ∧ Indices bare member u value t
  else Opened s true t ∧ stem ++ "(..)" = value ∨
    Opened s false s ∧ ∃ path, Indices bare stem s path t ∧ Frame.Family.placePath root path = value

theorem qualified_iff : Reads (Frame.Family.qualified root stem bare) s v t ↔ Qualified root bare stem s v t := by
  simp only [Frame.Family.qualified,Qualified,reads_bind]
  by_cases cp : (token s).text = "::" <;>
    simp [cp,indices_iff,memberKey_iff,opened_iff,Opened,reads_ite,and_assoc,exists_and_left,or_comm]
  rw [and_comm (a := stem ++ "(..)" = v)]

theorem Qualified.span (q : Qualified root bare stem s v t) : Span s t := by
  unfold Qualified at q
  split at q
  · obtain ⟨_,_,member,path⟩ := q
    exact Span.advance.trans (member.span.trans path.span)
  · rcases q with ⟨opening,_⟩ | ⟨_,_,path,_⟩
    · exact opening.span
    · exact path.span

abbrev Quoted := Vive.Core.ByteLiterals.quoted
/-- A declaration can erase a stored width only after checking its
    primitive representation. An untyped numeral has no width to erase. -/
def PrimitiveNumber (w : String) (n : Int) :=
  Frame.integerCell? w = some (none,n) ∨
  ∃ name rep, Frame.integerCell? w = some (some name,n) ∧
    Frame.StaticWord.integer? name = some rep ∧ rep.lower ≤ n ∧ n ≤ rep.upper

theorem primitive_iff (w : String) (n : Int) :
    Frame.primitiveCell? w = some n ↔ PrimitiveNumber w n := by
  unfold PrimitiveNumber Frame.primitiveCell? Frame.integerCell?
  split
  · rename_i name v h
    cases rep : Frame.StaticWord.integer? name with
    | none => by_cases wrap : w = Frame.integerSpelling (some name) v <;> simp [rep,wrap,and_assoc]
    | some r =>
      by_cases ok : r.lower ≤ v ∧ v ≤ r.upper
      · simp [rep,Vive.Core.IntDomain.contains,Vive.Core.IntDomain.full,ok,and_assoc]
        intro eq; subst n; exact ok
      · simp [rep,Vive.Core.IntDomain.contains,Vive.Core.IntDomain.full,ok]
  · rename_i other
    simp
    constructor
    · rintro ⟨ty,h⟩
      cases ty with
      | none => exact .inl h
      | some t => exact (other _ _ h).elim
    · rintro (h | ⟨t,h,_⟩) <;> exact ⟨_,h⟩

def NumberOrGroup (word : String) :=
  word.front.isDigit ∨
    (word.front = '[' ∧ word.back = ']') ∨ ((word.back = ')' ∨ negativeCell word) ∧ (word.front = '(' ∨ ∃ n, PrimitiveNumber word n))

def Value (s : Cursor) (v : String) (t : Cursor) (bare := false) : Prop :=
  let w := (token s).text
  if Quoted w then (Vive.Core.ByteLiterals.decode w).isOk ∧ w = v ∧ advance s = t
  else if Vive.Surface.Frame.Family.placeCell w then
    ∃ fields u, CellFields (advance s) fields u ∧ Qualified (token s) bare (cellPath w fields) u v t
  else NumberOrGroup w ∧ w = v ∧ advance s = t

theorem value_iff : Reads (Frame.Family.value bare) s v t ↔ Value s v t bare := by
  simp only [Frame.Family.value,Value,Quoted,NumberOrGroup,reads_bind,reads_take]
  simp only [and_assoc,exists_and_left,exists_eq_left']
  by_cases q : Vive.Core.ByteLiterals.quoted (token s).text
  · simp only [q,↓reduceIte]
    rw [Grammar.ByteLiterals.decoded,←Grammar.ByteLiterals.measured]
    cases Vive.Core.ByteLiterals.measure (token s).text <;> simp [Except.isOk,Except.toBool]
  · simp only [if_neg q,pure_bind]
    by_cases id : Vive.Surface.Frame.Family.placeCell (token s).text
    · simp only [id,↓reduceIte,reads_bind,cellFields_iff,qualified_iff]
      constructor
      · rintro ⟨_,u,⟨xs,f,rfl⟩,member⟩; exact ⟨xs,u,f,member⟩
      · rintro ⟨xs,u,f,member⟩; exact ⟨_,u,⟨xs,f,rfl⟩,member⟩
    · simp [id,reads_ite,Frame.Family.groupCell,Option.isSome_iff_exists,primitive_iff]

theorem Value.span (v : Value s word t bare) : Span s t ∧ s.pos < t.pos := by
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

theorem admits_iff (s : Cursor) (n : Frame.Family.NumberCell) :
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
  if Vive.Core.ByteLiterals.packed (token s).text then
    (Vive.Core.ByteLiterals.decodePacked (token s).text).isOk ∧ (token s).text = v ∧ advance s = t else
  if let some n := Frame.Family.numberCell? s then
    n.spelling s = v ∧ {s with pos := s.pos+n.last+1} = t ∧ NumberFits s n ∧ Isolated s n.last
  else Value s v t

theorem rowValue_iff : Reads Frame.Family.rowValue s v t ↔ RowValue s v t := by
  unfold Frame.Family.rowValue RowValue
  simp only [reads_bind,reads_get,and_assoc,exists_and_left,exists_eq_left']
  have here : s.tokenAt = token s := rfl
  simp only [here]
  by_cases natural : (token s).text.front.isDigit
  · simp [natural,and_assoc,exists_eq_left',and_comm]
  simp only [natural,Bool.false_eq_true,↓reduceIte]
  by_cases packed : Vive.Core.ByteLiterals.packed (token s).text
  · simp only [packed,↓reduceIte]
    cases Vive.Core.ByteLiterals.decodePacked (token s).text <;> simp [Except.isOk,Except.toBool,and_comm]
  simp only [if_neg packed,pure_bind]
  cases Frame.Family.numberCell? s with
  | some c =>
    simp only [← admits_iff]
    by_cases valid : c.admits s <;> simp [valid,reads_ite,isolated_iff,and_left_comm,and_assoc,exists_and_left,and_comm]
  | none => simp [value_iff]

theorem RowValue.span (cell : RowValue s w t) : Span s t ∧ s.pos < t.pos := by
  unfold RowValue at cell
  split at cell
  · rw [←cell.2]; exact ⟨.advance,Nat.lt_succ_self _⟩
  split at cell
  · rw [←cell.2.2]; exact ⟨.advance,Nat.lt_succ_self _⟩
  split at cell
  · rw [←cell.2.1]; exact ⟨⟨rfl,by dsimp; omega⟩,by dsimp; omega⟩
  exact cell.span

end ViveProofs.Parser.Family
