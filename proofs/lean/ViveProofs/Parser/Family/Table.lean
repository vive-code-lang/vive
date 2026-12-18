-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.Header
import ViveProofs.CodeColumns.Values
import ViveProofs.Parser.Family.Literal
import ViveProofs.Parser.Path
import ViveProofs.Text.Cursor
import Vive.Core.Result.Lists

/-! A named table in the current code scope binds the members of the
    selected group in declaration order. Tuple rows include every column. -/
namespace ViveProofs.Parser.Family
open Vive.Surface

/-- Successful column resolution preserves declaration order and binds
    exactly one entry per name in the static iteration. -/
theorem bindings_shape (h : Frame.CodeColumns.bindings codes group n = .ok rows) :
    rows.size = group.members.size ∧ ∀ (i : Nat) row, rows[i]? = some row →
      row.size = n ∧ row[0]? = group.members[i]?.map (Vive.Source.spellLabel ∘ Prod.fst) := by
  unfold Frame.CodeColumns.bindings at h
  split at h
  rotate_left
  · split at h <;> try contradiction
    rename_i width
    simp only [beq_iff_eq] at width
    simp only [bind,pure,Except.bind,Except.pure,Except.ok.injEq] at h
    subst rows
    refine ⟨by simp,?_⟩
    intro i row hit
    rw [Array.getElem?_map] at hit
    obtain ⟨⟨name,k⟩,at_,rfl⟩ := Option.map_eq_some.mp hit
    simp [at_,width]
  obtain ⟨_,_,h⟩ := Vive.Core.Result.bind_ok h
  obtain ⟨fields,_,h⟩ := Vive.Core.Result.bind_ok h
  dsimp only at h
  split at h <;> try contradiction
  rename_i arity
  simp only [pure_bind] at h
  refine ⟨Vive.Core.Result.mapIdxM_size h,?_⟩
  intro i row rowAt
  obtain ⟨⟨name,k⟩,nameAt,entry⟩ := Vive.Core.Result.mapIdxM_source h rowAt
  dsimp only at entry
  split at entry <;> try contradiction
  rename_i width
  obtain ⟨values,ok,same⟩ := (CodeColumns.readCells_iff ..).mp entry
  have count := Vive.Core.Result.mapM_length ok
  simp only [beq_iff_eq] at arity width
  rw [←Array.length_toList,←Array.getElem?_toList,same]
  simp [count,width,arity,nameAt,Array.mkEmpty,Array.emptyWithCapacity,-List.length_tail]

def NamedTable (scope : Frame.Family.Scope) (key : String) (width : Nat) (rows : Array (Array String)) :=
  ∃ t, scope.codes.namedRows? key = some (.table t) ∧ scope.codes.group? key = none ∧
    t.width = width ∧ t.rows = rows

/-- Only an opened selector reads a product. Bare selectors read the
    catalog namespace and reject a table and code family of the same name. -/
def Contents (scope : Frame.Family.Scope) (key : String) (tuple : Bool) (width : Nat)
    (product : Bool) (rows : Array (Array String)) :=
  if product then
    ∃ fs, scope.fields? key = some fs ∧ (tuple = true → width = 2) ∧
      rows = Frame.Family.fieldRows fs tuple
  else NamedTable scope key width rows ∨ scope.codes.namedRows? key = none ∧
    ∃ group, scope.codes.group? key = some group ∧
      if tuple then Frame.CodeColumns.bindings scope.codes group width = .ok rows
      else rows = group.members.map (fun (word,_) => #[Vive.Source.spellLabel word])

theorem contents_iff : Frame.Family.Scope.resolveRows scope name tuple n product = .ok rows ↔
    Contents scope name tuple n product rows := by
  unfold Frame.Family.Scope.resolveRows Contents NamedTable
  cases product
  · cases scope.codes.namedRows? name with
    | none =>
      cases scope.codes.group? name with
      | none => cases scope.fields? name <;> simp
      | some _ => cases tuple <;> simp [eq_comm]
    | some found =>
      cases found with
      | invalid _ => simp
      | table t => cases scope.codes.group? name <;> by_cases w : t.width = n <;> simp [w]
  · cases scope.fields? name with
    | none => simp
    | some fs => cases tuple <;> by_cases arity : n = 2 <;> simp [arity] <;> exact eq_comm

theorem NamedTable.checked (h : NamedTable scope key n rows) (mem : xs ∈ rows.toList) :
    xs.size = n ∧ ∀ x ∈ xs.toList, '\n' ∉ x.toList := by
  obtain ⟨t,_,_,rfl,rfl⟩ := h
  have valid := t.valid
  simp only [←Array.all_toList,List.all_eq_true,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true',
    Bool.eq_false_iff,ViveProofs.Text.contains_iff] at valid
  obtain ⟨width,clean⟩ := valid xs mem
  exact ⟨width,fun x at_ bad => clean x at_ ((ViveProofs.Text.contains_iff ..).mpr bad)⟩

/-- Literals select the defining file's product unless the same invocation
    emitted it earlier. Arguments select the product in the caller's scope. -/
theorem fieldOrigin {codes : Frame.Codes}
    (read : Frame.Family.declaredFields? (codes.atSite site) site name = some fs) :
    let provider := (codes.definition? site).filter fun _ => !codes.sibling (codes.owner? site) (·.nominal) name
    let products := if provider.isSome then codes.enclosingProducts?.getD codes.products else codes.products
    ∃ key, provider.elim (products.get.name? name) (·.nominals[name]?) = some key ∧
      products.get.shapes.product? key = some fs := by
  unfold Frame.Family.declaredFields? at read
  have found := (Option.filter_eq_some.mp read).1
  cases origin : codes.definition? site <;>
    simp only [Frame.Codes.atSite, origin, Frame.Codes.inDefinition, Frame.Codes.sibling] at found ⊢ <;>
    exact Option.bind_eq_some.mp found

/-- Row i names field i. An indexed selection also supplies its ordinal. -/
theorem fieldRow_at (fs : List (String × String)) (indexed : Bool) (i : Nat) :
    (Frame.Family.fieldRows fs indexed)[i]? =
    fs[i]?.map (fun (name,_) =>
      let field := Vive.Source.spellLabel name
      if indexed then #[field,toString i] else #[field]) := by
  simp [Frame.Family.fieldRows,Array.getElem?_mapIdx]

theorem end_check {p : Parse α} :
    Pass.finish (p <* expect "<eof>") s = .ok (v,u) ↔
      ∃ t, Reads p s v t ∧ (token t).text = "<eof>" ∧ advance t = u := by
  rw [Parser.finish_iff]
  change Reads (p >>= fun x => expect "<eof>" >>= fun _ => pure x) s v u ↔ _
  simp [and_assoc,exists_and_left]
  constructor
  · rintro ⟨_,t,parsed,mark,next_,rfl⟩; exact ⟨t,parsed,mark,next_⟩
  · rintro ⟨t,h,mark,next_⟩; exact ⟨v,t,h,mark,next_,rfl⟩

def ResolvedRows (scope : Frame.Family.Scope) (name : String) (pair : Bool) (n : Nat)
    (product : Bool) (rows : Array (Array String)) :=
  let input := scope.bindings?.bind (·[name]?)
  let value := input.getD name
  let opening := if product then none else Frame.Family.openedName? value
  (input.isSome && opening.isNone && value.contains '-' && !Vive.Source.validMemberPath value) = false ∧
  Contents scope (Vive.Source.labelPath (opening.getD value)) pair n (product || opening.isSome) rows

theorem resolvedRows_iff : Frame.Family.Scope.boundRows scope name pair n product = .ok rows ↔
    ResolvedRows scope name pair n product rows := by
  dsimp only [Frame.Family.Scope.boundRows,ResolvedRows]
  split <;> split <;> simp_all [contents_iff]

/-- A supplied field selector consumes one qualified name and its opening. -/
theorem openedName_iff : Frame.Family.openedName? value = some name ↔
    value.back = ')' ∧ ∃ ts root u t, lex "" value 1 = .ok ts ∧
      Path {path := "",tokens := ts} root u ∧ Opened u true t ∧ t.tokenAt.text = "<eof>" ∧ root.text = name := by
  simp [Frame.Family.openedName?,Option.bind_eq_some,guard,Vive.Core.Result.toOption_ok,Prod.exists,
    finish_iff,reference_iff,opened_iff,and_assoc,exists_and_left]

/-- Substitution may have packed the whole selector into the literal cell. -/
def RowPath (s : Cursor) (name : Token) (t : Cursor) :=
  if Frame.Family.pathCell (token s).text true then token s = name ∧ advance s = t
  else Path s name t

theorem rowPath_iff : Reads (Frame.Family.rowPath (token s)) s name t ↔ RowPath s name t := by
  unfold RowPath Frame.Family.rowPath
  split <;> simp [reference_iff]

theorem RowPath.span (h : RowPath s name t) : Span s t ∧ s.pos < t.pos := by
  unfold RowPath at h
  split at h
  · rw [←h.2]
    exact ⟨.advance,Nat.lt_succ_self _⟩
  · exact h.span

def ByName (scope : Frame.Family.Scope) (tuple : Bool) (arity : Nat) (s : Cursor)
    (rows : Array (Array String)) (t : Cursor) :=
  (token s).text ≠ "[" ∧ ∃ name u product, RowPath s name u ∧ Opened u product t ∧
    ResolvedRows (scope.atSite name.toSite) name.text (tuple || arity > 1) arity product rows

def Table (scope : Option Frame.Family.Scope) (tuple : Bool) (arity : Nat) (s : Cursor)
    (rows : Array (Array String)) (t : Cursor) :=
  Literal arity s rows t ∨ ∃ env, scope = some env ∧ ByName env tuple arity s rows t

theorem table_iff : Reads (Frame.Family.table scope tuple n) s rows t ↔ Table scope tuple n s rows t := by
  unfold Frame.Family.table Table
  cases scope with
  | none => simp [literal_iff]
  | some env =>
    by_cases bracket : (token s).text = "["
    · simp [ByName,bracket,literal_iff,and_assoc,exists_and_left]
    · simp only [reads_bind,reads_peek,and_assoc,exists_and_left,exists_eq_left']
      simp [-Bool.exists_bool,bracket,ByName,Literal,ItemLiteral,and_assoc,exists_and_left,rowPath_iff,opened_iff,←resolvedRows_iff]
      refine exists_congr fun name => exists_congr fun u => and_congr_right fun _ => exists_congr fun product => ?_
      cases (env.atSite name.toSite).boundRows name.text (tuple || n > 1) n product <;> simp [eq_comm,and_comm]
      simp only [and_assoc,exists_eq_left']

theorem Table.span (h : Table scope tuple n s rows t) (positive : 0 < n) : Span s t ∧ s.pos < t.pos := by
  rcases h with lit | ⟨_,_,_,_,_,_,path,tail,_⟩
  · exact lit.span positive
  · exact ⟨path.span.1.trans tail.span,Nat.lt_of_lt_of_le path.span.2 tail.span.2⟩

private theorem Contents.width (h : Contents scope name tuple n product rows) (single : tuple = false → n = 1)
    (present : xs ∈ rows.toList) : xs.size = n := by
  unfold Contents at h
  split at h
  · obtain ⟨fs,_,arity,rfl⟩ := h
    obtain ⟨i,hit⟩ := Array.mem_iff_getElem?.mp (Array.mem_toList_iff.mp present)
    rw [fieldRow_at] at hit
    obtain ⟨⟨_,_⟩,_,rfl⟩ := Option.map_eq_some.mp hit
    cases tuple
    · exact (single rfl).symm
    · exact (arity rfl).symm
  rcases h with table | ⟨_,_,_,shape⟩
  · exact (table.checked present).1
  · cases tuple
    · simp only [Bool.false_eq_true,↓reduceIte] at shape
      subst rows
      simp only [Array.toList_map,List.mem_map] at present
      obtain ⟨⟨word,_⟩,_,rfl⟩ := present
      exact (single rfl).symm
    · obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp present
      exact ((bindings_shape shape).2 i xs (by simpa using hit)).1

theorem Table.width (h : Table scope tuple n s rows t) (positive : 0 < n)
    (present : xs ∈ rows.toList) : xs.size = n := by
  rcases h with lit | ⟨_,_,_,_,_,_,_,_,contents⟩
  · obtain ⟨_,_,row⟩ := lit.row present
    exact row.1
  · dsimp only [ResolvedRows] at contents
    refine contents.2.width ?_ present
    intro single
    simp at single
    omega

end ViveProofs.Parser.Family
