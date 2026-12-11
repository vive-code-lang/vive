-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.Header
import ViveProofs.Parser.Family.Literal
import ViveProofs.Text.Cursor
import ViveProofs.CoreSyntax.Layouts.Order

/-! A named table in the current code scope binds the members of the
    selected group in declaration order. Tuple rows include every column. -/
namespace ViveProofs.Parser.Family
open Vive.Surface

private theorem mapped {xs : Array α} {f : α → Except String β} (ok : xs.mapM f = .ok ys) :
    ys.size = xs.size ∧ ∀ (i : Nat) y, ys[i]? = some y → ∃ x, xs[i]? = some x ∧ f x = .ok y := by
  have paired := CoreSyntax.Layouts.Matches.array (rule := fun x y => f x = .ok y) (fun _ _ h => h) ok
  refine ⟨paired.length.symm,?_⟩
  intro i y hit
  simpa using paired.index (i := i) (b := y) (by simpa using hit)

/-- Successful column resolution preserves declaration order and binds
    exactly one entry per name in the static iteration. -/
theorem bindings_shape (h : Frame.CodeColumns.bindings codes group n = .ok rows) :
    rows.size = group.members.size ∧ ∀ (i : Nat) row, rows[i]? = some row →
      row.size = n ∧ row[0]? = group.members[i]?.map Prod.fst := by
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
  obtain ⟨len,paired⟩ := mapped h
  refine ⟨by simpa using len,?_⟩
  intro i row rowAt
  obtain ⟨⟨⟨name,k⟩,j⟩,nameAt,entry⟩ := paired i row rowAt
  dsimp only at entry
  split at entry <;> try contradiction
  rename_i width
  obtain ⟨cells,ok,eq⟩ := Vive.Core.Result.bind_ok entry
  cases Except.ok.inj eq
  have count := (mapped ok).1
  simp only [beq_iff_eq] at arity width
  constructor
  · simp [Array.size_append,count,Array.size_zip,width,arity,Nat.add_comm]
  · rw [Array.getElem?_zipIdx] at nameAt
    obtain ⟨_,idx,eq⟩ := Option.map_eq_some.mp nameAt
    cases eq
    simp [idx]
    rw [Array.getElem?_append_left (by simp)]; simp

def Members (scope : Frame.Family.Scope) (name : String) (tuple : Bool) (n : Nat)
    (rows : Array (Array String)) :=
  (∃ group, scope.codes.group? name = some group ∧
    if tuple then Frame.CodeColumns.bindings scope.codes group n = .ok rows
    else rows = group.members.map (fun (word,_) => #[word])) ∨
  (scope.codes.group? name = none ∧ scope.codes.ambiguity? name = none ∧
    ∃ fs, scope.fields? name = some fs ∧
    (tuple = true → n = 2) ∧ rows = Frame.Family.fieldRows fs tuple)

theorem members_iff : Frame.Family.Scope.memberRows scope name tuple n = .ok rows ↔
    Members scope name tuple n rows := by
  unfold Frame.Family.Scope.memberRows Members
  cases scope.codes.group? name with
  | some group => cases tuple <;> simp [eq_comm]
  | none =>
    cases scope.codes.ambiguity? name with
    | some _ => simp
    | none =>
      cases scope.fields? name with
      | none => simp
      | some fs => cases tuple <;> by_cases arity : n = 2 <;> simp [arity] <;> exact eq_comm

def NamedTable (scope : Frame.Family.Scope) (key : String) (width : Nat) (rows : Array (Array String)) :=
  ∃ t, scope.codes.namedRows? key = some (.table t) ∧ scope.codes.group? key = none ∧
    scope.fields? key = none ∧ t.width = width ∧ t.rows = rows

def Contents (scope : Frame.Family.Scope) (key : String) (pair : Bool) (width : Nat) (rows : Array (Array String)) :=
  (scope.codes.namedRows? key = none ∧ Members scope key pair width rows) ∨ NamedTable scope key width rows

theorem contents_iff : Frame.Family.Scope.rows scope name tuple n = .ok rows ↔
    Contents scope name tuple n rows := by
  unfold Frame.Family.Scope.rows Contents NamedTable
  cases scope.codes.namedRows? name with
  | none => simp [members_iff]
  | some found =>
    cases found with
    | invalid _ => simp
    | table t =>
      cases scope.codes.group? name <;> cases scope.fields? name <;> by_cases w : t.width = n <;> simp [w]

theorem NamedTable.checked (h : NamedTable scope key n rows) (mem : xs ∈ rows.toList) :
    xs.size = n ∧ ∀ x ∈ xs.toList, '\n' ∉ x.toList := by
  obtain ⟨t,_,_,_,rfl,rfl⟩ := h
  have valid := t.valid
  simp only [←Array.all_toList,List.all_eq_true,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true',
    Bool.eq_false_iff,ViveProofs.Text.contains_iff] at valid
  obtain ⟨width,clean⟩ := valid xs mem
  exact ⟨width,fun x at_ bad => clean x at_ ((ViveProofs.Text.contains_iff ..).mpr bad)⟩

/-- Row i names field i. An indexed selection also supplies its ordinal. -/
theorem fieldRow_at (fs : List (String × String)) (indexed : Bool) (i : Nat) :
    (Frame.Family.fieldRows fs indexed)[i]? =
    fs[i]?.map (fun (name,_) => if indexed then #[name,toString i] else #[name]) := by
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
    (rows : Array (Array String)) :=
  let key := scope.collection name
  if key.front = '[' then
    ∃ ts t, lexFrame name key 1 = .ok ts ∧ Literal n {path:=name,tokens:=ts} rows t ∧ (token t).text = "<eof>"
  else Contents scope key pair n rows

theorem resolvedRows_iff : Frame.Family.Scope.boundRows scope name pair n = .ok rows ↔
    ResolvedRows scope name pair n rows := by
  unfold Frame.Family.Scope.boundRows ResolvedRows
  by_cases bracket : (scope.collection name).front = '['
  · simp [bracket]
    constructor
    · intro got
      obtain ⟨ts,scan,rest⟩ := Vive.Core.Result.bind_ok got
      obtain ⟨⟨_,u⟩,read,done⟩ := Vive.Core.Result.bind_ok rest
      cases done
      obtain ⟨t,lit,close,_⟩ := end_check.mp read
      exact ⟨ts,scan,t,literal_iff.mp lit,close⟩
    · rintro ⟨ts,scan,t,lit,close⟩
      have read := end_check.mpr ⟨t,literal_iff.mpr lit,close,rfl⟩
      simp only [scan,bind,Except.bind,read]
      rfl
  · simp [bracket,contents_iff]

def ByName (scope : Frame.Family.Scope) (tuple : Bool) (arity : Nat) (s : Cursor)
    (rows : Array (Array String)) (t : Cursor) :=
  let name := (token s).text
  name ≠ "[" ∧ Named s name ∧ advance s = t ∧ ∃ raw,
    ResolvedRows scope name (tuple || arity > 1) arity raw ∧ scope.contextualRows (token s) raw = rows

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
      simp [bracket,ByName,Literal,and_assoc,exists_and_left,←resolvedRows_iff]
      cases env.boundRows (token s).text (tuple || n > 1) n <;> simp [eq_comm,and_comm]

theorem Table.span (h : Table scope tuple n s rows t) (positive : 0 < n) : Span s t ∧ s.pos < t.pos := by
  rcases h with lit | ⟨_,_,_,_,rfl,_⟩
  · exact lit.span positive
  · exact ⟨.advance,Nat.lt_succ_self _⟩

private theorem Contents.width (h : Contents scope name tuple n rows) (single : tuple = false → n = 1)
    (present : xs ∈ rows.toList) : xs.size = n := by
  rcases h with ⟨_,⟨_,_,shape⟩ | ⟨_,_,fs,_,arity,rfl⟩⟩ | table
  case inr => exact (table.checked present).1
  · cases tuple
    · simp only [Bool.false_eq_true,↓reduceIte] at shape
      subst rows
      simp only [Array.toList_map,List.mem_map] at present
      obtain ⟨⟨word,_⟩,_,rfl⟩ := present
      exact (single rfl).symm
    · obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp present
      exact ((bindings_shape shape).2 i xs (by simpa using hit)).1
  · obtain ⟨i,hit⟩ := Array.mem_iff_getElem?.mp (Array.mem_toList_iff.mp present)
    rw [fieldRow_at] at hit
    obtain ⟨⟨_,_⟩,_,rfl⟩ := Option.map_eq_some.mp hit
    cases tuple
    · exact (single rfl).symm
    · exact (arity rfl).symm

private theorem contextual_width (shape : ∀ ys ∈ rows.toList, ys.size = n)
    (present : xs ∈ (Frame.Family.Scope.contextualRows scope name rows).toList) : xs.size = n := by
  unfold Frame.Family.Scope.contextualRows at present
  dsimp only at present
  split at present
  · split at present
    · exact shape xs present
    · rw [Array.toList_map] at present
      obtain ⟨raw,hit,rfl⟩ := List.mem_map.mp present
      simpa using shape raw hit
  · exact shape xs present

theorem Table.width (h : Table scope tuple n s rows t) (positive : 0 < n)
    (present : xs ∈ rows.toList) : xs.size = n := by
  rcases h with lit | ⟨_,_,_,_,_,raw,contents,rfl⟩
  · obtain ⟨_,_,row⟩ := lit.row present
    exact row.1
  · refine contextual_width ?_ present
    intro xs present
    dsimp only [ResolvedRows] at contents
    split at contents
    · obtain ⟨_,_,_,lit,_⟩ := contents
      obtain ⟨_,_,row⟩ := lit.row present
      exact row.1
    refine contents.width ?_ present
    intro single
    simp at single
    omega

end ViveProofs.Parser.Family
