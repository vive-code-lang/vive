-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Import.Origin
import ViveProofs.CoreSyntax.File.Walk

/-! Walk the declarations of a source file in physical order. One
    module name is allowed. Each import contributes its non-protocol
    providers in the order in which they were written. -/
namespace ViveProofs.CoreSyntax.Import
open Vive.Source (FileImport ImportHeader fileImports fileGroupDirective)
open Vive.Source.Rows (Row HeaderRow Extent Section all)
open File (Authored Walk)

abbrev State := Section × ImportHeader

def Event (path text : String) (r : Row) (s t : State) (skip : Extent) : Prop :=
  let (next,decl) := s.1.advance r.slice
  if decl && Vive.Source.RowHead.begins r.slice ["module"] then
    s.2.owner? = none ∧ ∃ name, Written Module path text r name skip ∧
      (Section.declarations,{s.2 with module? := some (name,r.number)}) = t
  else if decl && fileGroupDirective r.slice then
    ∃ deps, WrittenGroup path text r deps skip ∧
      (Section.declarations,{s.2 with items := s.2.items ++ deps.filter (·.protocol?.isNone)}) = t
  else ∃ head : HeaderRow, head.toRow = r ∧
    (next,if decl then {s.2 with locals := s.2.locals.add head} else s.2) = t ∧ skip = {}

private theorem sameRow (a b : HeaderRow) : a.toRow = b.toRow ↔ a = b := by
  cases a; cases b; simp

theorem event_iff {r : HeaderRow} (pos : Authored text r.toRow) :
    ImportHeader.step path r s = .ok (t,skip) ↔ Event path text r.toRow s t skip := by
  unfold ImportHeader.step Event
  simp only [sameRow,exists_eq_left]
  generalize s.1.advance r.slice = route
  obtain ⟨next,decl⟩ := route
  cases decl
  · simp [pure,Except.pure,eq_comm]
  simp only [Bool.true_and,↓reduceIte,pure_bind]
  by_cases mod_ : Vive.Source.RowHead.begins r.slice ["module"]
  · simp only [mod_,↓reduceIte,←moduleRow_iff pos]
    cases FileImport.moduleRow path r.toRow with
    | error _ => simp [bind,Except.bind]
    | ok val =>
      obtain ⟨name,extent⟩ := val
      cases s.2.owner? <;> simp [bind,Except.bind,pure,Except.pure,and_assoc,and_comm,and_left_comm]
  by_cases group : fileGroupDirective r.slice
  · simp only [mod_,group,Bool.false_eq_true,↓reduceIte,pure_bind,←group_iff pos]
    cases FileImport.readRow path r.toRow with
    | error _ => simp [bind,Except.bind]
    | ok val =>
      obtain ⟨items,extent⟩ := val
      simp [bind,Except.bind,pure,Except.pure,and_assoc,and_comm,and_left_comm]
  simp [mod_,group,pure,Except.pure,eq_comm]

theorem Event.resume (pos : Authored text r) (src : File.CursorAt text r.after)
    (h : Event path text r s t skip) : File.CursorAt text (r.after.advance skip) := by
  unfold Event at h
  generalize s.1.advance r.slice = route at h
  obtain ⟨next,decl⟩ := route
  dsimp only at h
  split at h
  · obtain ⟨_,_,run,_⟩ := h
    exact run.resume pos src
  split at h
  · obtain ⟨_,run,_⟩ := h
    exact run.resume pos src
  · obtain ⟨_,_,_,rfl⟩ := h; exact src

def Collected (path text : String) (h : ImportHeader) :=
  ∃ last, Walk (all text).toList (Event path text) 0 (.declarations,{}) (last,h)

/-- A successful header is exactly the ordered walk over the file's
    lexical rows, including each multiline import's complete extent. -/
theorem list_iff : ImportHeader.read path text = .ok h ↔ Collected path text h := by
  obtain ⟨_,doc⟩ := File.all_iff.mp (rfl : (all text).toList = _)
  have ok (state : State) := File.visit_iff (a := (Section.declarations,{})) (z := state)
    (step := ImportHeader.step path) (event := Event path text) doc
    ⟨fun _ pos _ _ _ _ => event_iff pos,fun _ pos src _ _ _ => Event.resume pos src⟩ .start
  unfold ImportHeader.read Collected
  simp only [Header.bind_iff,pure,Except.pure,Except.ok.injEq]
  constructor
  · rintro ⟨⟨_,_⟩,read,rfl⟩
    exact ⟨_,(ok _).mp read⟩
  · rintro ⟨_,walk⟩
    exact ⟨_,(ok _).mpr walk,rfl⟩

theorem member_iff (text : String) : d ∈ fileImports text ↔
    ∃ h, Collected "<source>" text h ∧ d ∈ h.items := by
  simp only [fileImports,←list_iff]
  cases ImportHeader.read "<source>" text <;> simp [Except.toOption]

def Introduced (path text : String) (r : Row) (d : FileImport) :=
  fileGroupDirective r.slice = true ∧ d.protocol? = none ∧
    ∃ deps skip, WrittenGroup path text r deps skip ∧ d ∈ deps

private theorem Event.effect (h : Event path text r s t k) :
    t.2.items = s.2.items ∨ fileGroupDirective r.slice = true ∧
      ∃ deps, WrittenGroup path text r deps k ∧ t.2.items = s.2.items ++ deps.filter (·.protocol?.isNone) := by
  unfold Event at h
  generalize s.1.advance r.slice = route at h
  obtain ⟨next,decl⟩ := route
  dsimp only at h
  split at h
  · obtain ⟨_,_,_,rfl⟩ := h
    exact .inl rfl
  split at h
  · rename_i visible
    obtain ⟨deps,written,rfl⟩ := h
    exact .inr ⟨(Bool.and_eq_true_iff.mp visible).2,deps,written,rfl⟩
  · obtain ⟨_,_,rfl,_⟩ := h
    cases decl <;> exact .inl rfl

private theorem Event.delta (h : Event path text r s t k) (mem : d ∈ t.2.items) :
    d ∈ s.2.items ∨ Introduced path text r d := by
  rcases h.effect with eq | ⟨visible,deps,written,eq⟩
  · exact .inl (eq ▸ mem)
  rcases Array.mem_append.mp (eq ▸ mem) with old | fresh
  · exact .inl old
  obtain ⟨found,ordinary⟩ := Array.mem_filter.mp fresh
  exact .inr ⟨visible,by simpa using ordinary,deps,k,written,found⟩

private theorem origin (walk : Walk rows (Event path text) i s t) (mem : d ∈ t.2.items) :
    d ∈ s.2.items ∨ ∃ row ∈ rows, Introduced path text row d := by
  induction walk with
  | eof => exact .inl mem
  | next hit step _ ih =>
    rcases ih mem with prev | found
    · rcases step.delta prev with old | fresh
      · exact .inl old
      · exact .inr ⟨_,List.mem_of_getElem? hit,fresh⟩
    · exact .inr found

/-- Each reported dependency occurs in a lexical import
    declaration and contributes a file edge, excluding protocols. -/
theorem Collected.origin (ok : Collected path text h) (mem : d ∈ h.items) :
    ∃ row ∈ all text, Introduced path text row d := by
  obtain ⟨_,walk⟩ := ok
  simpa using Import.origin walk mem

private def Before (xs : Array FileImport) (line : Nat) :=
  xs.toList.Pairwise (fun a b => a.line ≤ b.line) ∧ ∀ d ∈ xs.toList, d.line ≤ line

private theorem Event.order (h : Event path text r s t k) (prior : Before s.2.items r.number) :
    Before t.2.items (r.number+k.lines+1) := by
  have old : ∀ d ∈ s.2.items.toList, d.line ≤ r.number+k.lines+1 :=
    fun d mem => Nat.le_trans (prior.2 d mem) (by omega)
  rcases h.effect with eq | ⟨_,deps,written,eq⟩
  · rw [eq]; exact ⟨prior.1,old⟩
  obtain ⟨_,batch⟩ := written.batch
  rw [Before,eq,Array.toList_append,Array.toList_filter,List.pairwise_append,List.forall_mem_append]
  refine ⟨⟨prior.1,batch.order.filter _,?_⟩,old,?_⟩
  · intro a prev b fresh
    exact Nat.le_trans (prior.2 a prev) (batch.between b (List.mem_filter.mp fresh).1).1
  · exact fun d mem => (batch.between d (List.mem_filter.mp mem).1).2

private theorem walk_order (h : Walk (all text).toList (Event path text) i s t) (prior : Before s.2.items (i+1)) :
    t.2.items.toList.Pairwise (fun a b => a.line ≤ b.line) := by
  induction h with
  | eof => exact prior.1
  | next hit step _ ih =>
    have line := (File.lookup (Array.getElem?_toList ▸ hit)).1
    apply ih
    rw [←line] at prior ⊢
    exact step.order prior

/-- File edges have nondecreasing source line numbers even when an
    import crosses a line or includes multiple providers on one row. -/
theorem Collected.ordered (ok : Collected path text h) :
    h.items.toList.Pairwise (fun a b => a.line ≤ b.line) := by
  obtain ⟨_,walk⟩ := ok
  exact walk_order walk (by simp [Before])

end ViveProofs.CoreSyntax.Import
