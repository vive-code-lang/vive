-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Import.Origin
import ViveProofs.CoreSyntax.File.Walk

/-! Walk the declarations of a source file in physical order. One
    module name is allowed. Each import contributes its non-protocol
    providers in the order in which they were written. -/
namespace ViveProofs.CoreSyntax.Import
open Vive.Source (FileImport ImportHeader fileImports fileGroupDirective)
open Vive.Source.Rows (Row Extent Section all)
open File (Authored Walk)

abbrev State := Section × ImportHeader

def Event (path text : String) (r : Row) (s t : State) (skip : Extent) : Prop :=
  if (Vive.Source.Comments.hidden text).contains r.number then s = t ∧ skip = {} else
  let (next,decl) := s.1.advance r.slice
  if decl && Vive.Source.RowHead.begins r.slice ["module"] then
    s.2.owner? = none ∧ ∃ name, Written Module path text r name skip ∧
      (next,{s.2 with owner? := some name}) = t
  else if decl && fileGroupDirective r.slice then
    ∃ deps, WrittenGroup path text r deps skip ∧
      (next,{s.2 with items := s.2.items ++ deps.filter (·.protocol?.isNone)}) = t
  else (next,s.2) = t ∧ skip = {}

theorem event_iff (pos : Authored text r) :
    ImportHeader.step path (Vive.Source.Comments.hidden text) r s = .ok (t,skip) ↔ Event path text r s t skip := by
  unfold ImportHeader.step Event
  by_cases hidden : (Vive.Source.Comments.hidden text).contains r.number
  · simp [hidden,pure,Except.pure,eq_comm]
  simp only [hidden,Bool.false_eq_true,↓reduceIte,pure_bind]
  generalize s.1.advance r.slice = route
  obtain ⟨next,decl⟩ := route
  cases decl
  · simp [pure,Except.pure,eq_comm]
  simp only [Bool.true_and,↓reduceIte,pure_bind]
  by_cases mod_ : Vive.Source.RowHead.begins r.slice ["module"]
  · simp only [mod_,↓reduceIte,←moduleRow_iff pos]
    cases FileImport.moduleRow path r with
    | error _ => simp [bind,Except.bind]
    | ok val =>
      obtain ⟨name,extent⟩ := val
      cases s.2.owner? <;> simp [bind,Except.bind,pure,Except.pure,and_assoc,and_comm,and_left_comm]
  by_cases group : fileGroupDirective r.slice
  · simp only [mod_,group,Bool.false_eq_true,↓reduceIte,pure_bind,←group_iff pos]
    cases FileImport.readRow path r with
    | error _ => simp [bind,Except.bind]
    | ok val =>
      obtain ⟨items,extent⟩ := val
      simp [bind,Except.bind,pure,Except.pure,and_assoc,and_comm,and_left_comm]
  simp [mod_,group,pure,Except.pure,eq_comm]

theorem Event.resume (pos : Authored text r) (src : File.CursorAt text r.after)
    (h : Event path text r s t skip) : File.CursorAt text (r.after.advance skip) := by
  unfold Event at h
  split at h
  · rw [h.2]; exact src
  generalize s.1.advance r.slice = route at h
  obtain ⟨next,decl⟩ := route
  dsimp only at h
  split at h
  · obtain ⟨_,_,run,_⟩ := h
    exact run.resume pos src
  split at h
  · obtain ⟨_,run,_⟩ := h
    exact run.resume pos src
  · rw [h.2]; exact src

def Collected (path text : String) (h : ImportHeader) :=
  ∃ last, Walk (all text).toList (Event path text) 0 (.declarations,{}) (last,h)

/-- A successful header is exactly the ordered walk over the file's
    authored rows, including each multiline import's complete extent. -/
theorem list_iff : ImportHeader.read path text = .ok h ↔ Collected path text h := by
  obtain ⟨_,doc⟩ := File.all_iff.mp (rfl : (all text).toList = _)
  have ok : File.Agreement text (ImportHeader.step path (Vive.Source.Comments.hidden text)) (Event path text) :=
    ⟨fun _ pos _ _ _ _ => event_iff pos,fun _ pos src _ _ _ => Event.resume pos src⟩
  unfold ImportHeader.read Collected
  simp only [Header.bind_iff,pure,Except.pure,Except.ok.injEq]
  constructor
  · rintro ⟨⟨_,_⟩,read,rfl⟩
    exact ⟨_,(File.walk_iff doc ok .start).mp read⟩
  · rintro ⟨_,walk⟩
    exact ⟨_,(File.walk_iff doc ok .start).mpr walk,rfl⟩

theorem member_iff (text : String) : d ∈ fileImports text none ↔
    ∃ h, Collected "<source>" text h ∧ d ∈ h.items := by
  simp only [fileImports,←list_iff]
  cases ImportHeader.read "<source>" text <;> simp [Except.toOption]

def Introduced (path text : String) (r : Row) (d : FileImport) :=
  ¬(Vive.Source.Comments.hidden text).contains r.number ∧ d.protocol? = none ∧
    ∃ deps skip, WrittenGroup path text r deps skip ∧ d ∈ deps

private theorem Event.effect (h : Event path text r s t k) :
    t.2.items = s.2.items ∨ ¬(Vive.Source.Comments.hidden text).contains r.number ∧
      ∃ deps, WrittenGroup path text r deps k ∧ t.2.items = s.2.items ++ deps.filter (·.protocol?.isNone) := by
  unfold Event at h
  split at h
  · rw [h.1]; exact .inl rfl
  rename_i visible
  generalize s.1.advance r.slice = route at h
  obtain ⟨next,decl⟩ := route
  dsimp only at h
  split at h
  · obtain ⟨_,_,_,rfl⟩ := h
    exact .inl rfl
  split at h
  · obtain ⟨deps,written,rfl⟩ := h
    exact .inr ⟨visible,deps,written,rfl⟩
  · rw [←h.1]; exact .inl rfl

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

/-- Each reported dependency occurs in an authored, visible import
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

theorem module_iff : d ∈ fileImports text (some m) ↔
    ∃ head ∈ m.declarations, Form head.header.number head.words d := by
  simp [fileImports,form_iff]

end ViveProofs.CoreSyntax.Import
