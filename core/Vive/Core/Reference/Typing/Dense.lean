-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Typing.Simple
import Vive.Core.Typing.Permissions

/-! Dense storage and singleton cells preserve their resident type. -/
namespace Vive.Core.Reference.Typed
open Typing
open FrameOccupancy.Composition (layout Fact Shaped dense dense_sound)

variable {resources : Resources}

def denseOp (op : Op) := op matches .cellNew .. | .cellTake .. | .cellStorage .. | .shrinkTo .. | .swap .. | .reverseRange .. | .exchange ..

theorem cell_distinct {g : Env} (shape : g.ty container = .cell (g.ty item)) : container ≠ item := by
  rintro rfl
  have size := congrArg sizeOf shape
  simp at size

theorem exchange_types (shape : Shape g (.exchange a x i)) :
    ((∃ n, g.ty a = .array n (g.ty i)) ∨ (∃ n, g.ty a = .arrayPrefix n (g.ty i)) ∨ g.ty a = .buf (g.ty i)) ∧ a ≠ i := by
  obtain ⟨kind, item⟩ := shape
  have pair : (∃ n, g.ty a = .array n (g.ty i)) ∨ (∃ n, g.ty a = .arrayPrefix n (g.ty i)) ∨ g.ty a = .buf (g.ty i) := by
    split at kind <;> try contradiction
    all_goals
      rename_i t eq
      rw [eq] at item ⊢
      change some t = some (g.ty i) at item
      rw [Option.some.inj item]
      first | exact .inl ⟨_, rfl⟩ | exact .inr (.inl ⟨_,rfl⟩) | exact .inr (.inr rfl)
  refine ⟨pair, ?_⟩
  rintro rfl
  rcases pair with ⟨_, eq⟩ | ⟨_, eq⟩ | eq <;> have size := congrArg sizeOf eq <;> simp at size

def singletonOp (op : Op) := op matches .cellNew .. | .cellTake .. | .cellStorage ..

/-- A successful conversion changes the type and place of the same value.
    Only narrowing can refuse, leaving the frame and memory intact. -/
theorem Realizes.cellTransfer (st : Realizes g f s) (shape : Shape g (.cellStorage dst src narrow))
    (reads : Reads g f (.cellStorage dst src narrow)) (ran : runOp policy s m (.cellStorage dst src narrow) = .ok out) :
    (∃ v, src ≠ dst ∧ s[src]! = some v ∧ out = ⟨true,(s.set! src none).set! dst (some v),m⟩ ∧
      Shaped g.records (layout g.records (g.ty dst)) v) ∨ (narrow = true ∧ out = ⟨false,s,m⟩) := by
  obtain ⟨t,_,source,target⟩ := shape
  have ne : src ≠ dst := by rintro rfl; rw [source] at target; cases narrow <;> contradiction
  obtain ⟨v,read,typed⟩ := st.read (reads.2.1 (.take,src) List.mem_cons_self).1.1
  rw [source] at typed
  have kind : Shaped g.records (if narrow then .buffer t else .cell t) v := by
    cases narrow <;> exact typed
  rcases FrameOccupancy.Composition.cell_storage kind read ran with ⟨eq,item⟩ | refusal
  · refine .inl ⟨v, ne, FrameOccupancy.Composition.source_slot read, eq, ?_⟩
    rw [target]
    cases narrow <;> exact item
  · exact .inr refusal

theorem Realizes.derive_dense (st : Realizes g f s) (shape : Shape g op) (reads : Reads g f op)
    (kind : denseOp op) (many : ¬singletonOp op) :
    Derived g (result g f op true) (dense g.records (row g f) (fun i => layout g.records (g.ty i)) op) := by
  have refs := sources reads
  cases op <;> try contradiction
  all_goals
    operand_facts at refs
    reduce_writes
  case shrinkTo | swap | reverseRange =>
    simp only [Shape] at shape
    split at shape <;> try contradiction
    rename_i t eq
    simp [FrameOccupancy.Composition.dense, refs, eq, layout]
    exact st.describes
  case exchange a x i =>
    obtain ⟨pair, ne⟩ := exchange_types shape
    have held := (reads.2.1 (.update, i) List.mem_cons_self).1.1
    have model := st.describes.update held (stored_kind _)
    rcases pair with ⟨n, eq⟩ | ⟨n, eq⟩ | eq
    all_goals
      simp [FrameOccupancy.Composition.dense, ne, refs, eq, layout, data_fits] at model ⊢
      exact model

theorem Realizes.denseSlots (st : Realizes g f s) (shape : Shape g op) (reads : Reads g f op)
    (ran : runOp policy s m op = .ok out) (pass : out.ok) (kind : denseOp op) :
    Realizes g (result g f op true) out.slots := by
  by_cases cell : singletonOp op
  case neg =>
    obtain ⟨_,known,view⟩ := st.derive_dense shape reads kind cell
    exact view.realizes (positive (dense_sound (st.facts (args := #[])) ran known).next pass)
  case pos =>
    cases op <;> try contradiction
    all_goals reduce_writes
    case cellStorage dst src narrow =>
      rcases st.cellTransfer shape reads ran with ⟨_,_,_,rfl,item⟩ | ⟨_,rfl⟩
      · exact (st.clear src).write (writeState_occupied _ _ _) item
      · contradiction
    case cellNew a i =>
      change g.ty a = .cell (g.ty i) at shape
      cases issue : Reference.request policy m 1 with
      | mk allowed mem =>
        cases allowed <;> simp only [runOp, issue, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, pure_bind] at ran
        · cases ran; contradiction
        obtain ⟨v, read, done⟩ := Result.bind_ok ran
        cases done
        have item := (st.slot i).typed v (FrameOccupancy.Composition.source_slot read)
        have cell : Shaped g.records (layout g.records (g.ty a)) (.buffer 1 #[v]) := by
          rw [shape]; exact .cell item
        exact (st.clear i).write (writeState_occupied _ _ _) cell
    case cellTake a i =>
      change g.ty a = .cell (g.ty i) at shape
      obtain ⟨_, read, done⟩ := Result.bind_ok ran
      obtain ⟨_, found, contents⟩ := Result.bind_ok read
      have cell := (st.slot a).typed _ (FrameOccupancy.Composition.source_slot found)
      rw [shape] at cell
      cases cell with
      | cell item =>
        cases contents
        cases done
        rw [Array.setIfInBounds_comm _ _ (cell_distinct shape).symm]
        exact (st.clear a).write (writeState_occupied _ _ _) item


theorem copy_source (shape : Shape g op) (reads : Reads g f op)
    (site : FrameOccupancy.Composition.copyTarget op = some (d,src)) :
    ∃ t, (row g f)[d]! = .data (.buffer t) ∧
      (src.all fun i => decide ((row g f)[i]!.fits (.slice t))) ∧ (.copy,t) ∈ usedBy g op := by
  have refs := sources reads
  cases op <;> cases site
  all_goals
    operand_facts at refs
    dsimp only [Shape] at shape
    dsimp only [usedBy]
  case copyWithin | extendWithin =>
    split at shape <;> try contradiction
    rename_i t kind
    exact ⟨t,by rw [refs,kind]; rfl,rfl,by simp [kind]⟩
  all_goals
    obtain ⟨kind, fromSlice⟩ := shape
    split at kind <;> try contradiction
    rename_i t incoming
    rw [incoming] at fromSlice
    have slice_ := (Option.some.inj fromSlice).symm
    refine ⟨t,by rw [refs.2,incoming]; rfl,?_,by simp [incoming]⟩
    simp only [Option.all_some, decide_eq_true_eq, refs.1, slice_]
    exact data_fits

theorem Realizes.copies (st : Realizes g f s) (shape : Shape g op) (reads : Reads g f op)
    (ran : runOp policy s m op = .ok out) (site : FrameOccupancy.Composition.copyTarget op = some (d, src)) :
    Realizes g (result g f op true) out.slots := by
  obtain ⟨_,buf,source,_⟩ := copy_source shape reads site
  have same : result g f op true = f := by cases op <;> cases site <;> reduce_writes
  rw [same]
  exact st.describes.realizes (FrameOccupancy.Composition.copies_effect (st.facts (args := #[])) ran site buf source).frame

end Vive.Core.Reference.Typed
