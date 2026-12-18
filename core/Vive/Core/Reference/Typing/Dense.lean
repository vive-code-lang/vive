-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Typing.Simple
import Vive.Core.Typing.Permissions

/-! Dense storage and singleton cells preserve their resident type. -/
namespace Vive.Core.Reference.Typed
open Typing
open FrameOccupancy.Composition (family layout Fact Shaped dense dense_sound storage_transferred cell_created cell_consumed)

variable {resources : Resources}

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

theorem Realizes.derive_dense (st : Realizes g f s) (shape : Shape g op) (reads : Reads g f op)
    (kind : family op = .dense) (many : ¬singletonOp op) :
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

theorem Realizes.dense_step (st : Realizes g f s) (shape : Shape g op) (reads : Reads g f op)
    (ran : runOp policy s m op = .ok out) (kind : family op = .dense) : Transfer g f s m op out := by
  have seen := st.facts (args := #[])
  by_cases cell : singletonOp op
  case neg =>
    obtain ⟨_,known,view⟩ := st.derive_dense shape reads kind cell
    exact ⟨_,view,(dense_sound seen ran known).under And.right⟩
  case pos =>
    have refs := sources reads
    cases op <;> try contradiction
    all_goals operand_facts at refs
    case cellStorage dst src narrow =>
      obtain ⟨t,_,source,target⟩ := shape
      have ne : src ≠ dst := by rintro rfl; rw [source] at target; cases narrow <;> contradiction
      have typed : (row g f)[src]!.kind = some (if narrow then .buffer t else .cell t) := by
        rw [refs,source]; cases narrow <;> rfl
      have done := storage_transferred seen typed ne ran
      refine ⟨_,?_,done.under (fun ok => ok.1 dst (by operand_facts at ⊢))⟩
      reduce_writes
      exact (st.describes.clear src).write (by rw [target];cases narrow <;> rfl)
    case cellNew dst src =>
      change g.ty dst = .cell (g.ty src) at shape
      have item : (row g f)[src]!.fits (layout g.records (g.ty src)) := by rw [refs]; exact data_fits
      have done := cell_created seen item (cell_distinct shape).symm ran
      refine ⟨_,?_,done.under (fun ok => ok.1 dst (by operand_facts at ⊢))⟩
      reduce_writes
      exact (st.describes.clear src).write (by rw [shape];rfl)
    case cellTake src dst =>
      change g.ty src = .cell (g.ty dst) at shape
      have typed : (row g f)[src]! = .data (.cell (g.ty dst)) := by rw [refs,shape]; rfl
      have done := cell_consumed seen typed (cell_distinct shape) ran
      refine ⟨_,?_,done.under (fun ok => ⟨ok.1 dst (by operand_facts at ⊢),ok.2⟩)⟩
      reduce_writes
      rw [Array.setIfInBounds_comm _ _ (cell_distinct shape).symm]
      exact (st.describes.clear src).write (stored_kind _)

theorem copy_source (shape : Shape g op) (reads : Reads g f op)
    (site : FrameOccupancy.Composition.copyTarget op = some (d,src)) :
    ∃ t, (row g f)[d]! = .data (.buffer t) ∧
      ((src.input? t).all fun (i,ty) => decide ((row g f)[i]!.fits (layout g.records ty))) ∧ (.duplicate,t) ∈ usedBy g op := by
  have refs := sources reads
  cases op
  case' fillRange _ first _ _ => cases first
  all_goals cases site
  all_goals
    operand_facts at refs
    dsimp only [Shape] at shape
    dsimp only [usedBy]
  case fillRange.none | fillRange.some =>
    refine ⟨_,by rw [refs.2,shape];rfl,?_,by simp [shape]⟩
    simp only [FrameOccupancy.Composition.CopySource.input?,Option.all_some,decide_eq_true_eq,refs.1]
    exact data_fits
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
    simp only [FrameOccupancy.Composition.CopySource.input?,Option.all_some,decide_eq_true_eq,refs.1,slice_]
    exact data_fits

theorem Realizes.copies (st : Realizes g f s) (shape : Shape g op) (reads : Reads g f op)
    (ran : runOp policy s m op = .ok out) (site : FrameOccupancy.Composition.copyTarget op = some (d, src)) :
    Realizes g (result g f op true) out.slots := by
  obtain ⟨_,buf,source,_⟩ := copy_source shape reads site
  have same : result g f op true = f := by cases op <;> cases site <;> reduce_writes
  rw [same]
  exact st.describes.realizes (FrameOccupancy.Composition.copies_effect (st.facts (args := #[])) ran site buf source).frame

end Vive.Core.Reference.Typed
