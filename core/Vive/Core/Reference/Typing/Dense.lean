-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Typing.Simple

/-! Dense storage and singleton cells preserve their resident type. -/
namespace Vive.Core.Reference.Typed
open Typing
open FrameOccupancy.Composition (layout Fact Shaped dense dense_sound)

variable {resources : Resources}

def denseOp (op : Op) := op matches .cellNew .. | .cellTake .. | .shrinkTo .. | .swap .. | .reverseRange .. | .exchange ..

private theorem different {g : Env} (shape : g.ty container = .cell (g.ty item)) : container ≠ item := by
  rintro rfl
  have size := congrArg sizeOf shape
  simp at size

private theorem exchange_types (shape : Shape g (.exchange a x i)) :
    ((∃ n, g.ty a = .array n (g.ty i)) ∨ g.ty a = .buf (g.ty i)) ∧ a ≠ i := by
  obtain ⟨kind, item⟩ := shape
  have pair : (∃ n, g.ty a = .array n (g.ty i)) ∨ g.ty a = .buf (g.ty i) := by
    split at kind <;> try contradiction
    all_goals
      rename_i t eq
      rw [eq] at item ⊢
      change some t = some (g.ty i) at item
      rw [Option.some.inj item]
      first | exact .inl ⟨_, rfl⟩ | exact .inr rfl
  refine ⟨pair, ?_⟩
  rintro rfl
  rcases pair with ⟨_, eq⟩ | eq <;> have size := congrArg sizeOf eq <;> simp at size

theorem Realizes.denseSlots (st : Realizes g f s) (shape : Shape g op) (reads : Reads g f op)
    (ran : runOp policy s m op = .ok out) (pass : out.ok) (kind : denseOp op) :
    Realizes g (result g f op true) out.slots := by
  let ty := fun i => layout g.records (g.ty i)
  have state : Published g.records out.slots (dense g.records (row g f) ty op) :=
    fun _ e => positive (dense_sound st.facts ran e).next pass
  have refs := sources reads
  cases op <;> try contradiction
  all_goals
    operand_facts at refs
    reduce_writes
  case shrinkTo | swap | reverseRange =>
    simp only [Shape] at shape
    split at shape <;> try contradiction
    rename_i t eq
    simp [FrameOccupancy.Composition.dense, refs, eq, layout, published_some] at state
    exact st.describes.realizes state
  case exchange a x i =>
    obtain ⟨pair, ne⟩ := exchange_types shape
    have held := (reads.2.1 (.update, i) List.mem_cons_self).1.1
    have model := st.describes.update held (stored_kind _)
    apply model.realizes (args := #[])
    rcases pair with ⟨n, eq⟩ | eq
    all_goals
      simp [FrameOccupancy.Composition.dense, ty, ne, refs, eq, layout, data_fits, published_some] at state ⊢
      exact state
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
      rw [Array.setIfInBounds_comm _ _ (different shape).symm]
      exact (st.clear a).write (writeState_occupied _ _ _) item


theorem Realizes.copies (st : Realizes g f s) (shape : Shape g op) (reads : Reads g f op)
    (ran : runOp policy s m op = .ok out) (site : FrameOccupancy.Composition.copyTarget op = some (d, src)) :
    Realizes g (result g f op true) out.slots := by
  have transfer {t} (buf : (row g f)[d]! = .data (.buffer t))
      (source : src.all fun i => decide ((row g f)[i]!.fits (.slice t))) : Realizes g f out.slots :=
    st.describes.realizes (FrameOccupancy.Composition.copies_effect (st.facts (args := #[])) ran site buf source).frame
  have refs := sources reads
  cases op <;> cases site
  all_goals
    operand_facts at refs
    reduce_writes
    simp only [Shape] at shape
  case copyWithin | extendWithin =>
    split at shape <;> try contradiction
    rename_i t kind
    exact transfer (t := t) (by rw [refs, kind]; rfl) rfl
  all_goals
    obtain ⟨kind, fromSlice⟩ := shape
    split at kind <;> try contradiction
    rename_i t incoming
    rw [incoming] at fromSlice
    have slice_ := (Option.some.inj fromSlice).symm
    exact transfer (t := t) (by rw [refs.2, incoming]; rfl) (by
      simp only [Option.all_some, decide_eq_true_eq, refs.1, slice_]
      exact data_fits)

end Vive.Core.Reference.Typed
