-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Typing.Ownership.Simple
import Vive.Core.Reference.Typing.Ownership.Uses
import Vive.Core.Reference.Typing.Dense

/-! The charge for a typed singleton follows its resident payload until consumption. -/

namespace Vive.Core.Reference.Typed
open Typing Ownership
open FrameOccupancy.Composition (layout Shaped chose source_slot)

variable {r : Resources}

private theorem cell_asset {r : Resources} (item : Shaped rs (layout rs t) v) : ¬ Inert rs (.cell t) := by
  intro h
  have held : Shaped rs (layout rs (.cell t)) (.buffer 1 #[v]) := .cell item
  have units := h.value .capacity _ held
  simp [Asset.quota] at units

theorem Realizes.dense_cost (st : Realizes g f s) (perm : Discards g) (types : HasOperands g op)
    (reads : Reads g f op) (kind : denseOp op) (enough : Asset.capacity.frame s ≤ m.held)
    (ran : runOp policy s m op = .ok out) : Ownership.Step s m out := by
  by_cases cell : singletonOp op
  case neg =>
    obtain ⟨_,known,_⟩ := st.derive_dense types.1 reads kind cell
    exact (FrameOccupancy.Composition.dense_sound (st.facts (args := #[])) ran known).cost enough
  case pos =>
    have refs := sources reads
    have shape := types.1
    have seen := st.facts (args := #[])
    have balance (ok : (FrameOccupancy.Composition.dense g.records (row g f) (fun i => layout g.records (g.ty i)) op).isSome) :
        Ownership.Step s m out := by
      obtain ⟨_,e⟩ := Option.isSome_iff_exists.mp ok
      exact (FrameOccupancy.Composition.dense_sound seen ran e).cost enough
    cases op <;> try contradiction
    all_goals operand_facts at refs
    case cellStorage dst src narrow =>
      rcases st.cellTransfer shape reads ran with ⟨_,ne,held,rfl,_⟩ | ⟨_,rfl⟩
      · have free := st.room perm types reads (i := dst) (by write_port) rfl
        exact preserved fun a => a.pair (inFrame held) free.1 ne (by simp [held,free.2 a])
      · exact unchanged _ _
    case cellTake src dst =>
      have typed : (row g f)[src]! = .data (.cell (g.ty dst)) := by rw [refs,shape]; rfl
      have free := st.room perm types reads (i := dst) (by write_port) rfl
      exact (FrameOccupancy.Composition.cell_consumed seen typed (cell_distinct shape) free ran).cost enough
    case cellNew dst src =>
      change g.ty dst = .cell (g.ty src) at shape
      obtain ⟨_,_,item⟩ := seen.operand (i := src) (k := layout g.records (g.ty src)) (by rw [refs]; exact data_fits)
      have clean := storage_write perm types reads (i := dst) (by write_port) (by rw [shape]; exact cell_asset item) rfl
      apply balance
      simp [FrameOccupancy.Composition.dense,refs,shape,layout,(cell_distinct shape).symm,clean,data_fits]


theorem Realizes.copy_cost (st : Realizes g f s) (dups : Duplicates g op) (shape : Typing.Shape g op)
    (reads : Reads g f op) (ran : runOp policy s m op = .ok out)
    (site : FrameOccupancy.Composition.copyTarget op = some (d,src)) : Ownership.Step s m out := by
  obtain ⟨_,buf,source,use⟩ := copy_source shape reads site
  have copied := FrameOccupancy.Composition.copies_effect (st.facts (args := #[])) ran site buf source
  exact copied.conserve (dups _ use).value

end Vive.Core.Reference.Typed
