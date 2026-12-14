-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Typing.Delta
import Vive.Core.Reference.FrameOccupancy.Host
import Vive.Core.Reference.FrameOccupancy.Slices
import Vive.Core.Reference.FrameOccupancy.ArrayPrefix
import Vive.Core.Reference.Typing.Simple
import Vive.Core.Loans.Shared

/-! Host records carry the borrowed product declared by the provider.
    An inline byte decoder uses its full object descriptor. -/
namespace Vive.Core.Reference.Typed
open Typing
open FrameOccupancy.Composition (layout Shaped source_slot)
export FrameOccupancy.Composition (window_layout)

variable {resources : Resources}

theorem host_field_layout (forms : RecordForms g.records) (shape : Host g (.field d i name member j)) :
    ∃ ts, layout g.records (.named name []) = .product ts ∧ ts[j]? = some (g.ty d) := by
  obtain ⟨_, r, hit, view, field, pos, _, kind⟩ := shape
  have found : g.records.find? (·.name == name) = some r := by simpa [Env.record, findDecl?] using hit
  obtain ⟨owned, empty⟩ := (forms _ (List.mem_of_find?_eq_some found)).view view
  have ts : (r.fieldsAt []).map (·.ty) = r.fields.map (·.ty) := by
    simp [Record.fieldsAt, List.map_map, Function.comp_def, Ty.subst_empty]
  refine ⟨r.fields.map (·.ty), ?_, by simp [pos, kind]⟩
  simp only [layout, found, owned, Bool.false_eq_true, ↓reduceIte, empty, ts]

theorem host_element (shape : Host g (.get d i x)) : layout g.records (g.ty i) = .slice (g.ty d) := by
  simp only [Host, Ty.hostElement?] at shape
  split at shape <;> try contradiction
  all_goals
    rename_i kind
    rw [kind, ← Option.some.inj shape]
    rfl


theorem Realizes.hostSlots (forms : RecordForms g.records) (st : Realizes g f s) (shape : Host g op)
    (ran : runOp policy s m (.host op) = .ok out) (pass : out.ok) :
    Realizes g (result g f (.host op) true) out.slots := by
  obtain ⟨⟨b, value⟩, read, done⟩ := Result.bind_ok ran
  cases op
  case table d home rows =>
    rw [result_edits (op := .host (.table d home rows)) rfl,changes_table]
    obtain ⟨_,cells,rfl⟩ := HostTable.issued ran
    apply st.write (writeState_occupied _ _ _)
    rw [shape.1]
    apply Shaped.table cells
    intro i hi v held
    have physical := (st.slot i).typed _ (source_slot held)
    rw [shape.2.2 i hi] at physical
    exact physical
  all_goals reduce_writes
  case shareBytes d i =>
    obtain ⟨_,_,_,made,rfl⟩ := FrameOccupancy.Composition.shared_issued ran
    obtain ⟨_,rfl⟩ := FrameOccupancy.Composition.shared_image made
    apply st.write (writeState_occupied _ _ _)
    rw [window_layout (WindowHomes.sharesOctets_read shape).1]
    exact .bytes True.intro
  case textEq => cases done; exact st
  case field d i name member j =>
    obtain ⟨ts, prod, idx⟩ := host_field_layout forms shape
    obtain ⟨_,held,access⟩ := Result.bind_ok read
    have physical := (st.slot i).typed _ (source_slot held)
    rw [shape.1] at physical
    cases physical with
    | reference target =>
      rw [prod] at target
      cases target with
      | product width items =>
        dsimp only at access
        split at access <;> try contradiction
        rename_i v place
        cases access; cases done
        exact st.write (writeState_occupied _ _ _) (Shaped.field (.product width items) idx place)
  case get d i x =>
    obtain ⟨_,held,access⟩ := Result.bind_ok read
    have physical := (st.slot i).typed _ (source_slot held)
    rw [host_element shape] at physical
    cases physical with
    | @slice cells _ lo hi items bounds =>
      obtain ⟨n,_,step⟩ := Result.bind_ok access
      dsimp only at step
      split at step <;> cases step <;> cases done
      · contradiction
      apply st.write (writeState_occupied _ _ _)
      have inside : lo+n.toNat < cells.size := by omega
      rw [getElem!_pos cells (lo+n.toNat) inside]
      exact items _ (Array.getElem_mem inside)

theorem typed_view_layout (h : Ty.isTypedView t) : layout rs t = .bytes := by cases t <;> first | rfl | contradiction

theorem prefix_distinct {g : Env} (ty : g.ty h = Ty.arrayPrefix n (g.ty i)) : h ≠ i := by
  rintro rfl
  have size := congrArg sizeOf ty
  simp at size

theorem Realizes.objects (st : Realizes g f s) (shape : Shape g op)
    (ran : runOp policy s m op = .ok out) (pass : out.ok) (reads : Reads g f op) (fresh : Fresh m op)
    (kind : op matches .object .. | .lend .. | .restore ..) :
    Realizes g (result g f op true) out.slots := by
  cases op <;> try contradiction
  case' object action => cases action
  all_goals reduce_writes
  case reborrow d src =>
    obtain ⟨_,held,done⟩ := Result.bind_ok ran
    cases done
    apply st.write (writeState_occupied _ _ _)
    have input := (st.slot src).typed _ (source_slot held)
    obtain ⟨a,b⟩ | ⟨a,b⟩ | ⟨_,a,b⟩ := Ty.whole_types shape
    · rw [window_layout a, input.unchanged (.inl (window_layout b))]
      rwa [window_layout b] at input
    · rw [a,input.unchanged (.inr (by rw [b]; rfl))]
      rwa [b] at input
    · rw [a]
      exact input.whole_resident (FrameOccupancy.Composition.whole_type b)
  case lend i src n elem =>
    obtain ⟨_,_,_,_,_,rfl⟩ := ElementLoan.lent ran
    apply st.write (writeState_occupied _ _ _)
    rw [window_layout (Ty.elementLoan_spec shape).2.1]
    exact .bytes (fresh i src rfl)
  case restore src i n elem edit =>
    obtain ⟨_,closed,_,saved⟩ := ElementLoan.restored ran
    cases edit
    · rw [show out.slots = s from saved]; exact st
    obtain ⟨_,_,_,read,slots⟩ := saved
    split at read
    rotate_left
    · rw [slots,read,closed.slots]; exact st
    rw [slots]
    have held : Holds f src true := (reads.2.1 (.write,src) List.mem_cons_self).1
    apply st.describes.realizes (args := #[])
    apply st.facts.update (live_fact held)
    obtain ⟨root,exclusive⟩ := Ty.elementLoan_exclusive shape.1 shape.2.symm
    rw [root]
    exact FrameOccupancy.Composition.restore_typed (FrameOccupancy.Composition.loanShape shape.1 exclusive) read
  case beginPrefix d n =>
    obtain ⟨t,_,ty⟩ := shape
    cases ran
    apply st.write (writeState_occupied _ _ _)
    rw [ty]
    exact .arrayPrefix (by simp) (by simp)
  case openPrefix d a n =>
    obtain ⟨t,_,dst,src⟩ := shape
    obtain ⟨v,read,done⟩ := Result.bind_ok ran
    cases done
    have before := (st.slot a).typed _ (source_slot read)
    rw [src] at before
    apply (st.clear a).write (writeState_occupied _ _ _)
    rw [dst]
    exact before.openArray
  case closePrefix d a n =>
    obtain ⟨t,_,src,dst⟩ := shape
    obtain ⟨_,read,typed⟩ := st.read (reads.2.1 (.take,a) List.mem_cons_self).1.1
    rw [src] at typed
    rcases FrameOccupancy.Composition.closePrefix read typed ran with ⟨rfl,item⟩ | rfl
    · exact (st.clear a).write (writeState_occupied _ _ _) (dst.symm ▸ item)
    · contradiction
  case pushPrefix h i n =>
    change g.ty h = .arrayPrefix n (g.ty i) at shape
    have held := (reads.2.1 (.update,h) (List.mem_cons_of_mem _ List.mem_cons_self)).1.1
    obtain ⟨_,read,typed⟩ := st.read held
    obtain ⟨_,value,item⟩ := st.read (reads.2.1 (.take,i) List.mem_cons_self).1.1
    rw [shape] at typed
    rcases FrameOccupancy.Composition.pushPrefix read typed value item ran with ⟨_,_,rfl,after⟩ | rfl
    · simp only [Array.set!_eq_setIfInBounds]
      rw [Array.setIfInBounds_comm _ _ (prefix_distinct shape).symm]
      apply Realizes.clear
      apply st.describes.realizes (args := #[])
      apply st.facts.update (live_fact held)
      rw [shape]; exact after
    · contradiction
  case popPrefix h i =>
    obtain ⟨_,ty⟩ := pop_prefix_type shape
    have held := (reads.2.1 (.update,h) (List.mem_cons_of_mem _ List.mem_cons_self)).1.1
    obtain ⟨_,read,typed⟩ := st.read held
    rw [ty] at typed
    rcases FrameOccupancy.Composition.popPrefix read typed ran with ⟨_,_,_,rfl,after,item⟩ | rfl
    · refine Realizes.write ?_ (writeState_occupied _ _ _) item
      apply st.describes.realizes (args := #[])
      apply st.facts.update (live_fact held)
      rw [ty]; exact after
    · contradiction
  case fill d src n =>
    obtain ⟨v, held, done⟩ := Result.bind_ok ran
    cases done
    apply st.write (writeState_occupied _ _ _)
    change g.ty d = .array n (g.ty src) at shape
    rw [shape]
    refine .product (by simp) ?_
    intro t x hit
    obtain ⟨i, inside, pair⟩ := List.mem_iff_getElem.mp hit
    rw [List.getElem_zip, List.getElem_replicate, List.getElem_replicate] at pair
    cases pair
    exact (st.slot src).typed _ (source_slot held)
  case view =>
    obtain ⟨parent, held, next⟩ := Result.bind_ok ran
    obtain ⟨_, _, next⟩ := Result.bind_ok next
    obtain ⟨_, _, done⟩ := Result.bind_ok next
    dsimp only at done
    have valid := st.byteRegion (window_layout shape.2.1) held
    split at done
    · split at done <;> cases done <;> try contradiction
      apply st.write (writeState_occupied _ _ _)
      rw [window_layout shape.1]
      exact .bytes valid
    split at done <;> try (cases done; contradiction)
    rename_i child formed
    split at done <;> cases done <;> try contradiction
    apply st.write (writeState_occupied _ _ _)
    rw [window_layout shape.1]
    constructor
    dsimp only
    rw [(ByteView.window_within formed).region]
    exact valid
  case project =>
    obtain ⟨_, held, next⟩ := Result.bind_ok ran
    obtain ⟨_, _, done⟩ := Result.bind_ok next
    dsimp only at done
    split at done <;> try (cases done; contradiction)
    split at done <;> cases done <;> try contradiction
    have parent := st.byteRegion (typed_view_layout shape.2.1) held
    apply st.write (writeState_occupied _ _ _)
    rw [window_layout shape.1]
    exact .bytes parent
  case read =>
    obtain ⟨_, _, next⟩ := Result.bind_ok ran
    obtain ⟨_, _, done⟩ := Result.bind_ok next
    dsimp only at done
    split at done <;> try (cases done; contradiction)
    split at done <;> cases done <;> try contradiction
    exact st.write (writeState_occupied _ _ _) (FrameOccupancy.Composition.readObject_typed shape.2.2 (by assumption))
  case write =>
    repeat' first
      | obtain ⟨_, _, ran⟩ := Result.bind_ok ran
      | solve | cases ran; exact st
      | split at ran
      | dsimp only at ran

end Vive.Core.Reference.Typed
