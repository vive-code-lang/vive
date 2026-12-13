-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Typing.Host
import Vive.Core.Reference.FrameOccupancy.Ready
import Vive.Core.IR.Object.Proof

/-! Operand shapes for host products, typed object views and
    destination tickets follow from their declaration judgments. -/
namespace Vive.Core.Reference.Typed
open Typing
open FrameOccupancy.Composition (layout Fact WordOperand DestinationOperands ObjectOperands HostOperands)

variable {resources : Resources}

private theorem ticket (ok : Ticket g t v) : ∃ ty, g.ty t = .destination ty ∧ g.ty v = .ref (.destinations ty) := by
  obtain ⟨shape, _, rel⟩ := ok
  split at shape <;> try contradiction
  rename_i ty eq
  rw [eq] at rel
  exact ⟨ty, eq, (Option.some.inj rel).symm⟩

theorem destination_inputs (types : HasOperands g (.destination op)) (reads : Reads g f (.destination op)) :
    DestinationOperands (row g f) op := by
  have refs := sources reads
  have args := wordArgs types reads rfl
  have shape := types.1
  cases op <;> operand_facts at refs args <;> simp only [Shape, Typing.Destination] at shape
  case prepare => exact args
  case finish =>
    have pool := shape.1
    split at pool <;> try contradiction
    rename_i ty eq
    simp only [DestinationOperands, refs, eq]
    rfl
  case' fill => have shape := shape.1
  all_goals
    obtain ⟨_, ticket_, view⟩ := ticket shape
    simp only [DestinationOperands, WordOperand, refs, ticket_, view]
    first | exact ⟨rfl,args⟩ | exact ⟨rfl,.inr rfl,rfl⟩ | exact ⟨rfl,.inr rfl⟩

theorem object_inputs (types : HasOperands g (.object op)) (reads : Reads g f (.object op)) :
    ObjectOperands (row g f) op := by
  have refs := sources reads
  have args := wordArgs types reads rfl
  have shape := types.1
  cases op <;> operand_facts at refs args <;> simp only [ObjectOperands, refs]
  case reborrow | openPrefix | fill => rfl
  case closePrefix =>
    obtain ⟨_,_,kind,_⟩ := shape
    rw [kind]; rfl
  case pushPrefix d item n =>
    change g.ty d = .arrayPrefix n (g.ty item) at shape
    rw [shape]; exact ⟨rfl,rfl⟩
  case popPrefix =>
    obtain ⟨_,eq⟩ := pop_prefix_type shape
    rw [eq]; rfl
  case lend dst src extent elem =>
    refine ⟨rfl,?_,?_⟩
    · rintro rfl
      rw [Ty.elementLoan_slice shape]
      exact .inr rfl
    · intro buffer
      cases extent <;> try contradiction
      rw [(Ty.elementLoan_buffer shape).1]
      exact .inr rfl
  case restore root view n elem edit =>
    obtain ⟨_,window,plain⟩ := Ty.elementLoan_spec shape.1
    have rootLive : Holds f root true := by
      cases edit
      · exact (reads.2.1 (.read,root) List.mem_cons_self).1
      · exact (reads.2.1 (.write,root) List.mem_cons_self).1
    have viewLive : Holds f view true := (reads.2.1 (.read,view) (List.mem_cons_of_mem _ List.mem_cons_self)).1
    have shared : n = .slice → edit = false := by
      intro eq
      cases edit
      · rfl
      exact ((Ty.elementLoan_exclusive shape.1 shape.2.symm).2 eq).elim
    refine ⟨?_,plain,shared,?_⟩
    · simp [FrameOccupancy.Composition.returnsLoan,live_fact rootLive,live_fact viewLive,window_layout window,plain,Fact.present,data_fits]
    · intro buffer
      cases n <;> try contradiction
      simp [live_fact rootLive,(Ty.elementLoan_buffer shape.1).1,layout,data_fits]
  case view => rw [window_layout shape.2.1]; exact ⟨.inr rfl, args.2, args.1⟩
  case project => rw [typed_view_layout shape.2.1]; exact ⟨.inr rfl, args⟩
  case read => rw [typed_view_layout shape.1]; exact ⟨.inr rfl, args⟩
  case write => rw [shape.1]; exact ⟨.inr rfl, args, rfl⟩

def readsText (op : Op) := op matches .host (.textEq ..)

theorem host_inputs (forms : RecordForms g.records)
    (types : HasOperands g (.host op)) (reads : Reads g f (.host op)) (plain : readsText (.host op) = false) :
    HostOperands g.records (row g f) op := by
  have refs := sources reads
  have args := wordArgs types reads rfl
  have shape := types.1
  cases op <;> operand_facts at refs args
  case shareBytes d i =>
    have src := (Bool.and_eq_true_iff.mp shape).2
    rw [HostOperands,refs]
    unfold Ty.sliceElement? at src
    split at src <;> try contradiction
    all_goals
      rename_i ty
      rw [ty]
      cases eq_of_beq src
      first | rfl | simp [layout,Fact.kind]
  case table d home rows =>
    intro i hit
    rw [refs.1 i hit,shape.2.2 i hit]
    rfl
  case textEq => contradiction
  case get d i x =>
    have elem := host_element (x := x) shape
    simp only [HostOperands, refs, elem]
    exact ⟨rfl, args⟩
  case field d i name member j =>
    obtain ⟨ts, product, idx⟩ := host_field_layout forms shape
    simp only [HostOperands, refs, shape.1]
    change (match layout g.records (.named name []) with | .product ts => decide (j < ts.length) | _ => false) = true
    rw [product]
    exact decide_eq_true (List.getElem?_eq_some_iff.mp idx).1


/-- Text equality indexes two provider-backed byte regions. -/
def HasRegion (slots : Slots) (m : Memory) (i : Nat) :=
  ∀ v, readByteView slots i = .ok v → v.region.valid m.regions

def TextRegions (slots : Slots) (m : Memory) : Op → Prop
  | .host (.textEq i j) => HasRegion slots m i ∧ HasRegion slots m j
  | _ => True

theorem Realizes.textInputs (st : Realizes g f slots) (types : HasOperands g (.host (.textEq i j)))
    (reads : Reads g f (.host (.textEq i j))) :
    ∃ a b, readByteView slots i = .ok a ∧ readByteView slots j = .ok b := by
  have refs := sources reads
  operand_facts at refs
  have types_ := types.1
  have seen := st.forget.facts (args := #[])
  obtain ⟨x, l⟩ := seen.textView (i := i) (by rw [refs.2, types_.1]; exact data_fits)
  obtain ⟨y, r⟩ := seen.textView (i := j) (by rw [refs.1, types_.2]; exact data_fits)
  exact ⟨x, y, l, r⟩

theorem Realizes.textEq (st : Realizes g f slots) (types : HasOperands g (.host (.textEq i j)))
    (reads : Reads g f (.host (.textEq i j))) (bound : TextRegions slots m (.host (.textEq i j))) :
    ∃ out, runOp policy slots m (.host (.textEq i j)) = .ok out := by
  obtain ⟨x, y, l, r⟩ := st.textInputs types reads
  have ok := (FrameOccupancy.Composition.textEq_iff (policy := policy) l r).mpr ⟨bound.1 _ l, bound.2 _ r⟩
  cases got : runOp policy slots m (.host (.textEq i j))
  · rw [got] at ok; contradiction
  · exact ⟨_, rfl⟩

end Vive.Core.Reference.Typed
