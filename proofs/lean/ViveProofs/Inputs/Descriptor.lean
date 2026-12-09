-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inputs.Bodies

/-! Descriptor forwarding follows the positions of matching actuals.
    Each ordinary instruction must preserve the descriptor slot. -/
namespace ViveProofs.Inputs.Descriptor
open Vive.Core

private theorem slot (s : Slot) : ByteInputs.input s ↔
    s.live ∧ s.origins = none ∧ (s.ty.isByteView ∨ ∃ t, s.ty = .slice t) := by
  unfold ByteInputs.input
  cases s.ty <;> simp [Ty.isLoanDescriptor, and_assoc]

private theorem eligible (q : CheckedProc) (i : Nat) (s : Slot) :
    ByteInputs.inputAt q s i ↔ Kind.descriptor.eligible q i s := by
  unfold ByteInputs.inputAt Kind.eligible
  simp only [Bool.and_eq_true,slot,and_assoc]
  cases q.decl.nativeLeaf <;> simp
  rename_i leaf
  cases leaf <;> simp
  case region address extent =>
    by_cases edit : address = "edit" <;> by_cases single : extent = "-" <;> simp [edit,single]

private theorem listed (args : List Nat) (name : String) :
    Contains p (args.zipIdx.filterMap fun (a,j) => if a == i then some (name,j) else none) ↔
      ∀ j, args[j]? = some i → p (name,j) := by
  constructor
  · intro h j m
    exact h _ (List.mem_filterMap.mpr ⟨(i,j),List.mk_mem_zipIdx_iff_getElem?.mpr m,by simp⟩)
  · intro h k m
    obtain ⟨⟨u,j⟩,call_,eq⟩ := List.mem_filterMap.mp m
    dsimp only at eq
    split at eq
    · rename_i same
      cases eq_of_beq same
      cases Option.some.inj eq
      exact h j (List.mk_mem_zipIdx_iff_getElem?.mp call_)
    · contradiction

private theorem step (ins : Instr) :
    (ByteInputs.localKeeps i ins ∧ Contains p (ByteInputs.edges i ins)) ↔ Kind.descriptor.permits p i ins := by
  have empty_ : Contains p [] := by simp [Contains]
  cases ins with
  | step op y n =>
    cases op <;> first | exact ⟨And.left,fun x => ⟨x,empty_⟩⟩ | skip
    case call name ts args windows =>
      simpa [ByteInputs.localKeeps,ByteInputs.edges,Kind.permits] using (listed args name (p := p) (i := i))
  | ret _ | jump _ | fault => exact ⟨fun _ => trivial,fun _ => ⟨rfl,empty_⟩⟩

private theorem collect (code : List Instr) (vs : List FormalPlan.Edge) :
    (∃ rs, ByteInputs.collect i code vs = some rs ∧ Contains p rs) ↔
      (∀ ins ∈ code, Kind.descriptor.permits p i ins) ∧ Contains p vs := by
  induction code generalizing vs with
  | nil => simp [ByteInputs.collect]
  | cons ins more ih =>
    rw [ByteInputs.collect,List.forall_mem_cons,←step]
    by_cases h : ByteInputs.localKeeps i ins
    · simp [h,ih,contains_append,and_left_comm,and_assoc]
    · simp [h]

private def formals (q : CheckedProc) := q.decl.args.zipIdx.filterMap fun (s,i) => if ByteInputs.inputAt q s i then some i else none

private theorem picked : i ∈ formals q ↔ Kind.descriptor.initial q i := by
  simp [formals,List.mem_filterMap,Kind.initial,Prod.exists,List.mk_mem_zipIdx_iff_getElem?,eligible]

private theorem rules (q : CheckedProc) : ByteInputs.rules q = (formals q).filterMap fun i =>
    (ByteInputs.collect i q.code.toList []).map (i,·) := by
  change (if (formals q).isEmpty then [] else _) = _
  split
  · rename_i e
    rw [List.isEmpty_iff.mp e]; rfl
  · rfl

theorem offers (q : CheckedProc) : Offers (ByteInputs.rules q) p i ↔ Kind.descriptor.accepts q p i := by
  rw [Offers,rules,Kind.accepts,←picked]
  constructor
  · rintro ⟨vs,rule,all⟩
    obtain ⟨j,m,entry⟩ := List.mem_filterMap.mp rule
    obtain ⟨us,read,eq⟩ := Option.map_eq_some.mp entry
    cases eq
    exact ⟨m,((collect _ _).mp ⟨_,read,all⟩).1⟩
  · rintro ⟨m,valid⟩
    obtain ⟨vs,read,a⟩ := (collect q.code.toList []).mpr ⟨valid,by simp [Contains]⟩
    exact ⟨vs,List.mem_filterMap.mpr ⟨i,m,by simp [read]⟩,a⟩

end ViveProofs.Inputs.Descriptor
