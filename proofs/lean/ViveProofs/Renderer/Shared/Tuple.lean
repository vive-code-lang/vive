-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Tuple
import ViveProofs.Renderer.Shared.Wrapper

/-! A tuple wrapper passes each result local by address. Its
    initializer or external stores read those same objects after
    the worker has released its automatic storage. -/
namespace ViveProofs.Renderer.Shared
namespace Tuple
open Vive.C.Scalar
open Vive.C.Scalar.Shared (Frame byPointer entryFrame entryStore)
variable {w : Worker} {a : TupleAdapter} {i : Nat} {src dst : Store}

abbrev Positions (a : TupleAdapter) := List.range' a.inputs.length a.count

theorem formal (call : a.Calls w) (pos : i ∈ Positions a) :
    ∃ v, w.params[i]? = some v ∧ v.ty = .u64 ∧ v.pointer := by
  obtain ⟨first,last⟩ := List.mem_range'_1.mp pos
  have offset : i - a.inputs.length < a.count := by omega
  have input : (a.inputs.map Variable.mode).length ≤ i := by simpa using first
  have hit : (w.params[i]?).map Variable.mode = some (.u64,true) := by
    rw [←List.getElem?_map,call.2,List.getElem?_append_right input]
    simp [offset]
  obtain ⟨v,read,mode⟩ := Option.map_eq_some'.mp hit
  exact ⟨v,read,Prod.mk.inj mode⟩

theorem vacant (call : a.Calls w) (pos : i ∈ Positions a) (len : xs.length = a.inputs.length) :
    entryStore w (w.storage xs) i = some ⟨.u64,none,true⟩ := by
  obtain ⟨v,read,ty,_⟩ := formal call pos
  have bound := (List.getElem?_eq_some_iff.mp read).1
  have past : xs.length ≤ i := by rw [len]; exact (List.mem_range'_1.mp pos).1
  simp [entryStore,bound,Worker.storage,Worker.vars,List.getElem?_append_left bound,read,ty,List.getElem?_eq_none past]

private theorem gather (ps : List Nat) (ok : ∀ i ∈ ps, src i = dst i) :
    ps.mapM (TupleAdapter.read src) = ps.mapM (TupleAdapter.read dst) := by
  induction ps with
  | nil => rfl
  | cons i more ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp ok
    have read : TupleAdapter.read src i = TupleAdapter.read dst i := by
      simp only [TupleAdapter.read,head]
    rw [List.mapM_cons,List.mapM_cons,read,ih tail]

theorem values (call : a.Calls w) (heap : Store) :
    a.fields ((Frame.root w.params.length).release heap) = a.fields ((entryFrame w).view heap) := by
  apply gather
  intro i pos
  obtain ⟨_,read,_,mode⟩ := formal call pos
  have ptr : byPointer w i := by simp [byPointer,read,mode]
  exact pointed ptr heap

private theorem published (call : a.Calls w) (s : Shared.State) :
    a.finish out caller (Shared.leave w s) = a.finish out caller (s.view (entryFrame w)) := by
  cases s with
  | running | undefined => rfl
  | returned ok heap =>
    cases ok
    · rfl
    simp only [Shared.leave,Shared.State.view,TupleAdapter.finish,values call]

theorem work_eq (call : a.Calls w) (texts : List String) (fuel : Nat) (xs : List Int) (read : Worker.Resolver) :
    a.finish out caller (Shared.work texts w fuel (w.storage xs) read) =
      a.finish out caller (Program.inUnit texts w fuel (w.storage xs) read) := by
  rw [Shared.work,published call]
  exact congrArg (a.finish out caller) (runs (activated (storage w xs))).status

end Tuple

end ViveProofs.Renderer.Shared
