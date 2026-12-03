-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Laws.Model
import Vive.Core.Reference.Library.Collection.Handle

/-! The empty test and release are governed by the count of live
    elements. Holding the backing preserves the complete original
    owner on refusal and otherwise settles auxiliaries in order. -/
namespace Vive.Core.Reference.Library.Collection

namespace Handle
open Laws
open Adapter (Diagram)
variable (h : Handle) (r : Input)

theorem count_exact (shared) : (h.count shared).spec r =
    observed r [h.value shared] 1 (some [Value.word (h.source.len r).toUInt64]) := by
  unfold count Sequence.count
  rw [read]; simp [yes,Diagram.eval,len]
theorem empty_exact (fit : bounded h.source r) : (h.empty).spec r =
    observed r [h.owner.ref] 1 (some [Value.word (if h.source.len r=0 then 1 else 0)]) := by
  unfold empty Sequence.isEmpty
  rw [read]
  simp [Diagram.eval,atLength _ _ fit,yes,len]
  split <;> rfl

def settle (r : Input) (xs : List Term) (m : Memory) :=
  xs.foldl (fun t v => Reference.release (Collection.value r v) t) m
def released (h : Handle) (r : Input) :=
  settle r h.release {r.mem with held:=r.mem.held-h.source.cap r}
def receiver (h : Handle) (r : Input) := #[some (Collection.value r h.owner)]

theorem retain (live : h.source.len r≠0) :
    h.releaseEmpty.spec r = ⟨h.receiver r,r.mem,r.policy,0,false,h.receiver r,r.mem⟩ := by
  simp [releaseEmpty,Contract.spec,Contract.answer,Question.test,live,Diagram.eval,refuse,fill,interpret,receiver]
theorem dispose (empty : h.source.len r=0) :
    h.releaseEmpty.spec r = ⟨h.receiver r,r.mem,r.policy,0,true,#[none],h.released r⟩ := by
  simp [releaseEmpty,Contract.spec,Contract.answer,Question.test,empty,Diagram.eval,success,fill,interpret,
    released,settle,receiver,List.foldl_map,Action.apply]
theorem discard_exact :
    h.discard.spec r = ⟨h.receiver r,r.mem,r.policy,0,true,#[none],Reference.release (Collection.value r h.owner) r.mem⟩ := rfl
end Handle

end Vive.Core.Reference.Library.Collection
