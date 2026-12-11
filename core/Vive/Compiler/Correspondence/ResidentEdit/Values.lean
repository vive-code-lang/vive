-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.ResidentEdit.Frame

/-! Materialize the public slots of the wrapper and of its selected
    callback. State columns may contain arbitrary values or vacancies. -/
namespace Vive.Compiler.Correspondence.ResidentEdit.Given
open Core Reference Library
variable {b : Case}

private theorem saved (u : Given b) (i : Nat) (bound : i < b.n+b.n) : u.env.value (.saved i) = u.field i := by
  simp [env,Adapter.Env.value,getElem!_pos,bound]

theorem initial (u : Given b) (h : i < b.n) : u.env.value (.saved i) = u.x.state i := by
  rw [saved u _ (by omega),field,if_pos h]

theorem returned (u : Given b) (h : i < b.n) : u.env.value (.saved (b.n+i)) = u.y.state i := by
  rw [saved u _ (by omega),field,if_neg (by omega),Nat.add_sub_cancel_left]

private theorem assemble (u : Given b) (header : head.map u.env.value = xs)
    (state : ∀ i, i < b.n → u.env.value (.saved (offset+i)) = repr_ i) :
    u.env.slots (public_ head b.n offset) = frame xs b.n repr_ := by
  have others : (List.range b.n).map (fun i => u.env.value (.saved (offset+i))) = (List.range b.n).map repr_ :=
    List.map_congr_left fun i h => state i (List.mem_range.mp h)
  simp [public_,frame,Adapter.Env.slots,List.map_map,Function.comp_def,header,others]

private theorem header (u : Given b) (backing : Atom) :
    (b.kind.header backing).map u.env.value = u.x.owner.header (object u.x u.y backing) u.x.index := by
  rw [←u.kind]
  obtain ⟨⟨c,_,_,_,_⟩,_,_,_,_⟩ := u
  cases c <;> rfl

private theorem updated (u : Given b) : object u.x u.y b.kind.updated = u.y.owner u.x := by
  rw [←u.kind]
  obtain ⟨⟨c,_,_,_,_⟩,_,_,_,_⟩ := u
  cases c <;> rfl

theorem mem (u : Given b) : u.env.memory b.kind.final = u.y.final u.x := by
  rw [←u.kind]
  obtain ⟨⟨c,_,_,_,_⟩,_,_,_,_⟩ := u
  cases c <;> rfl

theorem args (u : Given b) : u.env.slots b.args = u.x.args b.n :=
  assemble u (u.header _) fun _ h => by simpa using u.initial h

theorem invoke (u : Given b) : u.env.slots b.invoke = u.x.arg b.n u.x.old :=
  assemble u rfl fun _ h => by simpa using u.initial h

theorem answer (u : Given b) : u.env.slots b.answer = u.y.args b.n :=
  assemble u rfl (fun _ h => u.returned h)

theorem result (u : Given b) : u.env.slots b.result = u.y.out u.x b.n := by
  apply assemble u _ (fun _ h => u.returned h)
  rw [header,updated]

end Vive.Compiler.Correspondence.ResidentEdit.Given
