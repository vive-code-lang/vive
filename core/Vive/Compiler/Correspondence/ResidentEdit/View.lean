-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.ResidentEdit.Frame

/-! A typed view exposes a decoded snapshot. The successful
    preflight also proves the index bound needed at writeback. -/
namespace Vive.Compiler.Correspondence.ResidentEdit.Given
open Core Reference
variable {b : Case}

theorem view (u : Given b) (k : b.kind = .view fmt) : ∃ v, u.x.owner = .view fmt v := by
  have eq := u.kind.trans k
  cases h : u.x.owner <;> simp [h,Container.kind] at eq
  subst fmt
  exact ⟨_,rfl⟩

private theorem load (holder : readByteView s src = .ok v) (idx : readArg s arg = .ok i) :
    runOp p s m (.object (.read d src arg fmt)) =
      .ok (match (Container.view fmt v).load i m with
        | none => ⟨false,s,m⟩
        | some x => ⟨true,s.set! d (some x),m⟩) := by
  simp only [runOp,objectOp,holder,idx,Container.load,bind,Except.bind,pure,Except.pure]
  by_cases ok : i.toNat < v.length
  · simp only [ok,Nat.not_le.mpr ok,↓reduceIte]
    cases readObject fmt m.regions[v.region]! (v.start+i.toNat*fmt.layout.size) <;> rfl
  · simp [ok,Nat.le_of_not_gt ok]

theorem read (u : Given b) (k : b.kind = .view fmt)
    (slot : liveAt s src = .ok u.x.owner.value) (pos : readArg s arg = .ok u.x.index) :
    runOp p s u.x.mem (.object (.read d src arg fmt)) =
      .ok ⟨b.present,if b.present then s.set! d (some u.x.old) else s,u.x.mem⟩ := by
  obtain ⟨v,h⟩ := u.view k
  have holder : readByteView s src = .ok v := by simp [readByteView,slot,h,Container.value,bind,Except.bind,pure,Except.pure]
  have read_ : (Container.view fmt v).load u.x.index u.x.mem = u.x.read := by rw [Input.read,h]
  rw [load holder pos,read_,u.old]
  by_cases ok : b.present = true <;> simp [ok]

theorem write (u : Given b) (k : b.kind = .view fmt) (hit : b.present = true)
    (slot : liveAt s d = .ok u.x.owner.value) (pos : readArg s arg = .ok u.x.index) (item : liveAt s src = .ok u.y.item) :
    runOp p s u.y.mem (.object (.write d arg src fmt)) = .ok ⟨true,s,u.env.memory 2⟩ := by
  obtain ⟨v,h⟩ := u.view k
  have holder : readByteView s d = .ok v := by simp [readByteView,slot,h,Container.value,bind,Except.bind,pure,Except.pure]
  have bound : u.x.index.toNat < v.length := by
    have old_ := u.active hit
    by_cases no : u.x.index.toNat < v.length
    · exact no
    simp [Input.read,Container.load,h,no] at old_
  have external : v.external := by simpa [h,Container.Well] using u.valid
  simp [runOp,objectOp,holder,pos,Nat.not_le.mpr bound,external,item,bind,Except.bind,pure,Except.pure]
  simp [env,memory,h,Container.write]

theorem drop (u : Given b) (k : b.kind = .view fmt) (item : liveAt s i = .ok u.y.item) :
    runOp p s (u.env.memory 2) (.drop i) = .ok ⟨true,s.set! i none,u.env.memory 3⟩ := by
  obtain ⟨v,h⟩ := u.view k
  simp [runOp,item,env,memory,h,Answer.final,Container.after,bind,Except.bind,pure,Except.pure]

end Vive.Compiler.Correspondence.ResidentEdit.Given
