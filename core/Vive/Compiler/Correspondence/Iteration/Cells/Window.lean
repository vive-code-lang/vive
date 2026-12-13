-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Iteration.Cells.Reader

namespace Vive.Compiler.Correspondence.Iteration.Cells
open Core Reference Frame Frame.Order

private theorem instruction {p : Order.Program} (site : (p.read pc).bind instructionOp = some op) :
    ∃ y n, p.read pc = some (.step op y n) := by
  cases at_ : p.read pc with
  | none => simp [at_] at site
  | some instr =>
    cases instr <;> simp [at_,instructionOp] at site
    cases site
    exact ⟨_,_,rfl⟩

private theorem Layout.parts (h : Layout.window l c facts args ws) :
    ∃ w i, ws = [w] ∧ w.position = l.cell ∧ args[w.position]? = some l.parent ∧ w.position ≠ l.argument ∧ w.stride = 1 ∧
      role c facts w.start = some .logical ∧ role c facts w.count = some .width ∧
      args[l.argument]? = some i ∧ role c facts (.reg i) = some .logical := by
  cases ws with
  | nil => contradiction
  | cons w rest =>
    cases rest with
    | cons _ _ => contradiction
    | nil =>
      obtain ⟨cell,src,apart,byte,a,b,idx⟩ := h
      cases pos : args[l.argument]? with
      | none => simp [pos] at idx
      | some i => exact ⟨w,i,rfl,cell,src,apart,byte,a,b,rfl,by simpa [pos] using idx⟩

variable {p : Order.Program} {r : Iteration.Range} {name : String} {d : Proc} {policy : RunPolicy} {initial : Slots}

def arguments (c : Occurrence r p d policy initial name) (w : CallWindow) (parent : ByteView) (key : UInt64) :=
  windowArgs c.before c.args w.position (parent.cell key.toNat)

/-- The caller's original view determines the child address. The explicit
    key passed to the worker names the same byte, and the parent descriptor
    returns in the projected argument. -/
structure LoanAt (l : Layout) (worker : CheckedProc) (parent : ByteView) (key : UInt64)
    (v : Occurrence r p d policy initial name) (w : CallWindow) : Prop where
  window : v.windows = [w]
  position : w.position = l.cell
  actual : v.args[w.position]? = some l.parent
  parentRead : readByteView v.before l.parent = .ok parent
  inside : key.toNat < parent.length
  prepared : prepareCall v.before v.args v.windows = .ok (some (arguments v w parent key,[(w.position,parent)]))
  child : (entrySlots worker (arguments v w parent key))[w.position]? = some (some (.byteView (parent.cell key.toNat)))
  logical : (entrySlots worker (arguments v w parent key))[l.argument]? = some (some (.word key))
  returned : ∃ supply pc slots, Provider.History p.graph policy supply worker
    (entrySlots worker (arguments v w parent key)) pc slots ∧
    worker.code[pc]? = some (.ret v.status) ∧ v.result = slots.set! w.position (some (.byteView parent))
  restored : v.result[w.position]! = some (.byteView parent)

theorem Valid.lends (v : Occurrence r p d policy initial name) (check : Valid p l initial.size r name)
    (target : p.graph.findProc? name = some worker) (ordinary : worker.decl.nativeLeaf = none)
    (input : Inputs l initial req) (src : readByteView initial l.parent = .ok parent) :
    ∃ w, LoanAt l worker parent (req.first+v.offset) v w := by
  obtain ⟨history,seen⟩ := v.reached
  obtain ⟨_,same,facts,pc,held⟩ := check.before input seen
  obtain ⟨y,n,instr⟩ := instruction v.command
  have rule := (check.condition _ _ _ _ _ pc instr).2.1 rfl
  obtain ⟨w,arg,sole,cell,argAt,apart,byte,start,width,logical,role_⟩ := Layout.parts rule
  let key := req.first+v.offset
  have original : readByteView v.before l.parent = .ok parent := by simpa [readByteView,liveAt,same] using src
  have take : readByteView v.before v.args[w.position]! = .ok parent := by
    simpa only [List.getElem!_eq_getElem?_getD,argAt,Option.getD_some] using original
  have low : readArg v.before w.start = .ok key := held.operand start v.read
  have count : readArg v.before w.count = .ok 1 := held.operand width v.read
  have argument : readArg v.before (.reg arg) = .ok key := held.operand role_ v.read
  have reply := v.reply
  rw [sole] at reply
  obtain ⟨child,_,_,_,found,path,ret,result⟩ := reply.window target ordinary take low count
  rw [byte] at found
  have inside : key.toNat < parent.length := by
    by_cases h : key.toNat < parent.length
    · exact h
    · simp [ByteView.window_one,h] at found
  have narrows : parent.window key.toNat 1 = some (parent.cell key.toNat) := by simp [ByteView.window_one,inside]
  change parent.window key.toNat 1 = some child at found
  cases Option.some.inj (narrows.symm.trans found)
  refine ⟨w,sole,cell,argAt,original,inside,?_,windowArgs_child (List.getElem?_eq_some_iff.mp argAt).1,?_,
    ⟨_,_,_,path,ret,result⟩,?_⟩
  · rw [sole,prepare_single take low count]
    simp only [byte,UInt64.toNat_one,narrows,Option.map_some,arguments]
    rfl
  · rw [arguments,windowArgs_other logical apart,word_slot argument]
  · exact (reply.parent target ordinary (by simp) argAt).trans (readByteView_iff.mp original)

end Vive.Compiler.Correspondence.Iteration.Cells
