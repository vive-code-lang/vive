-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.StructuralKeys.Sites.Location
import ViveProofs.Libraries.StructuralKeys.Sites.Segment

namespace ViveProofs.Libraries.StructuralKeys

open Vive.Core Reference Library IndexedSort

open Machine
open Vive.Compiler.Correspondence Selection
open Vive.Compiler.Optimization (Segment)

namespace Sites

def put (s : Slots) (dst : Nat) (x : UInt64) := s.set! dst (word x)
def Holds (s : Slots) (i : Nat) (v : Value) := s[i]? = some (some v)

theorem Holds.take (h : Holds s i x) : s[i]! = some x := by
  simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,show s[i]? = some (some x) from h]

theorem Holds.arg (h : Holds s i (.word w)) : readArg s (.reg i) = .ok w := by
  simp [readArg,liveAt,show s[i]? = some (some (.word w)) from h,bind,pure,Except.bind,Except.pure]

theorem Holds.other (h : Holds s i x) (diff : dst ≠ i) : Holds (put s dst w) i x := by
  simpa [Holds,put,diff] using h

theorem holds_put (fit : dst < s.size) : Holds (put s dst w) dst (.word w) := by
  simp [Holds,put,fit,word]

@[simp] theorem put_size (s : Slots) (dst w) : (put s dst w).size = s.size := by simp [put]

@[simp] theorem put_put (s : Slots) (dst a b) : put (put s dst a) dst b = put s dst b := by simp [put]

theorem restore (s : Slots) (args : List Nat) : SlotTransfer.restored s args (gatherArgs s args) = s := by
  rw [SlotTransfer.restored,Range.restore_moved,Range.restore_gather]

theorem write (s : Slots) (args : List Nat) (member : dst ∈ args) (x : UInt64) :
    SlotTransfer.restored s args (gatherArgs (put s dst x) args) = put s dst x := by
  rw [SlotTransfer.restored,Range.restore_moved]
  apply Range.restore_gathered (by simp)
  intro i _ away
  have diff : dst ≠ i := fun eq => away (eq ▸ member)
  simp [put,diff]

theorem single (s : Slots) (src : Holds s i x) (room : dst < s.size) (diff : dst ≠ i) (r : UInt64) :
    gatherArgs (put s dst r) [i,dst] = Owned.operand x r := by
  have a : Holds (put s dst r) i x := src.other diff
  have b : Holds (put s dst r) dst (.word r) := holds_put room
  simp only [gatherArgs,List.map_cons,List.map_nil,a.take,b.take]
  rfl

theorem triple (s : Slots) (left : Holds s i x) (right : Holds s j y) (room : dst < s.size)
    (a : dst ≠ i) (b : dst ≠ j) (r : UInt64) :
    gatherArgs (put s dst r) [i,j,dst] = Owned.triple x y r := by
  have first : Holds (put s dst r) i x := left.other a
  have second : Holds (put s dst r) j y := right.other b
  have third : Holds (put s dst r) dst (.word r) := holds_put room
  simp only [gatherArgs,List.map_cons,List.map_nil,first.take,second.take,third.take]
  rfl

theorem both (left : Holds s i x) (right : Holds s j y) : gatherArgs s [i,j] = Owned.both x y := by
  simp only [gatherArgs,List.map_cons,List.map_nil,left.take,right.take]
  rfl

theorem assign (fetch : q.code[pc]? = some (.step (.set dst from_) y z)) (value : readArg s from_ = .ok w) :
    Segment p pol ⟨q,pc,s⟩ [] m ⟨q,y,put s dst w⟩ [] m := by
  apply Segment.cons _ .nil
  apply advance_step (ok := true) fetch
  simp [runOp,value,bind,pure,Except.bind,Except.pure,put,word]

variable {input_ : UInt64 → Slots}

/-- Initialize a result, run a worker and return just its result to
    that destination. All captured operands are restored exactly. -/
theorem assigned
    (shape : Sequence q.code pc (.step (.call name [] args []) y z) [.set dst (.lit init)])
    (hit : p.findProc? name = some b) (local_ : b.decl.nativeLeaf = none)
    (inputs : ∀ tag, gatherArgs (put s dst tag) args = input_ tag) (received : dst ∈ args)
    (run_ : Returns p pol fuel (frame b (input_ init)) m true (input_ tag) m) :
    Segment p pol ⟨q,pc,s⟩ [] m ⟨q,y,put s dst tag⟩ [] m := by
  obtain ⟨pos,pre,call_⟩ := shape.cons
  have first : Segment p pol ⟨q,pc,s⟩ [] m ⟨q,pos,put s dst init⟩ [] m := assign pre rfl
  apply first.append
  rw [←inputs,←inputs] at run_
  have finish := invoke call_ hit local_ run_ (by simp) []
  have out_ := write (put s dst init) args received tag
  rw [put_put] at out_
  change Segment p pol ⟨q,pos,put s dst init⟩ [] m ⟨q,y,SlotTransfer.restored _ _ _⟩ [] m at finish
  rw [out_] at finish
  exact finish

theorem test
    (shape : Sequence q.code pc (.step (.call name [] [i,j] []) y z) [])
    (hit : p.findProc? name = some b) (local_ : b.decl.nativeLeaf = none)
    (a : Holds s i x) (c : Holds s j v)
    (worker : Returns p pol fuel (frame b (Owned.both x v)) m ok (Owned.both x v) m) :
    Segment p pol ⟨q,pc,s⟩ [] m ⟨q,if ok then y else z,s⟩ [] m := by
  rw [←both a c] at worker
  have result := invoke shape hit local_ worker (by simp) []
  change Segment p pol ⟨q,pc,s⟩ [] m ⟨q,_,SlotTransfer.restored _ _ _⟩ [] m at result
  rw [restore] at result
  exact result

theorem equalWord (shape : q.code[pc]? = some (.step (.cmp .eq (.reg i) (.reg j)) y z))
    (a : Holds s i (.word x)) (c : Holds s j (.word v)) :
    Segment p pol ⟨q,pc,s⟩ [] m ⟨q,if x == v then y else z,s⟩ [] m := by
  apply Segment.cons _ .nil
  apply advance_step (ok := x == v) shape
  simp only [runOp,a.arg,c.arg,bind,pure,Except.bind,Except.pure]
  rfl

theorem orderWord (shape : q.code[pc]? = some (.step (.bin .order dst (.reg i) (.reg j)) y z))
    (a : Holds s i (.word x)) (c : Holds s j (.word v)) :
    Segment p pol ⟨q,pc,s⟩ [] m ⟨q,y,put s dst (Words.rank x v)⟩ [] m := by
  apply Segment.cons _ .nil
  apply advance_step (ok := true) shape
  simp [runOp,a.arg,c.arg,bind,pure,Except.bind,Except.pure,put,word,Words.rank]

theorem jump (shape : q.code[pc]? = some (.jump y)) : Segment p pol ⟨q,pc,s⟩ [] m ⟨q,y,s⟩ [] m :=
  .cons (by simp [advance,shape,pure,Except.pure]) .nil

end Sites

end ViveProofs.Libraries.StructuralKeys
