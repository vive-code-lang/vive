-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Rearrange.Reverse
import Vive.Core.Reference.Library.Call

/-! The real rotation worker passes three different pairs of cursors
to the same selected reversal worker. The third call reverses both halves. -/
namespace Vive.Core.Reference.Library.Rearrange.Rotate
open Machine

def code (name : String) : List Instr :=
  [.step (.len 4 0) 1 1,.step (.cmp .le (.reg 1) (.reg 2)) 2 10,
   .step (.cmp .le (.reg 2) (.reg 3)) 3 10,.step (.cmp .le (.reg 3) (.reg 4)) 4 10,
   .step (.cmp .eq (.reg 1) (.reg 2)) 9 5,.step (.cmp .eq (.reg 2) (.reg 3)) 9 6,
   .step (.call name [] [0,1,2] []) 7 10,.step (.call name [] [0,2,3] []) 8 10,
   .step (.call name [] [0,1,3] []) 9 10,.ret true,.ret false]

structure Certificate (p : Checked) (q : CheckedProc) where
  reverse : Worker p (fun v => PLift (Reverse.Certificate v))
  body : Body q (code reverse.name) 1

def Certificate.read? [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (Certificate p q) := do
  let reverse ← Worker.find? p q 6 (fun v => body? v Reverse.code 3)
  let body ← body? q (code reverse.name) 1
  return ⟨reverse,body.down⟩

structure Range where
  cap : Nat
  first : UInt64
  middle : UInt64
  stop : UInt64

def Range.args (r : Range) (xs : List Value) : Slots :=
  #[some (.buffer r.cap xs.toArray),word r.first,word r.middle,word r.stop]

def Range.slots (r : Range) (xs : List Value) (n : Option Value := none) : Slots :=
  #[some (.buffer r.cap xs.toArray),word r.first,word r.middle,word r.stop,n]

def Range.left (r : Range) : Reverse.Range := ⟨r.cap,r.first,r.middle⟩
def Range.right (r : Range) : Reverse.Range := ⟨r.cap,r.middle,r.stop⟩
def Range.whole (r : Range) : Reverse.Range := ⟨r.cap,r.first,r.stop⟩

def cost (a b : Nat) := Reverse.cost a + Reverse.cost b + Reverse.cost (a+b) + 19

theorem cost_bound (a b : Nat) : cost a b ≤ 25 + 6*(a+b) := by
  have := Reverse.cost_bound a
  have := Reverse.cost_bound b
  have := Reverse.cost_bound (a+b)
  unfold cost
  omega

variable {r : Range}

private inductive Part where | left | right | whole

private def Part.pc : Part → Nat | .left => 6 | .right => 7 | .whole => 8
private def Part.args : Part → List Nat | .left => [0,1,2] | .right => [0,2,3] | .whole => [0,1,3]
private def Part.window : Part → Range → Reverse.Range | .left => Range.left | .right => Range.right | .whole => Range.whole

private theorem Part.prepared (v : Part) (xs : List Value) :
    (v.args.map fun i => (r.slots xs n)[i]!).toArray = (v.window r).args xs := by
  cases v <;> rfl

private theorem Part.restored (v : Part) (xs ys : List Value) :
    restoreArgs (moveArgs (r.slots xs n) v.args) v.args ((v.window r).args ys) = r.slots ys n := by
  cases v <;> rfl

private theorem Part.site (v : Part) (h : Certificate p q) :
    q.code[v.pc]? = some (.step (.call h.reverse.name [] v.args []) (v.pc + 1) 10) := by
  cases v <;> exact h.body.site _

private theorem Part.call (v : Part) (h : Certificate p q)
    (callee : Returns p policy count (frame h.reverse.proc ((v.window r).args xs)) m true ((v.window r).args ys) m)
    (rest : Returns p policy fuel ⟨q,v.pc+1,r.slots ys n⟩ m true out m) :
    Returns p policy (count+1+fuel) ⟨q,v.pc,r.slots xs n⟩ m true out m := by
  exact h.reverse.call (v.site h) (v.prepared xs) callee (by cases v <;> change 3 ≤ 3 <;> decide) (v.restored xs ys) rest

theorem Certificate.calls (h : Certificate p q) (pre a b post : List Value)
    (bound : (pre ++ a ++ b ++ post).length < UInt64.size)
    (left : r.first.toNat = pre.length) (splitAt : r.middle.toNat = pre.length + a.length)
    (right : r.stop.toNat = pre.length + a.length + b.length) :
    Returns p policy (cost a.length b.length) ⟨q,6,r.slots (pre ++ a ++ b ++ post) n⟩
      m true (r.args (pre ++ b ++ a ++ post)) m := by
  let xs := pre ++ a ++ b ++ post
  let ys := pre ++ a.reverse ++ b ++ post
  let zs := pre ++ a.reverse ++ b.reverse ++ post
  let out := pre ++ b ++ a ++ post
  let w := h.reverse
  let block (r : Reverse.Range) := Reverse.Certificate.block (r := r) (p := p) (policy := policy) (m := m) w.cert.down
  have l : Returns p policy (Reverse.cost a.length + 5) (frame w.proc (r.left.args xs)) m true (r.left.args ys) m := by
    simpa [xs,ys] using block r.left pre a (b++post) (by simpa using bound) left splitAt
  have u : Returns p policy (Reverse.cost b.length + 5) (frame w.proc (r.right.args ys)) m true (r.right.args zs) m := by
    exact block r.right (pre++a.reverse) b post (by simpa using bound)
      (by simp [Range.right,splitAt]) (by simp [Range.right,right])
  have both : Returns p policy (Reverse.cost (a.length+b.length) + 5) (frame w.proc (r.whole.args zs))
      m true (r.whole.args out) m := by
    simpa [zs,out] using block r.whole pre (a.reverse++b.reverse) post (by simpa using bound)
      left (by simp [Range.whole,right,Nat.add_assoc])
  have finish : Returns p policy 1 ⟨q,9,r.slots out n⟩ m true (r.args out) m := ⟨_,ret (h.body.site 9),rfl⟩
  have last := Part.whole.call (r := r) h both finish
  have second := Part.right.call (r := r) h u last
  have first := Part.left.call (r := r) h l second
  exact first.extend (by unfold cost; omega)

end Vive.Core.Reference.Library.Rearrange.Rotate
