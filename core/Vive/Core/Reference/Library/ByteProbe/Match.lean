-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.ByteProbe.Step

namespace Vive.Core.Reference.Library.ByteProbe
open Machine
open WordMap.KeyForm (hash)
variable {K : Type} [WordMap.KeyForm K] {E : CheckedProc → Type}

variable (x : Input K) {mode : Mode} (c : Certificate K E mode p q)

def tag (x : Input K) (y : WordMap.Pair K) : UInt64 := if x.accepts y then 1 else 0
def Votes (x : Input K) (c : Certificate K E mode p q) (price : Nat) :=
  ∀ i y, x.table.at? i=some y → Returns p x.r.policy price (frame c.equal.proc (x.vote y none))
    x.r.mem true (x.vote y (word (tag x y))) x.r.mem

theorem compare (votes : Votes x c price) (hit : x.table.at? i=some y) (eq : hash y.key=hash x.key)
    (rest : x.finishes mode p n ⟨q,mode.pc 5,x.row mode i y (word (hash y.key)) inc none (word (tag x y))⟩) :
    x.finishes mode p (price+n+7) ⟨q,mode.pc 11,x.row mode i none h inc⟩ := by
  let a := x.row mode i y (word (hash y.key)) inc
  let b := x.row mode i y (word (hash y.key)) inc (x.held y)
  let d := x.row mode i y (word (hash y.key)) inc (x.held y) (word (tag x y))
  let f := x.row mode i y (word (hash y.key)) inc none (word (tag x y))
  have site : q.code[mode.answer]?=some (.step (.endLoans [10]) (mode.pc 5) (mode.pc 5)) := by
    rw [c.body.site];cases mode <;>rfl
  have release_ : runOp x.r.policy d x.r.mem (.endLoans [10])=.ok ⟨true,f,x.r.mem⟩ := by cases mode <;>rfl
  have pass : (mode.equal.map (b[·]!)).toArray=x.vote y none := by cases mode <;>rfl
  have out : mode.equal.length ≤ (x.vote y (word (tag x y))).size := by cases mode <;>exact Nat.le_refl _
  have resumed : restoreArgs b mode.equal (x.vote y (word (tag x y)))=d := by
    cases mode <;>apply Array.toList_inj.mp <;>
      simp only [Mode.equal,Mode.choose,restoreArgs,List.zipIdx_cons,List.zipIdx_nil,List.foldl_cons,List.foldl_nil,
        Array.set!_eq_setIfInBounds,Array.toList_setIfInBounds] <;>rfl
  have called := c.equal.call (c.site 4) pass (votes i y hit) out resumed
    (Returns.before rest (step site release_))
  have more : runOp x.r.policy a x.r.mem (.borrow 10 mode.bucket ⟨true,[1]⟩)=.ok ⟨true,b,x.r.mem⟩ := by cases mode <;>rfl
  have clear : runOp x.r.policy b x.r.mem (.clear 11)=.ok ⟨true,b,x.r.mem⟩ := by cases mode <;>rfl
  let cost := price+1+(n+1)+2
  have seen := inspect (h:=h) (inc:=inc) (fuel:=cost) x c hit
  rw [if_pos eq] at seen
  exact ((called.before ((step (c.site 2) more).trans (step (c.site 3) clear))).before seen).extend (by unfold cost;omega)

end Vive.Core.Reference.Library.ByteProbe
