-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.PackedKey.Probe.Step

namespace Vive.Core.Reference.Library.PackedKey.Probe
open ContentKey Machine
variable (x : Input) {mode : Mode} (c : Certificate mode p q)

def Certificate.price (c : Certificate mode p q) (x : Input) :=
  c.equal.cert.cost.bound (units x.key)
def tag (x : Input) (y : Pair) : UInt64 := if same y.key x.key then 1 else 0

private theorem vote (y : Pair) (sz : y.key.sized) :
    Returns p x.r.policy (c.price x) (frame c.equal.proc (x.vote y none)) x.r.mem true
      (x.vote y (word (tag x y))) x.r.mem := by
  let a : BytesMatch.Input := ⟨y.key,x.r,sz⟩
  have step_ : Returns p x.r.policy (c.equal.cert.cost.bound x.r.group)
      (frame c.equal.proc (x.vote y none)) x.r.mem true (x.vote y (word (tag x y))) x.r.mem :=
    c.equal.cert.executes a
  exact step_.extend (c.equal.cert.cost.mono x.cost)

theorem compare (hit : x.table.at? i=some y) (eq : digest y.key=digest x.key)
    (rest : x.finishes mode p n ⟨q,mode.pc 5,x.row mode i y (word (digest y.key)) inc none (word (tag x y))⟩) :
    x.finishes mode p (c.price x+n+7) ⟨q,mode.pc 11,x.row mode i none h inc⟩ := by
  let a := x.row mode i y (word (digest y.key)) inc
  let b := x.row mode i y (word (digest y.key)) inc (x.held y)
  let d := x.row mode i y (word (digest y.key)) inc (x.held y) (word (tag x y))
  let f := x.row mode i y (word (digest y.key)) inc none (word (tag x y))
  have site : q.code[mode.answer]?=some (.step (.endLoans [10]) (mode.pc 5) (mode.pc 5)) := by
    rw [c.body.site];cases mode <;>rfl
  have release_ : runOp x.r.policy d x.r.mem (.endLoans [10])=.ok ⟨true,f,x.r.mem⟩ := by cases mode <;>rfl
  have pass : (mode.equal.map (b[·]!)).toArray=x.vote y none := by cases mode <;>rfl
  have out : mode.equal.length ≤ (x.vote y (word (tag x y))).size := by cases mode <;>exact Nat.le_refl _
  have resumed : restoreArgs b mode.equal (x.vote y (word (tag x y)))=d := by
    cases mode <;>apply Array.toList_inj.mp <;>
      simp only [Mode.equal,Mode.choose,restoreArgs,List.zipIdx_cons,List.zipIdx_nil,List.foldl_cons,List.foldl_nil,
        Array.set!_eq_setIfInBounds,Array.toList_setIfInBounds] <;>rfl
  have called := c.equal.call (c.site 4) pass (vote x c y (x.size hit)) out resumed
    (Returns.before rest (step site release_))
  have more : runOp x.r.policy a x.r.mem (.borrow 10 mode.bucket ⟨true,[1]⟩)=.ok ⟨true,b,x.r.mem⟩ := by cases mode <;>rfl
  have clear : runOp x.r.policy b x.r.mem (.clear 11)=.ok ⟨true,b,x.r.mem⟩ := by cases mode <;>rfl
  let cost := c.price x+1+(n+1)+2
  have seen := inspect (h:=h) (inc:=inc) (fuel:=cost) x c hit
  rw [if_pos eq] at seen
  exact ((called.before ((step (c.site 2) more).trans (step (c.site 3) clear))).before seen).extend (by unfold cost;omega)

end Vive.Core.Reference.Library.PackedKey.Probe
