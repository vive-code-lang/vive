import Vive.Std.Runtime
import Vive.SystemBank

namespace Vive.Model.Optimization.SavedWords


open Language System

abbrev Statement := Instr Standard.Op Standard.Cut

/-- Forward only the edge that pushed the value. Other predecessors can
still enter the restore and pop their own saved word or take its empty edge. -/
def rewrite (code : Array (Option Statement)) (stmt : Statement) : Statement := Id.run do
  let .prim (.inl (.system (.save slot arg))) next _ := stmt | return stmt
  let some (some (.prim (.inl (.system (.restore dst src))) yes _)) := code[next]? | return stmt
  if src == slot then return .prim (.inl (.system (.set dst arg))) yes yes
  return stmt

/-- Saving and popping this row restores its exact previous contents, even
when it already held other saved words. The result is written to the
destination only after the argument is evaluated in the original state. -/
theorem exec_pair {x : State} (stack : x[slot]? = some row) (dstExists : x[dst]? = some out)
    (value : arg.eval x = some v) (pushEnv popEnv setEnv : Bool) :
    let saved := x.set slot (row.save v)
    exec (.save slot arg) x pushEnv = some (true, saved) ∧
    exec (.restore dst slot) saved popEnv = some (true, putWord x dst v) ∧
    exec (.set dst arg) x setEnv = some (true, putWord x dst v) := by
  obtain ⟨inside, eq⟩ := List.getElem?_eq_some_iff.mp stack
  have existing : x.set slot row = x := by rw [← eq, List.set_getElem_self]
  simp [exec, stack, dstExists, value, List.getElem?_set_self inside, existing]

private theorem dispatch_heap {x : Standard.Local} {g : Standard.Shared bits} {e : Turn Standard.Event}
    (ran : exec op x.1.1 e.env.1.1 = some (true, y)) :
    dispatch (Standard.runtime cap tk) e f pc x g (.prim (.inl (.system op)) yes no) =
      some (.active f yes ((y,x.1.2),x.2),g) := by
  obtain ⟨⟨heap,ch⟩,libs⟩ := x
  obtain ⟨⟨⟨⟩,queue⟩,world⟩ := g
  obtain ⟨path,branch,⟨⟨choice,io⟩,event⟩⟩ := e
  simp only at ran
  simp [dispatch, Standard.runtime, Link.left_effect, LinkProgram.runtime, System.runtime, ran, pick]

/-- At the common successor the two original dispatches and the replacement
agree on every row and capability. Neither dispatch changes shared state.
The restore may see a different shared state and turn from the save. -/
theorem rewrite_pair {x : Standard.Local} (g h : Standard.Shared bits) (push pop : Turn Standard.Event)
    (target : code[next]? = some (some (.prim (.inl (.system (.restore dst slot))) yes no)))
    (stack : x.1.1[slot]? = some row) (dstExists : x.1.1[dst]? = some out)
    (value : arg.eval x.1.1 = some v) :
    let saved : Standard.Local := ((x.1.1.set slot (row.save v),x.1.2),x.2)
    let final : Standard.Local := ((putWord x.1.1 dst v,x.1.2),x.2)
    let save : Statement := .prim (.inl (.system (.save slot arg))) next fail
    dispatch (Standard.runtime cap tk) push f pc x g save = some (.active f next saved,g) ∧
    dispatch (Standard.runtime cap tk) pop f next saved h (.prim (.inl (.system (.restore dst slot))) yes no) =
      some (.active f yes final,h) ∧
    dispatch (Standard.runtime cap tk) pop f pc x h (rewrite code save) = some (.active f yes final,h) := by
  obtain ⟨saved, restored, assigned⟩ := exec_pair stack dstExists value push.env.1.1 pop.env.1.1 pop.env.1.1
  refine ⟨dispatch_heap saved, dispatch_heap restored, ?_⟩
  simpa [rewrite, target] using (dispatch_heap (e := pop) (pc := pc) (f := f)
    (yes := yes) (no := yes) (g := h) (tk := tk) (cap := cap) assigned)

end Vive.Model.Optimization.SavedWords
