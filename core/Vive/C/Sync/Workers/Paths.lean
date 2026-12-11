-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Callback.Workers.Symbolic
import Vive.C.Sync.Workers.Host

/-! A worker path is checked over symbolic inputs and an arbitrary returned word. Creation covers failure and success. A token check covers both results of the comparison with zero. The inserted offer is the external C symbol, so the trace includes the staged call inside the parsed adapter. -/
namespace Vive.C.Sync.Workers

open Callback.Workers (Term Path Valid Env Supplies)
open Atomic.Public (writes)

def status (r : Role) (b : Bool) := if r.create then b else true

def guarded (r : Role) (b : Bool) : Option Callback.Workers.Test :=
  if r.tests then some ⟨.eq,.cell 3,.word 0,b⟩ else none

def value (r : Role) (b : Bool) : Option Term :=
  if writes r.primitive (status r b) then some (.cell 3) else none

def path (sym : String) (r : Role) (n : Names) (b : Bool) : Path :=
  let x := Term.cell 0
  let y := Term.cell 1
  let z := Term.cell 2
  let ok := status r b
  let out := value r b
  let message := response r Term.word x y z ok out
  ⟨sym,signature r n,frame r x y z none false,guarded r b,some ⟨modes r.primitive,message⟩,result r x y z ok b out⟩

def Passed (p : Callback.Workers.Program) (sym : String) (r : Role) (n : Names) :=
  (path sym r n true).check p ∧ (path sym r n false).check p

instance : Decidable (Passed p sym r n) := by unfold Passed; infer_instance

def point (x y z val : UInt64) := Callback.Workers.point ⟨none,0⟩ [x,y,z,val]

theorem point_frame (r : Role) (v : Option Term) (after_ : Bool) :
    (point x y z n).map.slots (frame r (.cell 0) (.cell 1) (.cell 2) v after_) =
      frame r x y z (v.map (point x y z n).eval) after_ := by
  cases r <;> rename_i op <;> cases op <;> cases v <;> cases after_ <;> rfl

theorem point_issue (r : Role) (v : Option Term) :
    (point x y z n).map.slots (issue r .word (.cell 0) (.cell 1) (.cell 2) v) =
      issue r id x y z (v.map (point x y z n).eval) := by
  cases r <;> rename_i op <;> cases op <;> cases v <;> rfl

def choice (r : Role) (rep : Atomic.Reply) := if r.tests then rep.output.getD 0 == 0 else rep.ok

theorem test (r : Role) (v : Atomic.Reply) : Valid (point x y z (v.output.getD 0)) (guarded r (choice r v)) := by
  unfold guarded choice
  split
  · intro t eq
    cases eq
    rfl
  · simp [Valid]

theorem selects {r : Role} {v : Atomic.Reply}
    (w : v.output.isSome = writes r.primitive v.ok) (b : v.ok = Atomic.Public.result r.primitive v.ok) :
    status r (choice r v) = v.ok ∧ ((value r (choice r v)).map (point x y z (v.output.getD 0)).eval) = v.output := by
  have eq : status r (choice r v) = v.ok := by
    cases r <;> rename_i op <;> cases op <;> first | rfl | exact b.symm
  refine ⟨eq,?_⟩
  simp only [value,eq,←w]
  cases v.output <;> rfl

end Vive.C.Sync.Workers
