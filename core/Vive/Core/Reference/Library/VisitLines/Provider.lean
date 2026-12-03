-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.VisitLines.Binding
import Vive.Core.Reference.Library.Transfer.Exchange
import Vive.Core.Reference.Provider.Synchronous.Replay

/-! The selected provider invokes its checked callback and
    stages the actual scanner result. The ordinary driver
    exposes a returned value and the ordered journal of
    calls; a fault has its own diagnostic. -/
namespace Vive.Core.Reference.Library.VisitLines

open Provider (Driver)
variable (b : Binding src p d)

def play (p : Checked) (d : Proc) (q : CheckedProc) (policy : RunPolicy) (fuel : Nat) (input : Slots) (mem : Memory) (log : List Turn) :
    Result (Machine.Stop × Memory × List Turn) := do
  let ctx ← liveAt input 0
  let data ← readByteView input 1
  let r ← walk p policy q fuel ctx data mem
  return (stage d data r.last,r.mem,log ++ r.turns)

abbrev Binding.play (b : Binding src p d) := VisitLines.play p d b.proc

theorem Binding.done_ (log : List Turn)
    (ran : walk p policy b.proc fuel ctx data m = .ok j) :
    b.play policy fuel (args ctx data) m log = .ok (stage d data j.last,j.mem,log ++ j.turns) := by
  have self : liveAt (args ctx data) 0 = .ok ctx := rfl
  have window : readByteView (args ctx data) 1 = .ok data := rfl
  simp only [Binding.play,VisitLines.play,self,window,ran,bind,Except.bind,pure,Except.pure]

def Binding.service (policy : RunPolicy) (fuel : Nat) : Provider.Synchronous.Service (List Turn) := fun leaf inputs m log => do
  let some (.external name) := leaf.nativeLeaf | throw "expected external line provider"
  if name != symbol then throw "expected visit_lines"
  b.play policy fuel inputs m log

theorem Binding.serves (ran : walk p policy b.proc fuel ctx data m = .ok j) :
    b.service policy fuel d (args ctx data) m log = .ok (stage d data j.last,j.mem,log ++ j.turns) := by
  simpa [service,b.role] using b.done_ log ran

abbrev Binding.driver (policy : RunPolicy) (fuel : Nat) := (b.service policy fuel).ordinary

theorem Binding.coherent : (b.driver policy fuel).coherent := by
  intro l r tag hl hr
  funext v m trace
  unfold driver Provider.Synchronous.Service.ordinary service
  dsimp only
  rw [hl,hr]

theorem Binding.replies
    (ran : walk p policy b.proc fuel ctx data m = .ok ⟨turns,.returned final_ value,m⟩) :
    Transfer.Replied (b.driver policy fuel).oracle symbol (args ctx data) m log
      ⟨value.isSome,published final_ data value,m⟩ (log ++ turns) := by
  have result (a : Proc) (role : a.nativeLeaf = some (.external symbol)) :
      b.driver policy fuel a (args ctx data) m log =
        .ok (⟨value.isSome,published final_ data value,m⟩,log ++ turns) := by
    simp [Binding.driver,Binding.service,Provider.Synchronous.Service.ordinary,role,b.done_ log ran,b.route.post,bind,Except.bind,pure,Except.pure]
  intro out next
  constructor
  · rintro ⟨a,role,raw⟩
    cases (result a role).symm.trans raw
    exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨d,b.role,result d b.role⟩

end Vive.Core.Reference.Library.VisitLines
