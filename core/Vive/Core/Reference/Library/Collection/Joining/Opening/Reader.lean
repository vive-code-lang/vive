-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Joining.Opening.Preflight

/-! Successful acquisition sets both positions to zero in the
    initial cursor. The remaining count includes every row
    and every intervening separator. -/
namespace Vive.Core.Reference.Library.Collection

namespace Joining
namespace Opening

def mode (m : Bool) := if m then Mode.join else Mode.concat
variable {r : Request} {p : Checked} {q : CheckedProc}
private def prepared (r : Request) (m : Bool) (l row col off phase : Option Value) :=
  let source := some r.rows.value
  let size := val (r.total m)
  let gap := word ((mode m).origin r).gap
  let dest := some (r.vector m [])
  if m then #[source,some (Store.slice r.sep),none,l,none,dest,gap,size,row,col,off,phase]
  else #[source,none,dest,size,row,col,gap]
private def wire_ (r : Request) (m : Bool) :=
  let source := some r.rows.value
  let token := some (State.tokenAt r m)
  let gap := word ((mode m).origin r).gap
  if m then #[source,some (Store.slice r.sep),token,none,none,none,gap,none,none,none,none,none]
  else #[source,token,none,none,none,none,gap]
local notation "op" => runOp r.rows.policy
abbrev z := word 0
private def a (r : Request) (m) := prepared r m none z none none none
private def b (r : Request) (m) := prepared r m none z z none none
private def c (r : Request) := prepared r true none z z z none
private def d (r : Request) := prepared r true none z z z z
private def e (r : Request) := prepared r true (some (.record [.word 0,.word 0])) none none z z
private def f (r : Request) := ((e r).set! 4 (some (.record [.word 0]))).set! 10 none
private theorem concat (s : Reader p q .concat) : continuation .concat r (State.tokenAt r false) 8 p q := by
  let m := r.after false
  have x : op (Mode.concat.started r) m (.set 4 (.lit 0))=.ok ⟨true,a r false,m⟩ := rfl
  have y : op (a r false) m (.set 5 (.lit 0))=.ok ⟨true,b r false,m⟩ := rfl
  have z_ : op (b r false) m (.pack 1 [2,4,5,3])=.ok ⟨true,wire_ r false,m⟩ := rfl
  have close : Returns p r.rows.policy 1 ⟨q,6,wire_ r false⟩ m true (r.args false (State.tokenAt r false)) m :=
    ⟨_,ret (s.body.site 6),rfl⟩
  exact (close.before ((step (s.body.site 3) x).trans ((step (s.body.site 4) y).trans (step (s.body.site 5) z_)))).extend (by decide)
private theorem join (s : Reader p q .join) : continuation .join r (State.tokenAt r true) 8 p q := by
  let m := r.after true
  have x : op (Mode.join.started r) m (.set 8 (.lit 0))=.ok ⟨true,a r true,m⟩ := rfl
  have y : op (a r true) m (.set 9 (.lit 0))=.ok ⟨true,b r true,m⟩ := rfl
  have z_ : op (b r true) m (.set 10 (.lit 0))=.ok ⟨true,c r,m⟩ := rfl
  have w : op (c r) m (.set 11 (.lit 0))=.ok ⟨true,d r,m⟩ := rfl
  have u : op (d r) m (.pack 3 [8,9])=.ok ⟨true,e r,m⟩ := rfl
  have v : op (e r) m (.pack 4 [10])=.ok ⟨true,f r,m⟩ := rfl
  have end_ : op (f r) m (.pack 2 [3,4,5,7,11])=.ok ⟨true,wire_ r true,m⟩ := by
    simp [runOp,liveAt,f,e,prepared,wire_,Array.set!_eq_setIfInBounds,List.mapM,bind,Except.bind,pure,Except.pure] <;> rfl
  let go := run p r.rows.policy q m
  have mid : go 8 3 (Mode.join.started r)=go 4 7 (d r) :=
    (step (s.body.site 3) x).trans ((step (s.body.site 4) y).trans ((step (s.body.site 5) z_).trans (step (s.body.site 6) w)))
  refine ⟨wire_ r true,?_,rfl⟩
  exact mid.trans ((step (s.body.site 7) u).trans ((step (s.body.site 8) v).trans ((step (s.body.site 9) end_).trans (ret (s.body.site 10)))))
theorem ready (s : Reader p q (mode m)) : continuation (mode m) r (State.tokenAt r m) 8 p q := by
  cases m
  · exact concat s
  · exact join s
def build (s : Reader p q (mode m)) : Adapter.Implementation (State.spec m) p q where
  cost := ⟨s.w.cert.cost.fixed+11,s.w.cert.cost.rate⟩
  executes r := by
    have done := executed s (r:=r) (n:=7) (fun _=>ready s)
    have bound : s.w.cert.cost.bound r.rows.len+1+9+1≤s.w.cert.cost.fixed+11+s.w.cert.cost.rate*r.rows.len := by
      unfold Adapter.Cost.bound;omega
    cases m <;> exact done.extend bound
def begin? [DecidableEq Instr] (m : Bool) (p : Checked) (q : CheckedProc) := (read? p q (mode m)).map build
end Opening
end Joining

end Vive.Core.Reference.Library.Collection
