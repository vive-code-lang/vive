-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Joined.Protocol

/-! The two independent local controllers after launch. Each controller offers its next native request, then advances using the actual reply. Combining their paths gives every interleaving admitted by the selected source actors. -/
namespace Vive.C.Sync.Joined

open Scheduled (Note)
open Atomic (Request Reply)
open Vive.Memory (Interleave)

inductive Left | compare | signal | done deriving Repr, DecidableEq
inductive Right | clone | increase | poll | cleanup | release | done deriving Repr, DecidableEq
inductive Side | left | right deriving Repr, DecidableEq
abbrev Actors := Left × Right

def start_ : Actors := (.compare,.clone)
def stop_ : Actors := (.done,.done)

structure Pair where
  c : Config
  token : UInt64
  count : UInt64
  deriving Repr, DecidableEq

def Pair.left (p : Pair) : Left → Option Request
  | .compare => some (.compare p.count p.c.start p.c.goal)
  | .signal => some (.store p.token 1)
  | .done => none

def Pair.right (p : Pair) : Right → Option Request
  | .clone => some (.clone p.count)
  | .increase => some (.modify p.count .add p.c.before_)
  | .poll => some (.load p.token)
  | .cleanup => some (.modify p.count .add p.c.cleanup)
  | .release => some (.release p.count)
  | .done => none

def Pair.advance (p : Pair) (b : Reply) : Left → Left
  | .compare => if b.output = some p.c.start then .signal else .compare
  | .signal | .done => .done

def resume (b : Reply) : Right → Right
  | .clone => .increase
  | .increase => .poll
  | .poll => if b.output = some 0 then .poll else .cleanup
  | .cleanup => .release
  | .release | .done => .done

def Pair.next (p : Pair) (v : Actors) : Side → Option Request
  | .left => p.left v.1
  | .right => p.right v.2

def Pair.progress (p : Pair) (s : Side) (r : Reply) (v : Actors) : Actors :=
  match s with | .left => (p.advance r v.1,v.2) | .right => (v.1,resume r v.2)

inductive Local (call : A → Option Request) (next : Reply → A → A) (stop : A) : A → List Note → Prop where
  | done : Local call next stop stop []
  | step {m : Note} (here : call a = some m.call) (more : Local call next stop (next m.reply a) xs) :
      Local call next stop a (m::xs)

variable {p : Pair}
theorem Signals.stage (s : Signals p.token p.count p.c.start p.c.goal xs) :
    Local p.left p.advance .done .compare xs := by
  induction s with
  | done =>
    refine .step rfl ?_
    simp only [Pair.advance,compared,val,↓reduceIte]
    exact .step rfl .done
  | again miss _ ih =>
    refine .step rfl ?_
    simpa [Pair.advance,compared,val,miss] using ih

theorem Polls.stage (s : Polls p.token p.count p.c.cleanup xs) :
    Local p.right resume .done .poll xs := by
  induction s with
  | stop ok =>
    refine .step rfl ?_
    simp only [resume,loaded,val,Option.some.injEq,if_neg ok]
    exact .step rfl (.step rfl .done)
  | again _ ih => exact .step rfl ih

theorem Work.stage (s : Work p.token p.count p.c.before_ p.c.cleanup xs) :
    Local p.right resume .done .clone xs := by
  cases s with | entry t => exact .step rfl (.step rfl t.stage)

inductive Steps (p : Pair) : Actors → List Note → Prop where
  | done : Steps p stop_ []
  | step (side : Side) {m : Note} (here : p.next a side = some m.call)
      (tail : Steps p (p.progress side m.reply a) xs) : Steps p a (m::xs)

private theorem together (r : Interleave xs ys both)
    (l : Local p.left p.advance .done a xs) (h : Local p.right resume .done b ys) : Steps p (a,b) both := by
  induction r generalizing a b with
  | nil => cases l; cases h; exact .done
  | left _ ih => cases l with | step call more => exact .step .left call (ih more h)
  | right _ ih => cases h with | step call more => exact .step .right call (ih l more)

theorem Both.stages (actors : Both p.c p.token p.count xs) : Steps p start_ xs := by
  obtain ⟨_,_,left_,right_,mix⟩ := actors
  exact together mix left_.stage right_.stage

end Vive.C.Sync.Joined
