-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Adapter.Frame
import Vive.Core.Reference.Library.Call

/-! A segment stops at an explicit instruction of the current procedure.
    Its proof prefixes a continuation at that site with the checked
    operations and linked calls. Loop proofs instantiate the continuation
    with their induction hypothesis. -/
namespace Vive.Core.Reference.Library.Adapter
open Machine
variable {I W V : Type}

def Leads (p : Checked) (policy : RunPolicy) (bound : Nat) (f : Machine.Frame) (m : Memory)
    (g : Machine.Frame) (atEnd : Memory) :=
  ∀ {fuel ok out final}, Returns p policy fuel g atEnd ok out final → Returns p policy (bound+fuel) f m ok out final

structure Segment (env : World I W V) (p : Checked) (q : CheckedProc) (f : I → Machine.Frame)
    (start stop : Nat) where
  cost : Cost
  out : Template W V
  final : Nat
  leads : ∀ x, let e := env x
    Leads p e.policy (cost.bound e.units) (f x) (e.memory start) (site env q stop out x) (e.memory final)

namespace Segment
variable {e : World I W V} {s : Template W V}

private def here : Segment e p q (site e q pc s) m pc :=
  ⟨⟨0,0⟩,s,m,fun _ _ _ _ _ rest => by simpa [Cost.bound] using rest⟩

private def step (ins : q.code[pc]? = some (.step op y n)) (op_ : Effect e op s m)
    (rest : Segment e p q (site e q (if op_.ok then y else n) op_.out) op_.final stop) :
    Segment e p q (site e q pc s) m stop where
  cost := rest.cost.next
  out := rest.out
  final := rest.final
  leads := fun x fuel _ _ _ cont => by
    rw [Cost.next_bound,Nat.add_right_comm]
    exact (rest.leads x cont).before (Library.step ins (op_.sound x))

private def jump (ins : q.code[pc]? = some (.jump dest))
    (rest : Segment e p q (site e q dest s) m stop) : Segment e p q (site e q pc s) m stop where
  cost := rest.cost.next
  out := rest.out
  final := rest.final
  leads := fun x fuel _ _ _ cont => by
    rw [Cost.next_bound,Nat.add_right_comm]
    exact (rest.leads x cont).before (Library.jump ins)

private def call (ins : q.code[pc]? = some (.step (.call name types args []) y n))
    (found : findProc p name = .ok callee) (ordinary : callee.decl.nativeLeaf.isSome = false)
    (worker : Summary e p (entry e callee (s.gather args)) m) (enough : args.length ≤ worker.out.size)
    (rest : Segment e p q (site e q (if worker.ok then y else n) (s.restore args worker.out)) worker.final stop) :
    Segment e p q (site e q pc s) m stop where
  cost := worker.cost.call rest.cost
  out := rest.out
  final := rest.final
  leads := fun x fuel _ _ _ cont => by
    rw [Cost.call_bound,Nat.add_assoc]
    have data := worker.returns x
    change Returns _ _ _ (frame callee ((e x).slots (s.gather args))) _ _ _ _ at data
    rw [Env.args] at data
    exact invoke ins (parents := []) rfl found ordinary data
      (fun _ prefix_ => ((e x).restore s worker.out args enough prefix_).symm) (rest.leads x cont)

private def enter (vacant : VacantLocals q count) (body : Segment e p q (site e q 0 (s.enter count)) m stop) :
    Segment e p q (entry e q s) m stop := by
  have eq : site e q 0 (s.enter count) = entry e q s := by
    funext x; simp [site,entry,Env.enter _ _ vacant,frame]
  exact eq ▸ body
end Segment

namespace Reader
variable [DecidableEq W] [DecidableEq V] {e : World I W V} {p : Checked}

private def stopping (e : World I W V) (p : Checked) (q : CheckedProc) (stop : Nat) :
    PathOps e p q (fun pc s m => Segment e p q (site e q pc s) m stop) where
  stop? pc _ _ := if h : pc = stop then some (h ▸ Segment.here) else none
  ret? _ := none
  jump h a := Segment.jump h a
  step h op a := Segment.step h op a
  call h target plain worker enough a := Segment.call h target plain worker enough a

/-- With `again`, take at least one instruction before stopping. This
    checks the full path from a loop head back to that same head. -/
@[nospecialize] def segment? (r : Reader e p) (q : CheckedProc) (pc stop : Nat) (s : Template W V)
    (m := 0) (again := false) := follow r r.summarize? (stopping e p q stop) (q.code.size+1) again pc s m

@[nospecialize] def prelude? (r : Reader e p) (q : CheckedProc) (stop : Nat) (args : Template W V) (m := 0) :
    Option (Segment e p q (entry e q args) m stop) := do
  let count := q.decl.locals.length
  if h : VacantLocals q count then
    return Segment.enter h (← r.segment? q 0 stop (args.enter count) m)
  none
end Reader

end Vive.Core.Reference.Library.Adapter
