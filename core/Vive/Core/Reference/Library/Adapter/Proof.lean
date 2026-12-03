-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Adapter.State

/-! Paths through a selected adapter. Steps use the same primitive
    semantics as Machine.advance. A call runs its worker under the real
    saved continuation, with the original argument order. -/
namespace Vive.Core.Reference.Library.Adapter
open Machine

/-- A path consisting only of input and length checks up to return. -/
def guardOp : Op → Bool
  | .set .. | .len .. | .cmp .. | .bin .. | .clear .. => true
  | _ => false

inductive Preflight (policy : RunPolicy) : Machine.Frame → Memory → Prop where
  | ret (site : q.code[pc]? = some (.ret ok)) : Preflight policy ⟨q,pc,s⟩ m
  | jump (site : q.code[pc]? = some (.jump j)) (rest : Preflight policy ⟨q,j,s⟩ m) :
      Preflight policy ⟨q,pc,s⟩ m
  | step (site : q.code[pc]? = some (.step op y n)) (allowed : guardOp op = true)
      (effect : runOp policy s m op = .ok ⟨ok,t,m'⟩)
      (rest : Preflight policy ⟨q,if ok then y else n,t⟩ m') : Preflight policy ⟨q,pc,s⟩ m

/-- Fixed adapter overhead plus a worker's cost per input element. -/
structure Cost where
  fixed : Nat
  rate : Nat
  deriving Repr

def Cost.bound (c : Cost) (n : Nat) := c.fixed + c.rate*n
def Cost.next (c : Cost) : Cost := ⟨c.fixed+1,c.rate⟩
def Cost.call (a b : Cost) : Cost := ⟨a.fixed+1+b.fixed,a.rate+b.rate⟩
def Cost.join (a b : Cost) : Cost := ⟨max a.fixed b.fixed,max a.rate b.rate⟩

theorem Cost.mono (c : Cost) (h : i ≤ j) : c.bound i ≤ c.bound j :=
  Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _

theorem Cost.next_bound (a : Cost) (n : Nat) : a.next.bound n = a.bound n + 1 := by
  simp only [bound,next]; omega
theorem Cost.call_bound (a b : Cost) (n : Nat) : (a.call b).bound n = a.bound n + 1 + b.bound n := by
  simp only [bound,call,Nat.add_mul]; omega
theorem Cost.left (a b : Cost) (n : Nat) : a.bound n ≤ (a.join b).bound n :=
  Nat.add_le_add (Nat.le_max_left ..) (Nat.mul_le_mul_right _ (Nat.le_max_left ..))
theorem Cost.right (a b : Cost) (n : Nat) : b.bound n ≤ (a.join b).bound n :=
  Nat.add_le_add (Nat.le_max_right ..) (Nat.mul_le_mul_right _ (Nat.le_max_right ..))

variable {W V I : Type}

abbrev World (I W V : Type) := I → Env W V

def site (e : World I W V) (q : CheckedProc) (pc : Nat) (s : Template W V) (x : I) : Machine.Frame :=
  ⟨q,pc,(e x).slots s⟩

def entry (e : World I W V) (q : CheckedProc) (s : Template W V) (x : I) : Machine.Frame :=
  frame q ((e x).slots s)

/-- A symbolic effect whose concrete operation agrees for every input. -/
structure Effect (env : World I W V) (op : Op) (s : Template W V) (start : Nat) where
  ok : Bool
  out : Template W V
  final : Nat
  sound : ∀ x, let e := env x
    runOp e.policy (e.slots s) (e.memory start) op = .ok ⟨ok,e.slots out,e.memory final⟩

/-- A uniform bound and exact public return for an entire class of inputs. -/
structure Summary (env : World I W V) (p : Checked) (f : I → Machine.Frame) (start : Nat) where
  ok : Bool
  out : Template W V
  final : Nat
  cost : Cost
  guardOnly : Bool
  returns : ∀ x, let e := env x
    Returns p e.policy (cost.bound e.units) (f x) (e.memory start) ok (e.slots out) (e.memory final)
  preflight : guardOnly = true → ∀ x, Preflight (env x).policy (f x) ((env x).memory start)

namespace Summary
variable {env : World I W V} {q : CheckedProc} {s : Template W V}

def ret {ok : Bool} (here : q.code[pc]? = some (.ret ok)) :
    Summary env p (site env q pc s) m :=
  ⟨ok,s,m,⟨1,0⟩,true,fun x => by
    dsimp only
    rw [Cost.bound,Nat.zero_mul,Nat.add_zero]; exact ⟨_,Library.ret here,by simp [Prefix]⟩,
    fun _ _ => .ret here⟩

def jump (here : q.code[pc]? = some (.jump j)) (rest : Summary env p (site env q j s) m) :
    Summary env p (site env q pc s) m where
  ok := rest.ok
  out := rest.out
  final := rest.final
  cost := rest.cost.next
  guardOnly := rest.guardOnly
  preflight := fun h x => .jump here (rest.preflight h x)
  returns := by
    intro x
    obtain ⟨slots,h,values⟩ := rest.returns x
    dsimp only
    rw [Cost.next_bound]
    exact ⟨slots,(Library.jump here).trans h,values⟩

def step (here : q.code[pc]? = some (.step op y n)) (effect : Effect env op s m)
    (rest : Summary env p (site env q (if effect.ok then y else n) effect.out) effect.final) :
    Summary env p (site env q pc s) m where
  ok := rest.ok
  out := rest.out
  final := rest.final
  cost := rest.cost.next
  guardOnly := guardOp op && rest.guardOnly
  preflight := fun h x =>
    .step here (Bool.and_eq_true_iff.mp h).1 (effect.sound x) (rest.preflight (Bool.and_eq_true_iff.mp h).2 x)
  returns := by
    intro x
    obtain ⟨slots,h,values⟩ := rest.returns x
    dsimp only
    rw [Cost.next_bound]
    exact ⟨slots,(Library.step here (effect.sound x)).trans h,values⟩

def call (here : q.code[pc]? = some (.step (.call name types args []) y n))
    (found : findProc p name = .ok callee) (plain : callee.decl.nativeLeaf.isSome = false)
    (worker : Summary env p (entry env callee (s.gather args)) m) (covers : args.length ≤ worker.out.size)
    (rest : Summary env p (site env q (if worker.ok then y else n) (s.restore args worker.out)) worker.final) :
    Summary env p (site env q pc s) m where
  ok := rest.ok
  out := rest.out
  final := rest.final
  cost := worker.cost.call rest.cost
  guardOnly := false
  preflight := by intro h; contradiction
  returns := by
    intro x
    obtain ⟨slots,done,values⟩ := worker.returns x
    rw [entry,Env.args] at done
    obtain ⟨unused,_,resume⟩ := ParallelReturn.whole_argument_call_exec
      (arm := ⟨name,args,[]⟩) ⟨q,pc,(env x).slots s⟩ here callee found plain _ _ (.returned _ slots) _ done []
    let extra := rest.cost.bound (env x).units
    obtain ⟨out,h,g⟩ := (rest.returns x).extend (fuel := unused + extra) (by omega)
    rw [site,Env.restore _ _ _ _ covers values] at h
    dsimp only
    rw [Cost.call_bound]
    exact ⟨out,(resume extra).trans h,g⟩

def enter (vacant : VacantLocals q count) (body : Summary env p (site env q 0 (s.enter count)) m) :
    Summary env p (entry env q s) m := by
  have eq : site env q 0 (s.enter count) = entry env q s := by
    funext x
    simp [site,entry,Env.enter _ _ vacant,frame]
  exact eq ▸ body

end Summary
end Vive.Core.Reference.Library.Adapter
