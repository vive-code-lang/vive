-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Adapter.Binding

/-! Paths through a selected adapter. Steps use the same primitive
    semantics as Machine.advance. A call runs its worker under the real
    saved continuation, with the original argument order. -/
namespace Vive.Core.Reference.Library.Adapter
open Machine

/-- A path consisting only of input and length checks up to return. -/
def guardOp (ok : Bool) : Op → Bool
  | .set .. | .len .. | .cmp .. | .bin .. | .clear ..
  | .scalar _ (.copy _) | .scalar _ (.integer ⟨.bits,_,_⟩ ..) => true
  | .openSpan .. => !ok
  | _ => false

inductive Preflight (policy : RunPolicy) : Machine.Frame → Memory → Prop where
  | ret (site : q.code[pc]? = some (.ret ok)) : Preflight policy ⟨q,pc,s⟩ m
  | jump (site : q.code[pc]? = some (.jump j)) (rest : Preflight policy ⟨q,j,s⟩ m) :
      Preflight policy ⟨q,pc,s⟩ m
  | step (site : q.code[pc]? = some (.step op y n)) (allowed : guardOp ok op = true)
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

variable {e : World I W V} {p : Checked} {f : I → Machine.Frame}

/-- An exact return on visible fields, with the full path cost. -/
structure Completion (e : World I W V) (p : Checked) (f : I → Machine.Frame) (start : Nat)
    (ok : Bool) (out : Template W V) (after : Nat) where
  cost : Cost
  runs : ∀ x, Returns p (e x).policy (cost.bound (e x).units) (f x) ((e x).memory start)
    ok ((e x).slots out) ((e x).memory after)

@[nospecialize] def Summary.finish? [DecidableEq W] [DecidableEq V] (path : Summary e p f start) (ok : Bool)
    (out : Template W V) (m := 0) : Option (Completion e p f start ok out m) :=
  if h : path.ok = ok ∧ path.final = m ∧ Prefix out path.out then
    some ⟨path.cost,fun x => by
      obtain ⟨slots,ran,full⟩ := path.returns x
      exact ⟨slots,by rwa [h.1,h.2.1] at ran,(e x).truncate h.2.2 full⟩⟩
  else none

end Vive.Core.Reference.Library.Adapter
