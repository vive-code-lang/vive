-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Capabilities
import Vive.Core.Typing.Authority
import Vive.Core.Reference.ParallelReturn

/-! The executable grant transfer emits precisely the obligations in
    the declarative protocol rule. This includes both call outcomes,
    refused window setup and the four possible results of a fork. -/
namespace Vive.Core.Capabilities

open Typing (Arrives Authorized Found)
open Reference.ParallelReturn (site_calls)

def Covers (q : CheckedProc) (held : Table) (xs : List Claim) :=
  ∀ x ∈ xs, Arrives q held x.1 x.2

private def Accept (r : Result α) (P : α → Prop) := ∃ x, r = .ok x ∧ P x

@[simp] private theorem accept_pure {x : α} : Accept (pure x) P ↔ P x := by simp [Accept,pure,Except.pure]
@[simp] private theorem accept_ok {x : α} : Accept (.ok x) P ↔ P x := by simp [Accept]
@[simp] private theorem accept_throw : Accept (throw e) P ↔ False := by simp [Accept,throw]
@[simp] private theorem accept_error : Accept (.error e) P ↔ False := by simp [Accept]

@[simp] private theorem bind_accept {f : α → Result β} : Accept (r >>= f) P ↔ Accept r (fun x => Accept (f x) P) := by
  cases r <;> simp [bind,Except.bind]

@[simp] private theorem option_accept {f : α → Result β} :
    Accept (Option.elim o (.error why) f) P ↔ Found o (fun x => Accept (f x) P) := by
  cases o <;> simp [Found]

@[simp] private theorem accept_map (f : α → β) : Accept (f <$> r) P ↔ Accept r (fun x => P (f x)) := by
  cases r <;> simp [Functor.map,Except.map]

@[simp] private theorem some_found : Found (some x) P ↔ P x := by simp [Found]

private theorem answers {P : Bool → Prop} : (∀ b, P b) ↔ P true ∧ P false := Bool.forall_bool.trans and_comm

@[simp] private theorem require_accept :
    Accept (require g s) P ↔ Standard.rules.fits g s ∧ P () := by
  unfold require
  cases Standard.rules.fits g s <;> simp

@[simp] private theorem split_accept :
    Accept (Capabilities.split grant g) P ↔ Found (Standard.rules.split grant g) P := by simp [Capabilities.split]

@[simp] private theorem join_accept :
    Accept (join grant x y) P ↔ Found (Standard.rules.join grant x y) P := by simp [join]

@[simp] private theorem both {P : α → Prop} {B : Prop} :
    Found o (fun x => P x ∧ B) ↔ Found o P ∧ B := by cases o <;> simp [Found]

@[simp] private theorem left {P : α → Prop} {B : Prop} :
    Found o (fun x => B ∧ P x) ↔ B ∧ Found o P := by cases o <;> simp [Found]

private theorem authority (op : Vive.Std.Operation) : authorityOp op.model = Typing.authority op := by cases op <;> rfl

private theorem lookup_cut (d : Proc) (pc : Nat) :
    d.body[pc]!.grantCut = d.body[pc]?.bind (·.grantCut) := by
  by_cases hi : pc < d.body.size
  · simp [getElem!_pos d.body pc hi,hi]
  · rw [getElem!_neg d.body pc hi,getElem?_neg d.body pc hi]; rfl

private theorem lookup_total (d : Proc) (pc : Nat) :
    d.body[pc]!.totalFork = d.body[pc]?.any (·.totalFork) := by
  by_cases hi : pc < d.body.size
  · simp [getElem!_pos d.body pc hi,hi]
  · rw [getElem!_neg d.body pc hi,getElem?_neg d.body pc hi]; rfl

@[simp] private theorem call_cut : callCut q pc d = Typing.cut q pc d.capabilities.entry.callCut := by
  unfold callCut Typing.cut; rw [lookup_cut]

@[simp] private theorem fork_cut : forkCut q site l r = Typing.cut q site.gate (l.capabilities.entry.forkCut r.capabilities.entry) := by
  unfold forkCut Typing.cut; rw [lookup_cut]

@[simp] private theorem empty : Covers q h [] := by simp [Covers]
@[simp] private theorem more : Covers q h ((pc,g)::xs) ↔ Arrives q h pc g ∧ Covers q h xs := List.forall_mem_cons
@[simp] private theorem append : Covers q h (xs++ys) ↔ Covers q h xs ∧ Covers q h ys := List.forall_mem_append
@[simp] private theorem opt {a : Option Standard.Ctx} :
    Covers q h (a.map (pc,·)).toList ↔ ∀ x ∈ a.toList, Arrives q h pc x := by cases a <;> simp

private theorem map_arms (xs : List α) (f : α → Result Claim) :
    Accept (xs.mapM f) (Covers q h) ↔ ∀ x ∈ xs, Accept (f x) (fun y => Arrives q h y.1 y.2) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.mapM_cons,List.forall_mem_cons,←ih]
    cases f x <;> cases xs.mapM f <;> simp [bind,Except.bind,Covers]

private theorem calling :
    Accept (expand p faulty q pc g (.step (.call name ts args ws) y n)) (Covers q h) ↔
      Authorized p q pc h (.ofList faulty) g (.step (.call name ts args ws) y n) := by
  simp only [Authorized]
  simp only [expand,bind_accept,accept_pure,option_accept,split_accept,join_accept,require_accept,call_cut]
  cases k : faulty.contains name <;> cases w : ws.isEmpty <;>
    simp_all [Std.HashSet.mem_iff_contains,Typing.exits,answers,-Bool.forall_bool,and_comm,and_left_comm,and_assoc]

private theorem independent {P : α → Prop} {R : Prop} :
    Accept r (fun x => P x ∧ R) ↔ Accept r P ∧ R := by cases r <;> simp

private theorem map_tail (xs : List α) (f : α → Result Claim) (rest) :
    Accept (xs.mapM f) (fun ys => Covers q h (ys ++ rest)) ↔
      (∀ x ∈ xs, Accept (f x) (fun y => Arrives q h y.1 y.2)) ∧ Covers q h rest := by
  simp only [append,independent,map_arms]

private theorem every {P : Bool × Bool → Prop} :
    (∀ x ∈ ([true,false].flatMap fun x => [true,false].map (x,·)), P x) ↔ ∀ a b, P (a,b) := by
  constructor
  · intro h a b
    apply h
    cases a <;> cases b <;> simp
  · exact fun h ⟨a,b⟩ _ => h a b

private theorem unstarted {flag : Bool} :
    Covers q h (if flag then [] else [(i,g)]) ↔ (!flag → Arrives q h i g) := by cases flag <;> simp

private theorem forking :
    Accept (expand p faulty q pc g (.step .joinStart y n)) (Covers q h) ↔
      Authorized p q pc h (.ofList faulty) g (.step .joinStart y n) := by
  simp only [Authorized]
  cases run : Parallel.site q pc with
  | error e => simp [expand,run,Found,Except.toOption]
  | ok site =>
    have gate := (site_calls _ _ _ run).1
    simp only [expand,run,bind_accept,accept_ok,accept_pure,option_accept,split_accept,require_accept,fork_cut]
    simp only [map_tail,every,Typing.Fork,Except.toOption,some_found,Typing.exits,unstarted,lookup_total,gate,
      bind_accept,accept_pure,join_accept]

theorem expansion_iff :
    (∃ edges, expand p faulty q pc g ins = .ok edges ∧ Covers q h edges) ↔
      Authorized p q pc h (.ofList faulty) g ins := by
  change Accept _ (Covers q h) ↔ _
  unfold Authorized
  split
  · rename_i ok
    unfold Typing.exits
    cases eq : Standard.rules.fits g (if ok then q.decl.capabilities.yes else q.decl.capabilities.no).model <;> simp [expand,eq]
  · simp [expand]
  · simp [expand]
  · rename_i op y n
    simp only [expand,authority]
    cases Standard.rules.prim (Typing.authority op) g <;> simp [Found]
  · exact calling
  · exact forking
  · rename_i op y n a b c
    simp_all [expand]
    split <;> simp_all

/-- An absent instruction defaults to a fork. Its site reader checks
    the true graph before expanding, so a successful expansion always
    refers to an instruction in the input array. -/
theorem expanded_pc (hit : expand p names q pc g q.code[pc]! = .ok edges) : pc < q.code.size := by
  by_cases hi : pc < q.code.size
  · exact hi
  rw [getElem!_neg q.code pc hi] at hit
  change expand p names q pc g (.step .joinStart 0 0) = .ok edges at hit
  simp only [expand] at hit
  obtain ⟨s,run,_⟩ := Result.bind_ok hit
  exact (Array.getElem?_eq_some_iff.mp (site_calls _ _ _ run).2.1).1

end Vive.Core.Capabilities
