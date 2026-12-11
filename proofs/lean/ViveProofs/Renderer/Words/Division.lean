-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Worker.Body
import ViveProofs.Renderer.Words.Snapshots

/-! Execution of a complete unsigned division block. The stored outputs
    depend on the snapshots taken before the first assignment, even
    when the input and output slots overlap. -/
namespace ViveProofs.Renderer.Words.Division
open Vive.Core Native Reference Reference.Machine
open Vive.C.Scalar
open Renderer.Workers
open ScalarC.Workers (binding)
open ScalarC.Workers.Division
variable {w : Worker} {q : CheckedProc} {x y : Arg} {a b : UInt64} {addr : Address} {slots : Slots}
variable {store : Store} {l r : Expr} {how : Check} {quot rem yes no pc : Nat} {ok fail : String}

def values (slots : Slots) (quot rem : Nat) (a b : UInt64) : Slots :=
  (slots.set! quot (some (.word (a/b)))).set! rem (some (.word (a%b)))

def Compatible (how : Check) (b : UInt64) :=
  (how = .alwaysRefuse → b = 0) ∧ (how = .known → b ≠ 0)

theorem compatible (read : readArg slots y = .ok b) : Compatible (check y) b := by
  cases y with
  | reg _ => simp [Compatible,check]
  | lit _ => cases read; by_cases h : b = 0 <;> simp [Compatible,check,h]

def dest (addr : Address) (store : Store) (q r : Option Variable) (a b : UInt64) :=
  save (save store addr q (a/b)) addr r (a%b)

def effect (addr : Address) (store : Store) (q r : Option Variable) (ok fail : String) (a b : UInt64) : Exit :=
  if b = 0 then ⟨fail,store⟩ else ⟨ok,dest addr store q r a b⟩

def storedEffect (addr : Address) (store : Store) (q r : Option Variable) (ok fail : String) (b quo rem : UInt64) : Exit :=
  if b = 0 then ⟨fail,store⟩ else ⟨ok,save (save store addr q quo) addr r rem⟩

theorem worker_store {small : Bool} (limits : Limits small a b)
    (qRoom : Stores addr store qVar (a/b) quotient_) (rRoom : Stores addr store rVar (a%b) remainder_)
    (h : Compatible how b) (lhs : Outer addr store l a) (rhs : Outer addr store r b) :
    (workerBlock how l r qVar rVar ok fail small).exec addr store =
      some (storedEffect addr store qVar rVar ok fail b quotient_ remainder_) := by
  obtain ⟨left,right⟩ := limits
  unfold workerBlock
  by_cases zero : how = .alwaysRefuse
  · rw [if_pos zero,storedEffect,if_pos (h.1 zero)]
    rfl
  rw [if_neg zero]
  have tested : b = 0 → how = .test := by
    intro isZero
    cases how with
    | known => exact absurd isZero (h.2 rfl)
    | alwaysRefuse => contradiction
    | test => rfl
  split
  · rename_i empty
    simp at empty
    rw [Fragment.exec_specified, guards (small:=false) (s := State.enter [] store) (rhs _) (by simp) tested, empty.1,empty.2,storedEffect]
    by_cases hz : b = 0 <;> simp [hz,State.enter,dest,save]
  · simp only [Fragment.exec_specified,execute_append,Vive.C.Scalar.Divmod.declarations]
    rw [snapshot left right lhs rhs,guards read_den right tested,storedEffect]
    by_cases hz : b = 0
    · rw [if_pos hz,if_pos hz]
    rw [if_neg hz,if_neg hz]
    obtain ⟨div,mod_⟩ := results left right hz
    have qu : Sized small ((State.mk store (captured small a b)).lookup addr) (.binary .div num den) (a/b) :=
      (eval_binary .div read_num read_den).trans div
    have re : Sized small ((State.mk (save store addr qVar quotient_) (captured small a b)).lookup addr)
        (.binary .rem num den) (a%b) := (eval_binary .rem read_num read_den).trans mod_
    rw [store_cast qRoom qu,store_cast (qRoom.after rRoom) re]

theorem worker_eval_of {small : Bool} (limits : Limits small a b) (qRoom : Room addr store qVar) (rRoom : Room addr store rVar)
    (h : Compatible how b) (lhs : Outer addr store l a) (rhs : Outer addr store r b) :
    (workerBlock how l r qVar rVar ok fail small).exec addr store =
      some (effect addr store qVar rVar ok fail a b) :=
  worker_store limits qRoom.stores rRoom.stores h lhs rhs

theorem advance_div (hit : q.code[pc]? = some (.step (.divmod quot rem x y) yes no))
    (left : readArg slots x = .ok a) (right : readArg slots y = .ok b) :
    advance graph policy ⟨q,pc,slots⟩ [] m = .ok (if b = 0 then .next ⟨q,no,slots⟩ [] m
      else .next ⟨q,yes,values slots quot rem a b⟩ [] m) := by
  by_cases hz : b = 0 <;> simp [advance,hit,runOp,left,right,hz,bind,Except.bind,pure,Except.pure,values]

private theorem pair (hit : q.code[pc]? = some (.step (.divmod quot rem x y) yes no))
    (ran : advance graph policy ⟨q,pc,slots⟩ [] m = .ok out) :
    ∃ a b, readArg slots x = .ok a ∧ readArg slots y = .ok b := by
  cases left : readArg slots x with
  | error _ => simp [advance,hit,runOp,left,bind,Except.bind] at ran
  | ok a =>
    cases right : readArg slots y with
    | error _ => simp [advance,hit,runOp,left,right,bind,Except.bind] at ran
    | ok b => exact ⟨a,b,rfl,rfl⟩

theorem matched {plan : ScalarC.Workers.Bounds q} (visit : Vive.Analysis.Visit (RawStep q policy) start pc slots)
    (rule : Certifies plan pc w pcs quot rem x y yes no block)
    (hit : q.code[pc]? = some (.step (.divmod quot rem x y) yes no))
    (fetch : w.fetch (Vive.C.label pc) = some block) (sep : Distinct w addr) (live : Aligned w addr store slots)
    (ran : advance graph policy ⟨q,pc,slots⟩ [] m = .ok out) :
    Related q w pcs addr m out (w.step addr ⟨Vive.C.label pc,store⟩) := by
  obtain ⟨⟨tx,ty,tq,tr,okPC,failPC⟩,width,spec⟩ := rule
  generalize snapshot32 block = narrow at width spec
  obtain ⟨l,lhs,spec⟩ := Option.bind_eq_some.mp spec
  obtain ⟨r,rhs,form⟩ := Option.bind_eq_some.mp spec
  cases Option.some.inj form
  obtain ⟨a,b,left,right⟩ := pair hit ran
  have h := compatible right
  have execC := worker_eval_of (ok := Vive.C.label yes) (fail := Vive.C.label no)
    (limits (plan.get.upper_on_visit visit) width left right) (room live tq) (room live tr) h (fun _ => arg_value live tx lhs left) (fun _ => arg_value live ty rhs right)
  rw [advance_div hit left right] at ran
  cases ran
  simp only [Worker.step,fetch,execC,effect]
  by_cases hz : b = 0
  · simp only [if_pos hz]
    exact .next (failPC (fun known => h.2 known hz)) live
  · simp only [if_neg hz]
    exact .next (okPC (fun always => hz (h.1 always))) (aligned_save (aligned_save live sep tq (a/b)) sep tr (a%b))

end ViveProofs.Renderer.Words.Division
