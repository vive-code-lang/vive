-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Catalog.Keyed
import Vive.Core.Reference.Library.Collection.Decision.Answer
import Vive.Core.Reference.Library.Call
import Vive.Compiler.Correspondence.Equality

/-! A keyed answer calls the selected structural comparator,
    then the ordinary decision worker. The public state
    advances by the resulting declared order code. -/
namespace ViveProofs.Libraries.Authored
open Vive.Core

namespace Decision.Key
open Reference Reference.Library
open Reference.Library.Collection.Decision (Scan Reply answer? answered)
open StructuralKeys (Plan)
structure Request (plan : Plan) where
  scan : Scan
  valid : scan.active
  projected : Value
  target : Value
  left : plan.Ready projected
  right : plan.Ready target
def code (a z : String) : List Instr := [
  .step (.set 5 (.lit 1)) 1 1,.step (.call a [] [2,3,5] []) 2 2,
  .step (.call z [] [0,1,5,4] []) 3 4,.ret true,.ret false]
structure Reader (rs : List Record) (ty : Ty) (p : Checked) (q : CheckedProc) where
  cmp : Library.Worker p (fun t=>StructuralKeys.Witness rs p t .compareRef ty)
  apply : Library.Worker p (Adapter.Implementation (answered false) p)
  body : Body q (code cmp.name apply.name) 1
def read? (rs : List Record) (ty : Ty) (p : Checked) (q : CheckedProc) : Option (Reader rs ty p q) := do
  let cmp ← Library.Worker.find? p q 1 (fun t=>(StructuralKeys.inspect rs p t .compareRef ty).toOption)
  let apply ← Library.Worker.find? p q 2 (answer? false p)
  let body ← body? q (code cmp.name apply.name) 1
  return ⟨cmp,apply,body.down⟩
namespace Request
variable {k} (r : Request k)
abbrev src := r.scan.src
abbrev mem := r.src.mem
abbrev policy := r.src.policy
def reply (w : UInt64) : Reply := ⟨r.scan,r.valid,w⟩
def value := Collection.Store.slice r.src.data
def args (before after : Option Value) :=
  #[some r.value,before,some (Value.reference r.projected),some (Value.reference r.target),after]
def orig := r.args r.scan.pending none
def new_ (w : UInt64) := r.args none ((r.reply w).after false).token
def model (k) (r : Request k) : Requirement :=
  ⟨r.orig,r.mem,r.policy,fun ok out m=>∃ w,ok=true ∧ out=r.new_ w ∧ m=r.mem ∧ IndexedSort.Rank k.order r.projected r.target w⟩
def before (w : UInt64) := r.orig.push (word w)
def after (w : UInt64) := (r.new_ w).push (word w)
end Request
variable {rs ty p q} (b : Reader rs ty p q) (r : Request b.cmp.cert.plan) (w : UInt64)
private theorem proceed (ok : w.toNat≤2) :
    ∃ n,Returns p r.policy n ⟨q,2,r.before w⟩ r.mem true (r.new_ w) r.mem := by
  let a := r.reply w
  let res := (a.after false).token
  have expected : answered false a =
      ⟨#[some r.value,some r.scan.pending,word w,none],r.mem,r.policy,0,true,#[some r.value,none,word w,some res],r.mem⟩ := by
    have h : a.order false≤2 := ok
    simp only [answered,Reply.spec,if_pos h];rfl
  have run := b.apply.cert.executes a
  rw [expected] at run
  let xs := [0,1,5,4]
  have pass : (xs.map fun i=>(r.before w)[i]!).toArray=#[some r.value,some r.scan.pending,word w,none] := rfl
  have restore : restoreArgs (moveArgs (r.before w) xs) xs #[some r.value,none,word w,some res]=r.after w := by
    simp [xs,restoreArgs,moveArgs,Request.before,Request.after,Request.new_,Request.orig,Request.args,
      Array.set!_eq_setIfInBounds,res,a]
  have end_ : Returns p r.policy 1 ⟨q,3,r.after w⟩ r.mem true (r.new_ w) r.mem := ⟨_,ret (b.body.site 3),rfl⟩
  exact ⟨_,b.apply.call (b.body.site 2) pass run (Nat.le_refl 4) restore end_⟩
theorem result : (Request.model _ r).run p q := by
  obtain ⟨n,w,run,rank⟩ := b.cmp.cert.meaning r.policy r.mem _ _ r.left r.right
  have low : w.toNat≤2 := by rcases rank.values with h|h|h <;> subst w <;> decide
  obtain ⟨k,next⟩ := proceed b r w low
  let pair := fun v => #[some (Value.reference r.projected),some (Value.reference r.target),word v]
  have pass : ([2,3,5].map fun i=>(r.before 1)[i]!).toArray=pair 1 := rfl
  have restore : restoreArgs (moveArgs (r.before 1) [2,3,5]) [2,3,5] (pair w)=r.before w := by
    simp [pair,restoreArgs,moveArgs,Request.before,Request.orig,Request.args,Array.set!_eq_setIfInBounds]
  have done := b.cmp.call (b.body.site 1) pass run (Nat.le_refl 3) restore next
  have init : runOp r.policy (r.orig++Array.replicate 1 none) r.mem (.set 5 (.lit 1))=.ok ⟨true,r.before 1,r.mem⟩ := rfl
  have owned := done.before (step (b.body.site 0) init)
  refine ⟨n+1+k+1,true,r.new_ w,r.mem,?_,w,rfl,rfl,rfl,rank⟩
  rw [Machine.frame,entry_vacant_locals b.body.vacant];exact owned
def rule (rs : List Record) (ty : Ty) :=
  Catalog.Keyed.make (rs:=rs) (ty:=ty) "Decision.Key.Request.model"
    "a pending probe and two ready operands of the declared key type"
    "advances the search using the structural rank of the projected key relative to the target"
    "total" "consumes the pending role, retaining both keys, the source and memory" Request.model fun p q=>do
      let b ← read? rs ty p q
      return Catalog.Keyed.worker b.cmp.cert.declared (result b)
end Decision.Key

end ViveProofs.Libraries.Authored
