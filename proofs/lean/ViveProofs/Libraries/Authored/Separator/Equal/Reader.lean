-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Separator.Equal.Loop

/-! The public key-based operation returns the same next
    interval as the corresponding sequence of predicate
    replies based on declared structural equality. -/
namespace ViveProofs.Libraries.Authored
open Vive.Core

namespace Splitting.Equal
open Reference Reference.Library
open Collection.Separator

structure Request (k : Plan) where
  bounds : Bounds
  needle : Value
  ready : k.Ready needle
  valid : ∀ i,bounds.inside i → k.Ready (bounds.source.element i)
namespace Request
variable {k} (r : Request k) (other : Bool)
abbrev mem := r.bounds.source.mem
abbrev policy := r.bounds.source.policy
def ctx : Context := ⟨r.needle,other⟩
def turn_ (v : r.bounds.active) := turn r.bounds ((r.ctx other).pred k) other v
def current := (r.ctx other).input r.bounds
def next := if v : r.bounds.active then (r.ctx other).out (r.turn_ other v) else r.current other
def fields (it : Value) (dst : Option Value) := #[some (view r.bounds),some it,some (Value.reference r.needle),dst]
def args := r.fields r.bounds.role none
def out := if v : r.bounds.active then
  let s := r.turn_ other v
  r.fields s.out.role s.piece.descriptor
  else r.args
def ok := decide r.bounds.active
def contract (other : Bool) (k : Plan) (r : Request k) : Adapter.Call :=
  ⟨r.args,r.mem,r.policy,0,r.ok,r.out other,r.mem⟩
def model (other : Bool) (k : Plan) (r : Request k) := Requirement.ofCall (contract other k r)
end Request
variable (g : Reader rs ty p q) (r : Request g.key) (other : Bool)
theorem executed : ∃ n,Returns p r.policy n (Machine.frame q (r.current other)) r.mem r.ok (r.next other) r.mem := by
  have frame : Machine.frame q (r.current other)=⟨q,0,(r.ctx other).start r.bounds⟩ := by
    rw [Machine.frame,entry_vacant_locals g.body.vacant];rfl
  rw [frame];unfold Request.ok Request.next
  by_cases v : r.bounds.active
  · rw [decide_eq_true v,dif_pos v]
    exact started (ctx:=r.ctx other) g r.bounds v ⟨r.ready,r.valid⟩
  · rw [decide_eq_false v,dif_neg v]
    exact declined g v

def wrap (o : Bool) (name : String) : List Instr := [
  .step (.set 4 (.lit (flag o).toUInt64)) 1 1,.step (.call name [] [0,1,2,4,3] []) 2 3,.ret true,.ret false]
abbrev Worker (rs ty p) := Library.Worker p (Reader rs ty p)
def pass := [0,1,2,4,3]
variable (w : Worker rs ty p) (c : Body q (wrap other w.name) 1) (s : Request w.cert.key)
def slots (other : Bool) (args : Slots) := args.push (bit other)
private theorem received : (s.next other).size=5 := by
  unfold Request.next;split <;> rfl
private theorem restore :
    restoreArgs (moveArgs (slots other s.args) pass) pass (s.next other)=slots other (s.out other) := by
  unfold Request.next Request.out
  split
  · rename_i v
    have e : (s.turn_ other v).bounds=s.bounds := issued
    simp [pass,restoreArgs,moveArgs,slots,Request.args,Request.fields,Context.args,Context.out,e,
      Array.set!_eq_setIfInBounds,Request.ctx,Context.key]
  · simp [pass,restoreArgs,moveArgs,slots,Request.args,Request.fields,Context.args,Context.input,Request.current,
      Array.set!_eq_setIfInBounds,Request.ctx,Context.key]
theorem result (other : Bool) (w : Worker rs ty p) (c : Body q (wrap other w.name) 1) (s : Request w.cert.key) :
    (Request.model other _ s).run p q := by
  apply (Requirement.exact _).mpr
  obtain ⟨_,run⟩ := executed w.cert s other
  let out := s.out other
  let before := slots other s.args
  let after := slots other out
  have transfer : (pass.map fun i=>before[i]!).toArray=s.current other := rfl
  have ret_ : Returns p s.policy 1 ⟨q,if s.ok then 2 else 3,after⟩ s.mem s.ok out s.mem := by
    have pref : Prefix out after := by simp [Prefix,after,slots]
    cases s.ok
    · exact ⟨_,ret (c.site 3),pref⟩
    · exact ⟨_,ret (c.site 2),pref⟩
  have enough : pass.length≤(s.next other).size := by rw [received];exact Nat.le_refl _
  have body := w.call (c.site 1) transfer run enough (restore other w s) ret_
  have init : runOp s.policy (s.args++Array.replicate 1 none) s.mem (.set 4 (.lit (flag other).toUInt64))=.ok ⟨true,before,s.mem⟩ := rfl
  change ∃ n,Returns _ _ n (Machine.frame q s.args) _ _ _ _
  rw [Machine.frame,entry_vacant_locals c.vacant]
  exact ⟨_,body.before (step (c.site 0) init)⟩
def rule (rs : List Record) (ty : Ty) (other : Bool) :=
  Catalog.Keyed.make (rs:=rs) (ty:=ty) "Splitting.Equal.Request.contract"
    "a valid split role, a needle and ready resident keys in the surviving interval"
    "returns the next part obtained by using declared key equality for the delimiter"
    "an exhausted budget retains the iterator" "retains the source and needle, advances the iterator and loans the part on success"
    (Request.model other) fun p q=>do
      let w ← Library.Worker.find? p q 1 (read? rs ty p)
      let b ← body? q (wrap other w.name) 1
      return Catalog.Keyed.worker w.cert.equal.cert.declared (result other w b.down)
end Splitting.Equal

end ViveProofs.Libraries.Authored
