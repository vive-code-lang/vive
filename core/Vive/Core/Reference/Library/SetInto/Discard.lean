-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.SetInto.Reader
import Vive.Core.Reference.Library.Call
import Vive.Core.Reference.Library.Sparse.Release

/-! Explicit discard transfers each unread resident before releasing
    the backing. A drain releases its directory last. -/
namespace Vive.Core.Reference.Library.SetInto.Discard
open Adapter Machine

def work (x : Request) := x.len+x.rest.length
def next (x : Request) := {x.advance with mem:=Reference.release x.item x.mem}
def final (x : Request) := ({x with mem:=Sparse.dispose x.rest x.mem} : Request).release
def spec (wrapped : Bool) (x : Request) : Call :=
  ⟨#[some (if wrapped then x.drain else x.token)],x.mem,x.policy,work x,true,#[none],
    if wrapped then Reference.release x.dir (final x) else final x⟩

private theorem same (x : Request) (h : x.live) : final (next x)=final x := by
  have disposes : Sparse.dispose (next x).rest (next x).mem=Sparse.dispose x.rest x.mem := by
    unfold Sparse.dispose;rw [x.suffix h];rfl
  have width : (next x).past+(next x).rest.length=x.past+x.rest.length := by
    have n : x.hit.1≤x.rest.length := SetScan.bounded x.rest
    simp only [next,Request.advance,List.length_drop];omega
  simp only [final,Request.release,disposes,width]

private def code (take : String) : List Instr :=
  [.step (.call take [] [0,1] []) 1 3,.step (.drop 1) 2 2,.jump 0,
   .step (.drop 0) 4 4,.ret true]

structure Certificate (p : Checked) (q : CheckedProc) where
  take : Worker p (Implementation (SetInto.spec .next) p)
  body : Body q (code take.name) 1

def Certificate.cost (c : Certificate p q) : Cost :=
  let t := c.take.cert.cost
  ⟨t.fixed+3,max (t.fixed+3) t.rate⟩

private theorem pays (c : Certificate p q) (x : Request) (h : x.live) :
    c.take.cert.cost.bound x.units+3+c.cost.bound (work (next x)) ≤ c.cost.bound (work x) := by
  have l := x.step h
  have n : x.hit.1≤x.rest.length := SetScan.bounded x.rest
  have eq : work x = (work (next x)+x.units)+1 := by
    change x.len+x.rest.length=(x.advance.len+(x.rest.drop x.hit.1).length+x.units)+1
    simp only [List.length_drop,Request.units,h,↓reduceIte];omega
  have base : c.take.cert.cost.fixed+3≤c.cost.rate := Nat.le_max_left ..
  have slope := Nat.mul_le_mul_right x.units (show c.take.cert.cost.rate≤c.cost.rate from Nat.le_max_right ..)
  rw [eq];simp only [Cost.bound,Nat.mul_succ,Nat.mul_add];omega

private def slots (x : Request) : Slots := #[some x.token,none]
private theorem loop (c : Certificate p q) (x : Request) :
    Returns p x.policy (c.cost.bound (work x)) ⟨q,0,slots x⟩ x.mem true #[none] (final x) := by
  have take := c.take.cert.executes x
  unfold Call.runs SetInto.spec at take
  cases e : x.live
  · have nil : Sparse.items x.rest=[] := List.eq_nil_of_length_eq_zero (x.vacant e)
    have fin : final x=x.release := by simp [final,Sparse.dispose,nil]
    rw [fin]
    have row : x.row=Sparse.blank (x.past+x.rest.length) := Sparse.done (x.vacant e) x.past
    have free : runOp x.policy (slots x) x.mem (.drop 0)=.ok ⟨true,#[none,none],x.release⟩ := by
      change Except.ok (Effect.mk true #[none,none] (Reference.release x.token x.mem))=_
      rw [Request.token,row,Sparse.releaseCursor];rfl
    have released : Returns p x.policy 2 ⟨q,3,slots x⟩ x.mem true #[none] x.release :=
      ⟨_,(step (c.body.site 3) free).trans (ret (c.body.site 4)),rfl⟩
    simp only [e,Request.units,Cost.bound,Bool.false_eq_true,↓reduceIte,Nat.mul_zero,Nat.add_zero] at take
    exact (c.take.call (s:=slots x) (c.body.site 0) rfl take (Nat.le_refl _) rfl released).extend
      (by simp only [Certificate.cost,Cost.bound];omega)
  · let y := next x
    have rest := loop c y
    have s : final y=final x := same x e
    rw [s] at rest
    let seen := #[some x.advance.token,some x.item]
    let n := c.cost.bound (work y)
    have path : run p x.policy q x.mem (n+2) 1 seen=run p x.policy q y.mem n 0 (slots y) := calc
      _ = run p x.policy q y.mem (n+1) 2 (slots y) := step (ok:=true) (c.body.site 1) rfl
      _ = _ := jump (c.body.site 2)
    simp only [e,↓reduceIte] at take
    have taken := c.take.call (s:=slots x) (c.body.site 0) rfl take (Nat.le_refl _) rfl (rest.before path)
    apply taken.extend
    have b := pays c x e
    change c.take.cert.cost.bound x.units+1+(c.cost.bound (work (next x))+2)≤_
    omega
termination_by x.len
decreasing_by change x.advance.len<x.len;have := x.step e;omega

private def check? [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (Implementation (spec false) p q) := do
  let take ← Worker.find? p q 0 (SetInto.certify? .next p)
  let c : Certificate p q := ⟨take,(← body? q (code take.name) 1).down⟩
  return ⟨c.cost,fun x => by
    unfold Call.runs
    rw [Machine.frame,entry_vacant_locals c.body.vacant]
    exact loop c x⟩

private def env (x : Request) : Env Bool Bool where
  scalar initial := if initial then x.initial else x.mask
  object dir := if dir then x.dir else x.token
  memory
    | 0 => x.mem | 1 => final x | _ => Reference.release x.dir (final x)
  policy := x.policy
  units := work x
private abbrev world := World.structured env
private def args (wrapped : Bool) : Structured Bool Bool :=
  if wrapped then #[.object (.tuple [.atom false,.atom true,.word (.ref false),.word (.ref true)])]
  else #[.object (.atom false)]
private def calls [DecidableEq Instr] (p : Checked) : Summarize world p := fun q f m => do
  if h : f=args false ∧ m=0 then
    let c ← check? p q
    return ⟨true,#[.vacant],1,c.cost,false,fun x => by rw [h.1,h.2];exact c.executes x,by intro h;contradiction⟩
  none

private def primitive (op : Op) (f : Structured Bool Bool) (m : Nat) : Option (Adapter.Effect world op f m) := match op with
  | .drop j =>
    if h : f.object? j=some (.atom true) ∧ m=1 then
      some ⟨true,f.set! j .vacant,2,fun x => by
        have src : liveAt ((world x).slots f) j=.ok x.dir := (world x).held h.1
        simp only [runOp,src,Env.put,h.2,bind,Except.bind,pure,Except.pure];rfl⟩
    else none
  | op => structured? env op f m

def certify? [DecidableEq Instr] (wrapped : Bool) (p : Checked) (q : CheckedProc) :
    Option (Implementation (spec wrapped) p q) := do
  let reader : Reader world p := {worker:=calls p,primitive:=primitive}
  let c ← reader.check q (args wrapped) #[.vacant] true (final:=if wrapped then 2 else 1)
  return ⟨c.cost,fun x => by cases wrapped <;> exact c.executes x⟩

end Vive.Core.Reference.Library.SetInto.Discard
