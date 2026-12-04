-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Linked.Transfer

/-! Each reserved transfer calls the selected pop and opposite-end
    push. Both succeed, so execution returns directly after the
    transfer with no need to restore the source slot. -/
namespace Vive.Core.Reference.Library.Collection

namespace Linked
namespace Transfer
open Machine
abbrev Pop (p : Checked) (b : Bool) := Adapter.Implementation (Removal.spec (.pop false b)) p
abbrev Push (p : Checked) (b : Bool) := Adapter.Implementation (Placement.spec (.push b)) p
def direction (b : Bool) := if b then 4 else 1
def target (b : Bool) := if b then 5 else 2
def fail (b : Bool) := if b then 6 else 3
def code (f g : Bool → String) : List Instr :=
  [.step (.cmp .eq (.reg 2) (.lit 0)) 1 4,
   .step (.call (f false) [] [0,3] []) 2 8,.step (.call (g true) [] [1,3] []) 7 3,
   .step (.call (g false) [] [0,3] []) 8 3,.step (.call (f true) [] [0,3] []) 5 8,
   .step (.call (g false) [] [1,3] []) 7 6,.step (.call (g true) [] [0,3] []) 8 6,
   .ret true,.ret false]
structure Once (p : Checked) (q : CheckedProc) where
  pop : (b : Bool) → Worker p (Pop p b)
  push : (b : Bool) → Worker p (Push p b)
  body : Body q (code (fun b => (pop b).name) (fun b => (push b).name)) 1
private def all {α : Bool → Type} (f : (b : Bool) → Option (α b)) : Option ((b : Bool) → α b) := do
  let front ← f false
  let back ← f true
  return fun | false => front | true => back
def once? [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (Once p q) := do
  let pop ← all fun b => Worker.find? p q (direction b) (Removal.certify? (.pop false b) p)
  let push ← all fun b => Worker.find? p q (target (!b)) (Placement.certify? (.push b) p)
  let ops := code (fun b => (pop b).name) (fun b => (push b).name)
  return ⟨pop,push,(←body? q ops 1).down⟩

namespace Once
variable (c : Once p q) (b : Bool)
def pCost (c : Once p q) (b) := (c.pop b).cert.cost.fixed
def qCost (c : Once p q) (b) := (c.push (!b)).cert.cost.fixed
def path (c : Once p q) (b) := c.pCost b + 1 + (c.qCost b + 1 + 1)
def cost (c : Once p q) := max (c.path true) (c.path false)+1
private theorem popSite : q.code[direction b]?=some (.step (.call (c.pop b).name [] [0,3] []) (target b) 8) := by
  cases b <;> exact c.body.site _
private theorem pushSite : q.code[target b]?=some (.step (.call (c.push (!b)).name [] [1,3] []) 7 (fail b)) := by
  cases b <;> exact c.body.site _
variable {x : Pair} {n : Nat} (fit : x.fits (n+1))
private def two (v u : Option Value) := #[v,u]
include fit in
private theorem taken :
    Returns p x.src.policy (c.pCost b) (Machine.frame (c.pop b).proc (two (src x) none)) x.src.mem true
      (two (src (x.move b)) (some (x.item b))) x.src.mem := by
  have h := (c.pop b).cert.executes x.src.full
  change (Removal.spec (.pop false b) x.src.full).runs p (c.pop b).proc (c.pCost b) at h
  rw [Command.take] at h
  simp only [Command.spec,Command.allowed,Pair.occupied fit,Option.isSome_some,Command.perform] at h
  exact h
include fit in
private theorem given :
    Returns p x.src.policy (c.qCost b) (Machine.frame (c.push (!b)).proc (two (dst x) (some (x.item b)))) x.src.mem true
      (two (dst (x.move b)) none) x.src.mem := by
  let v := x.item b
  have h := (c.push (!b)).cert.executes (x.dst.add v)
  change (Placement.spec (.push (!b)) (x.dst.add v)).runs p (c.push (!b)).proc (c.qCost b) at h
  rw [Command.add] at h
  have stable := (x.dst.fits_ (Pair.room fit) (!b) v).2
  simp only [Command.spec,Command.allowed,Pair.admits fit,↓reduceIte,Command.perform,stable,x.memory,x.policy] at h
  exact h

private def f (x : Pair) (b : Bool) := #[src x,dst x,word (bit b),none]
private def mid (x : Pair) (b : Bool) := #[src (x.move b),dst x,word (bit b),some (x.item b)]
private theorem decide_ (x : Pair) (b : Bool) :
    runOp x.src.policy (f x b) x.src.mem (.cmp .eq (.reg 2) (.lit 0))=.ok ⟨!b,f x b,x.src.mem⟩ := by cases b <;> rfl
include fit in
private theorem place :
    Returns p x.src.policy (c.qCost b+1+1) ⟨q,target b,mid x b⟩ x.src.mem true (one (x.move b) b) x.src.mem := by
  let out := f (x.move b) b
  have end_ : Returns p x.src.policy 1 ⟨q,7,out⟩ x.src.mem true (one (x.move b) b) x.src.mem :=
    ⟨out,ret (c.body.site 7),rfl⟩
  exact (c.push (!b)).call (c.pushSite b) rfl (c.given b fit) (by simp [two]) rfl end_
include fit in
private theorem retrieve :
    Returns p x.src.policy (c.path b) ⟨q,direction b,f x b⟩ x.src.mem true (one (x.move b) b) x.src.mem :=
  (c.pop b).call (c.popSite b) rfl (c.taken b fit) (by simp [two]) rfl (c.place b fit)
include fit in
theorem moves :
    Returns p x.src.policy c.cost (Machine.frame q (one x b)) x.src.mem true (one (x.move b) b) x.src.mem := by
  have eq := Library.step (p:=p) (n:=c.path b) (c.body.site 0) (decide_ x b)
  have pc : (if !b then 1 else 4)=direction b := by cases b <;> rfl
  rw [pc] at eq
  have ok := (c.retrieve b fit).before eq
  rw [Machine.frame,entry_vacant_locals c.body.vacant]
  exact ok.extend (by cases b <;> unfold cost <;> omega)
end Once
end Transfer
end Linked

end Vive.Core.Reference.Library.Collection
