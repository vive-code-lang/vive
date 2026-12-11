-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Reader
import ViveProofs.Libraries.Resident.Cached.Header

namespace ViveProofs.Libraries.Resident.Cached

open Vive.Core Reference Library IndexedSort

namespace Forward

def name := "slice_sort_by_cached_word_key"

def code (worker : String) : List Instr :=
  [.step (.call worker [] [0,1,2,3] []) 1 2,.ret true,.ret false]

structure Layout (rs : List Record) (p : Checked) (q : CheckedProc) where
  target_ : Target p
  child : Header rs p target_.proc false
  body : Body q (code target_.name) 0
  requested : child.key = .word
  selected : child.impl.compute.kind = .word
  signature : q.decl.args.map (·.ty) = [.buf child.item,.word,.word,.ref child.policy]

def read (rs : List Record) (p : Checked) (q : CheckedProc) : Option (Layout rs p q) := do
  let t ← target p q 0
  let wrapping ← body? q (code t.name) 0
  let x ← inspect rs p t.proc false
  if ok : x.key = .word ∧ x.impl.compute.kind = .word ∧ q.decl.args.map (·.ty) = [.buf x.item,.word,.word,.ref x.policy] then
    return ⟨t,x,wrapping.down,ok.1,ok.2.1,ok.2.2⟩
  none

def reader : Reader := ⟨name,Layout,read⟩

theorem correct (g : Layout rs p q) (w : Window) (proj : KeySpec) (good : Sound proj g.child.projection)
    (valid : w.Valid w.initial) (project : Project.Instance p g.child.impl.collect.method_.proc pol w proj) :
    ∃ fuel ok ys after, Returns p pol fuel (Machine.frame q (w.childArgs w.initial)) m ok (w.childArgs ys) after ∧
      Outcome w (g.child.hooks proj (fun _ _ _ _ => False) good) false pol m ok ys after := by
  let settle : SettleSpec := fun _ _ _ _ => False
  have dispose : g.child.impl.cleanup.resolves w.policy pol (g.child.hooks proj settle good) := by
    cases g.child.impl.cleanup; trivial
  obtain ⟨_,ok,ys,after,ran,post⟩ := g.child.correct (m:=m) w proj settle good valid project dispose
  have out : Produces p pol (Machine.frame q (w.childArgs w.initial)) m
      (Worker.result w (g.child.hooks proj settle good) false pol m) := by
    refine Produces.start g.body (n:=4) (s:=w.child w.initial Bank.empty) ?_ rfl
    refine At.call g.target_ (g.body.site 0) (·.set 0 (w.root ys)) ran rfl (by exact Nat.le_refl 4) (restore_set (by simp) rfl) ?_
    cases ok with
    | true => exact At.finish (g.body.site 1) (w.childArgs ys) rfl ⟨_,rfl,post⟩
    | false => exact At.finish (g.body.site 2) (w.childArgs ys) rfl ⟨_,rfl,post⟩
  obtain ⟨fuel,result,_,t,proof,arr,rfl,complete⟩ := out
  exact ⟨fuel,result,arr,t,proof,complete⟩

end Forward

end ViveProofs.Libraries.Resident.Cached
