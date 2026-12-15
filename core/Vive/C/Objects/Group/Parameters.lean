-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Objects.Group.Bindings

namespace Vive.C.Objects.Group
open Views.Call (Operand)
open Machine (Vars Slots index)
abbrev Unbound (vs : Vars) (site : Invocation) (p : Scalar.Place) :=
  ∀ arg ∈ site.args, (parent arg).pointer = true → index vs (parent arg).place ≠ index vs p

variable {vs formals : Vars} {s t : Slots} {rs : List Route} {site : Invocation} {j : Nat}

private theorem found (args : List Operand) (vars : Vars)
    (placed : (args.zip vars).mapM (fun (a,v) => bindActual vs a v) = some rs) (used : r ∈ rs) :
    ∃ a ∈ args, (r.pointer → (parent a).pointer) ∧ index vs (parent a).place = some r.slot := by
  induction args generalizing rs vars with
  | nil => cases Option.some.inj placed; cases used
  | cons a xs ih =>
    cases vars with
    | nil => cases Option.some.inj placed; cases used
    | cons v vs' =>
      rw [List.zip_cons_cons,List.mapM_cons] at placed
      obtain ⟨u,one,rest⟩ := Option.bind_eq_some.mp placed
      obtain ⟨tail,other,done⟩ := Option.bind_eq_some.mp rest
      cases Option.some.inj done
      rcases List.mem_cons.mp used with rfl|more
      · exact ⟨a,List.mem_cons_self,fun h => (Bool.and_eq_true_iff.mp ((bound one).1.trans h)).1,(bound one).2⟩
      · obtain ⟨y,mem,hit⟩ := ih vs' other more
        exact ⟨y,List.mem_cons_of_mem _ mem,hit⟩

private theorem routed (made : routes vs formals site = some rs) (used : r ∈ rs) :
    ∃ a ∈ site.args, (r.pointer → (parent a).pointer) ∧ index vs (parent a).place = some r.slot := by
  obtain ⟨_,_,body⟩ := Option.bind_eq_some.mp made
  obtain ⟨_,map_,tail⟩ := Option.bind_eq_some.mp body
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some.mp tail
  cases Option.some.inj ok
  exact found site.args formals map_ used

theorem separate (made : routes vs formals site = some rs) (ok : Unbound vs site p) :
    Machine.get vs (restore s t rs) p = Machine.get vs s p := by
  cases pos : index vs p with
  | none => simp [Machine.get,pos]
  | some i =>
    have h : rs.zipIdx.find? (fun (r,_) => r.slot == i && r.pointer) = none := by
      apply List.find?_eq_none.mpr
      rintro ⟨r,j⟩ inside found
      have used : r ∈ rs := by rw [(List.mem_zipIdx inside).2.2]; exact List.getElem_mem _
      obtain ⟨a,mem,ptr,at_⟩ := routed made used
      obtain ⟨rfl,on⟩ := (by simpa using found : r.slot = i ∧ r.pointer = true)
      exact ok a mem (ptr on) (at_.trans pos.symm)
    simp only [Machine.get,pos,Option.bind_some,restore,Array.getElem?_ofFn]
    by_cases bound : i < s.size
    · simp [bound,h]
    · simp [bound,Array.getElem?_eq_none_iff.mpr (by omega : s.size ≤ i)]


private theorem select {xs : List α} {j : Nat} {f : α → Option β} (sent : xs.mapM f = some ys) (at_ : xs[j]? = some x) :
    ∃ y, ys[j]? = some y ∧ f x = some y := by
  induction xs generalizing ys j with
  | nil => cases at_
  | cons a xs ih =>
    rw [List.mapM_cons] at sent
    obtain ⟨u,one,rest⟩ := Option.bind_eq_some.mp sent
    obtain ⟨tail,more,done⟩ := Option.bind_eq_some.mp rest
    cases Option.some.inj done
    cases j with
    | zero => cases Option.some.inj at_; exact ⟨u,rfl,one⟩
    | succ n => exact ih (ys := tail) (j := n) more at_

private theorem routeAt (made : routes vs formals site = some rs) (at_ : site.args[j]? = some a) :
    ∃ v r, rs[j]? = some r ∧ bindActual vs a v = some r := by
  obtain ⟨_,same,body⟩ := Option.bind_eq_some.mp made
  simp only [guard] at same
  split at same <;> try contradiction
  rename_i sizes
  have len : site.args.length = formals.length := eq_of_beq sizes
  obtain ⟨_,map_,tail⟩ := Option.bind_eq_some.mp body
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some.mp tail
  cases Option.some.inj ok
  obtain ⟨hi,actual⟩ := List.getElem?_eq_some_iff.mp at_
  have there : j < formals.length := len ▸ hi
  have pos : j < (site.args.zip formals).length := by simpa [len] using there
  have hit : (site.args.zip formals)[j]? = some (a,formals[j]) := by rw [getElem?_pos (site.args.zip formals) j pos,List.getElem_zip,actual]
  obtain ⟨r,idx,made_⟩ := select map_ hit
  exact ⟨_,r,idx,made_⟩

/-- The actual read-only parameter enters the child at the same
    index with exactly the parent's allocation, start, and count.
    It receives no writeback route to that parent. -/
theorem borrowed (made : routes vs formals site = some rs) (sent : gather vs s rs = some args)
    (at_ : site.args[j]? = some (.borrow pointer p)) (view : Machine.get vs s p = some (.descriptor d)) :
    (Machine.inherit args)[j]? = some (some (.descriptor d)) ∧
      ∃ r, rs[j]? = some r ∧ index vs p = some r.slot ∧ r.pointer = false := by
  obtain ⟨v,r,idx,route⟩ := routeAt made at_
  obtain ⟨value,ptr⟩ := reborrow route view
  obtain ⟨els,transferred,rfl⟩ := Option.map_eq_some'.mp sent
  obtain ⟨_,slot,copy⟩ := select transferred idx
  cases Option.some.inj (value.symm.trans copy)
  refine ⟨?_,r,idx,(bound route).2,ptr⟩
  simp [Machine.inherit,slot,Machine.lift,Machine.rebase]

/-- Read the descriptor delivered to a child from a parsed window
    literal. Its bytes share the parent's allocation. The formal's
    descriptor cell is a temporary with its own address. -/
theorem delivered (made : routes vs formals site = some rs) (sent : gather vs s rs = some args)
    (at_ : site.args[j]? = some (.child pointer edit w))
    (view : Machine.descriptor vs s w.parent = some d)
    (first : (Machine.env vs s (fun _ => 0)).word w.start = some i)
    (count : (Machine.env vs s (fun _ => 0)).word w.count = some n) :
    (Machine.inherit args)[j]? = some (some (.descriptor (childView d i n w.stride))) ∧
      ∃ r, rs[j]? = some r ∧ index vs w.parent = some r.slot ∧ r.pointer = false := by
  obtain ⟨v,r,idx,route⟩ := routeAt made at_
  obtain ⟨els,transferred,rfl⟩ := Option.map_eq_some'.mp sent
  obtain ⟨_,slot,copy⟩ := select transferred idx
  have passed : r.pass vs s = some (some (.descriptor (childView d i n w.stride))) := by
    simp [Route.pass,boundWindow route,child,view,first,count]
  cases Option.some.inj (passed.symm.trans copy)
  refine ⟨?_,r,idx,(bound route).2,(bound route).1.symm⟩
  simp [Machine.inherit,slot,Machine.lift,Machine.rebase]

end Vive.C.Objects.Group
