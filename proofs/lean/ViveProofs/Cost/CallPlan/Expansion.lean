-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Cost.CallPlan.Paths

/-! A finite expansion tree counts one frame per occurrence. Postorder
    computes its size up to the inline threshold. -/
namespace ViveProofs.Cost.CallPlan

open Vive.Surface.CallPlan Vive.Surface.CallPlan.Traversal

mutual
  /-- A finite expansion has one frame here, plus one expansion for
      every internal call occurrence, including repeated callees. -/
  inductive Expansion (g : Calls) : String → Nat → Prop where
    | body (parts : Expansions g (children g name) k) : Expansion g name (k+1)

  inductive Expansions (g : Calls) : List String → Nat → Prop where
    | nil : Expansions g [] 0
    | cons (first : Expansion g x a) (rest : Expansions g xs b) : Expansions g (x::xs) (a+b)
end

theorem Expansion.positive (e : Expansion g x n) : 0 < n := by cases e; omega

theorem Expansion.unique (e : Expansion g x n) (f : Expansion g x m) : n = m := by
  induction e using Expansion.rec (motive_2 := fun xs k _ => ∀ {j}, Expansions g xs j → k = j) generalizing m
  case body _ ih => cases f with | body ps => rw [ih ps]
  case nil _ eq => cases eq; rfl
  case cons _ _ h rest _ eq =>
    cases eq with | cons a b => rw [h a,rest b]

theorem Expansions.member (e : Expansions g xs n) (part : y ∈ xs) : ∃ k, Expansion g y k ∧ k ≤ n := by
  induction xs generalizing n with
  | nil => contradiction
  | cons x xs ih =>
    cases e with
    | cons first tail =>
      rcases List.mem_cons.mp part with rfl | rest
      · exact ⟨_,first,by omega⟩
      obtain ⟨k,ok,lt⟩ := ih tail rest
      exact ⟨k,ok,by omega⟩

theorem Expansion.child (e : Expansion g x n) (part : y ∈ children g x) : ∃ k, Expansion g y k ∧ k < n := by
  cases e with
  | body ps =>
    obtain ⟨k,ok,le_⟩ := ps.member part
    exact ⟨k,ok,by omega⟩

theorem Expansion.descend (e : Expansion g x n) (path : Reaches g x y) : ∃ k, Expansion g y k ∧ k ≤ n := by
  induction path with
  | root => exact ⟨_,e,Nat.le_refl _⟩
  | next _ part ih =>
    obtain ⟨_,parent,le_⟩ := ih
    obtain ⟨k,ok,lt⟩ := parent.child part
    exact ⟨k,ok,by omega⟩

theorem Expansion.acyclic (e : Expansion g entry n) : ¬Cyclic g entry := by
  rintro ⟨x,y,path,step,back⟩
  obtain ⟨_,before,_⟩ := e.descend path
  obtain ⟨_,next,lt⟩ := before.child step
  obtain ⟨_,again,le_⟩ := next.descend back
  have := before.unique again
  omega

theorem Expansion.one (e : Expansion g x n) : n = 1 ↔ children g x = [] := by
  constructor
  · intro first
    cases eq : children g x with
    | nil => rfl
    | cons y ys =>
      obtain ⟨k,sub,lt⟩ := e.child (y := y) (by simp [eq])
      have := sub.positive
      omega
  intro empty
  apply e.unique
  apply Expansion.body (k := 0)
  rw [empty]
  exact .nil

inductive Postorder (g : Calls) : List String → Prop where
  | empty : Postorder g []
  | add : Postorder g seen → children g name ⊆ seen → Postorder g (seen ++ [name])

def Estimates (g : Calls) (name : String) (capped : Nat) :=
  ∃ full, Expansion g name full ∧ capped = min cap full

def Reports (g : Calls) (s : Reachability) :=
  Postorder g s.order.toList ∧ ∀ (x : String) k, s.counts[x]? = some k → 0 < k → x ∈ s.order.toList ∧ Estimates g x k

/-- Children after the cursor's position already have complete
    expansions. Their subtotal includes the caller itself. -/
private def Processed (g : Calls) (s : Reachability) (c : Cursor) :=
  ∃ done_ k, children g c.name = waiting g c ++ done_ ∧ done_ ⊆ s.order.toList ∧
    Expansions g done_ k ∧ c.total = min cap (k+1)

private theorem Processed.start (s : Reachability) (g : Calls) (name) : Processed g s (initial g name) :=
  ⟨[],0,by rw [full,List.append_nil]; rfl,by simp,.nil,rfl⟩

private theorem Processed.skip (p : Processed g s c) (skip_ : waiting g c = waiting g (c.advance 0)) : Processed g s (c.advance 0) := by
  obtain ⟨done_,k,eq,inc,body,cap_⟩ := p
  rw [skip_] at eq
  exact ⟨_,_,eq,inc,body,by simp only [Cursor.advance,cap_]; omega⟩

private theorem Processed.add (p : Processed g s c) (more : waiting g c = waiting g (c.advance v) ++ [child c])
    (keep : s.order.toList ⊆ out.order.toList) (known : child c ∈ out.order.toList) (reported : Estimates g (child c) v) :
    Processed g out (c.advance v) := by
  obtain ⟨done_,k,eq,inc,body,orig⟩ := p
  obtain ⟨n,tree,next⟩ := reported
  rw [more,List.append_assoc] at eq
  refine ⟨_,_,eq,?_,.cons tree body,?_⟩
  · exact fun x h => (List.mem_cons.mp h).elim (fun e => e ▸ known) (fun m => keep (inc m))
  · simp only [Cursor.advance,orig,next]; omega

private theorem Reports.start (h : Reports g s) (n : String) : Reports g (mark s n) := by
  refine ⟨h.1,fun x k hit pos => ?_⟩
  by_cases eq : n = x
  · cases eq
    rw [mark,Std.HashMap.getElem?_insert_self] at hit
    have := Option.some.inj hit
    omega
  exact h.2 x k (by simpa [mark,Std.HashMap.getElem?_insert,eq] using hit) pos

private theorem Reports.finish (h : Reports g s) (p : Processed g s c) (stop : c.pos = 0) : Reports g (publish s c) := by
  obtain ⟨done_,k,eq,inc,subs,size⟩ := p
  simp only [waiting,stop,List.take_zero,List.filter_nil,List.nil_append] at eq
  subst done_
  simp only [Reports,publish,Array.push_toList]
  refine ⟨h.1.add inc,fun x v hit pos => ?_⟩
  by_cases same : c.name = x
  · subst x
    rw [Std.HashMap.getElem?_insert_self] at hit
    exact ⟨by simp,k+1,.body subs,(Option.some.inj hit).symm.trans size⟩
  obtain ⟨mem,actual⟩ := h.2 x v (by simpa [Std.HashMap.getElem?_insert,same] using hit) pos
  exact ⟨List.mem_append_left _ mem,actual⟩

private theorem Scan.silent (run : Scan g s c n out) (ok : out.recursive = false) : s.recursive = false :=
  Bool.eq_false_iff.mpr (fun h => Bool.false_ne_true (ok.symm.trans (run.sticky h)))

private theorem Scan.estimates (run : Scan g s c n out) (r : Ready g c) (p : Processed g s c)
    (prior : Reports g s) (clear_ : out.recursive = false) : Reports g out := by
  induction run with
  | done stop => exact prior.finish p stop
  | outside more off _ ih => exact ih (r.advance 0) (p.skip (omitted r more off)) prior clear_
  | active _ _ _ rest _ => have := rest.silent clear_; contradiction
  | cached more here found _ ih =>
    obtain ⟨known,estimated⟩ := prior.2 _ _ found (by omega)
    exact ih (r.advance _) (p.add (selected r more here _) (fun _ => id) known estimated) prior clear_
  | fresh more here _ nested next ih tail =>
    have inside := Ready.start here
    have at_ := ih inside ((initial_eq here) ▸ Processed.start _ _ _) (prior.start _) (next.silent clear_)
    obtain ⟨known,estimated⟩ := at_.2 _ _ nested.owner (nested.bounded inside.total).1
    have next_ := p.add (selected r more here _) (by rw [nested.publications]; exact fun _ => List.mem_append_left _) known estimated
    exact tail (r.advance _) next_ at_ clear_

theorem reports {g : Calls} (acyclic : (analyze g entry).recursive = false) : Reports g (analyze g entry) := by
  obtain ⟨_,⟨run⟩⟩ := scanned g entry
  have base : Reports g {} := ⟨.empty,by simp⟩
  exact run.estimates (Ready.initial g entry) (Processed.start _ _ _) (base.start entry) acyclic

end ViveProofs.Cost.CallPlan
