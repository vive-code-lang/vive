-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Cost.KeyRequests.Recipes

/-! The iterative compiler and the recursive structural specification produce the same ordered worker list on exactly the same successful inputs. Earlier dependency errors precede the first source error. -/
namespace ViveProofs.Cost.KeyRequests

open Vive.Core KeyLower KeyLower.Requests Result

open Vive.Analysis.Postorder

/-- Left-to-right source expansion. Reuse an emitted key, or recursively
    emit its direct subroutines and append the key before continuing.
    Dependencies are determined by the structural recipe. -/
inductive Emit (rs : List Record) : List Key → List Key → List Key → Prop
  | finish : Emit rs [] prior prior
  | reuse (known : x ∈ prior) (tail : Emit rs xs prior out) : Emit rs (x::xs) prior out
  | fresh (new_ : x ∉ prior) (rule : Recipe rs x children)
      (inner : Emit rs children prior mid) (tail : Emit rs xs (mid++[x]) out) : Emit rs (x::xs) prior out

private theorem emitted (v : Visit (dependencies rs) path todo done c out d) (clear : d = false) :
    c = false ∧ Emit rs todo done out := by
  induction v with
  | finish => exact ⟨clear,.finish⟩
  | reuse known _ ih => exact ⟨(ih clear).1,.reuse known (ih clear).2⟩
  | cycle _ _ _ ih => cases (ih clear).1
  | expand fresh _ read _ _ sub tail =>
    obtain ⟨unmarked,later⟩ := tail clear
    obtain ⟨before,first⟩ := sub unmarked
    exact ⟨before,.fresh fresh (recipe read) first later⟩

def Accessible (rs : List Record) := Acc (fun child parent => Edge (dependencies rs) parent child)

private def Safe (rs : List Record) (xs : List Key) := ∀ x ∈ xs, Accessible rs x

private theorem Emit.safe (proof_ : Emit rs todo done out) (prior : Safe rs done) : Safe rs todo ∧ Safe rs out := by
  induction proof_ with
  | finish => exact ⟨by simp [Safe],prior⟩
  | reuse known _ ih =>
    obtain ⟨rest,all⟩ := ih prior
    exact ⟨List.forall_mem_cons.mpr ⟨prior _ known,rest⟩,all⟩
  | @fresh prior_ x children mid rest out fresh rule _ _ ih tail =>
    obtain ⟨children_,inside⟩ := ih prior
    have node : Accessible rs x := .intro _ (by
      rintro y ⟨cs,read,mem⟩
      cases Except.ok.inj (rule.lookup.symm.trans read)
      exact children_ y mem)
    obtain ⟨rest_,all⟩ := tail (List.forall_mem_append.mpr ⟨inside,List.forall_mem_singleton.mpr node⟩)
    exact ⟨List.forall_mem_cons.mpr ⟨node,rest_⟩,all⟩

private theorem unequal {r : α → α → Prop} (acc : Acc r x) (back : r x x) : False := by
  induction acc with | intro x _ ih => exact ih x back back

theorem Accessible.acyclic (a : Accessible rs x) (back : Path (dependencies rs) x x) : False := by
  have reachable : Acc (fun y x => Path (dependencies rs) x y) x := by
    clear back
    induction a with
    | intro x _ ih =>
      refine .intro _ ?_
      intro y h
      induction h with
      | edge e => exact ih _ e
      | step _ e h => exact h.inv (.edge e)
  exact unequal reachable back

private theorem Emit.visit (e : Emit rs todo done out) (accessible : Safe rs todo)
    (ancestor : ∀ x ∈ path, ∀ y ∈ todo, Path (dependencies rs) x y) :
    Visit (dependencies rs) path todo done false out false := by
  induction e generalizing path with
  | finish => exact .finish
  | reuse seen _ ih =>
    exact .reuse seen (ih (List.forall_mem_cons.mp accessible).2 (fun x hx => (List.forall_mem_cons.mp (ancestor x hx)).2))
  | fresh new_ shape _ _ sub rest =>
    obtain ⟨here,next_⟩ := List.forall_mem_cons.mp accessible
    refine .expand new_ (fun m=>here.acyclic (ancestor _ m _ List.mem_cons_self)) shape.lookup
      (sub (fun _ h=>here.inv ⟨_,shape.lookup,h⟩) ?_) (rest next_ (fun x hx => (List.forall_mem_cons.mp (ancestor x hx)).2))
    intro x hx y hy
    rcases List.mem_cons.mp hx with rfl | old
    · exact .edge ⟨_,shape.lookup,hy⟩
    exact .step (ancestor x old _ List.mem_cons_self) ⟨_,shape.lookup,hy⟩

/-- Successful emission has precisely the order of recursive structural
    expansion, including repeated dependencies and overlapping subtrees. -/
theorem expansion_iff : ofRoots inputs (dependencies rs) = .ok (out,false) ↔ Emit rs inputs [] out := by
  rw [ofRoots_iff]
  exact ⟨fun v => (emitted v rfl).2,fun t => t.visit (t.safe (by simp [Safe])).1 (by simp)⟩

def result (error? : Option String) : Result (List Key × Bool) → Result (List Key)
  | .error e => .error e
  | .ok (_,true) => .error "cyclic structural key dependency"
  | .ok (xs,false) => match error? with
    | none => .ok xs
    | some err => .error err

theorem resolve_eq (rs : List Record) (r : Roots) :
    resolve rs r = result r.error? (ofRoots r.keys.reverse (dependencies rs)) := by
  unfold resolve
  by_cases empty : r.keys = []
  · have h : ofRoots [] (dependencies rs) = .ok ([],false) := ofRoots_iff.mpr .finish
    simp only [empty,List.reverse_nil,List.isEmpty_nil,if_true,bind_pure,h,result,finish]
    cases r.error? <;> rfl
  have non_ : r.keys.isEmpty = false := by simpa using empty
  simp only [non_,Bool.false_eq_true,if_false]
  cases ofRoots r.keys.reverse (dependencies rs)
  · rfl
  rename_i pair
  obtain ⟨_,flag⟩ := pair
  cases flag <;> cases h : r.error? <;> simp [h,result,finish,bind,Except.bind,throw,throwThe,pure,Except.pure]

theorem issued_iff : requests p all = .ok xs ↔ (gather p all []).error? = none ∧
    ofRoots (roots p all) (dependencies p.records) = .ok (xs,false) := by
  rw [requests,resolve_eq]
  change result _ (ofRoots (roots p all) _) = _ ↔ _
  cases ofRoots (roots p all) (dependencies p.records)
  · simp [result]
  rename_i pair
  obtain ⟨ys,flag⟩ := pair
  cases flag <;> cases (gather p all []).error? <;> simp [result]

def Specification (p : Checked) (all : List ProcInstance) (out : List Key) :=
  ∃ inputs, all.flatMap (events p) = inputs.map Except.ok ∧ Emit p.records inputs [] out

theorem requests_iff : requests p all = .ok out ↔ Specification p all out := by
  rw [issued_iff,expansion_iff]
  have src := gathered p all
  constructor
  · rintro ⟨h,v⟩
    rw [h] at src
    exact ⟨_,src,v⟩
  rintro ⟨xs,source,go⟩
  obtain ⟨no_,rfl⟩ := src.same source
  exact ⟨no_,go⟩

end ViveProofs.Cost.KeyRequests
