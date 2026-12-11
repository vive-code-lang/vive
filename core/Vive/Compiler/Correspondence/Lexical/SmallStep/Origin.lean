-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.SmallStep.Prefix

/-! A request reached in the serial interpreter is witnessed by a
    finite path to a prepared invocation. Collapsing the returns
    and counting unfinished authored calls yields its local view. -/
namespace Vive.Compiler.Correspondence.Lexical
namespace SmallStep
namespace Requested
open Core Core.Reference
open Region.Reference (World Local activation actual)
open Region (Walk)
open Region.Reference (step withStack ended depth)
open Vive.Core.Reference.Machine (stacked)
variable {σ : Type} {oracle : Provider.Oracle σ} {watch : Watcher σ}

def current (p : Checked) (policy : RunPolicy) (watch : Watcher σ) : Region.Reference.State σ → Prop
  | (.next f _ m,t) => directAt p policy watch (.next f [] m,t)
  | _ => False

private theorem same (h : ¬ended x) : current p policy watch (withStack ks x) ↔ current p policy watch x := by
  rcases x with ⟨_|_,_⟩ <;> first | rfl | exact (h True.intro).elim

private theorem active (h : current p policy watch x) : ¬ended x := by
  rcases x with ⟨_|_,_⟩ <;> first | contradiction | exact id

private theorem enter_current (h : directAt p policy watch x) : current p policy watch x := by
  rcases x with ⟨_|⟨f,ks,m⟩,t⟩
  · exact h.elim id id
  cases ks
  · exact h
  · exact (h.elim id id).elim

private theorem base_current (h : current p policy watch x) (base : depth x.1 = 0) : directAt p policy watch x := by
  rcases x with ⟨_|⟨f,ks,m⟩,t⟩ <;> try contradiction
  cases ks <;> first | exact h | contradiction

def Possible (p : Checked) (policy : RunPolicy) (oracle : Provider.Oracle σ) (watch : Watcher σ)
    (x : Region.Reference.State σ) :=
  ∃ n y, Walk (step p policy oracle) n x [] y ∧ current p policy watch y

theorem Finds.possible (h : Finds p policy oracle names watch n x) : Possible p policy oracle watch x := by
  induction h with
  | here marked => exact ⟨0,_,.nil,enter_current marked⟩
  | pass first _ ih =>
    obtain ⟨i,path⟩ := first.expanded (fun h => h)
    obtain ⟨j,z,rest,hit⟩ := ih
    exact ⟨i+1+j,z,path.append rest,hit⟩
  | enter site prep found body _ _ ih =>
    obtain ⟨k,go⟩ := descend (policy := policy) (oracle := oracle) site prep found body
    obtain ⟨j,y,rest,hit⟩ := ih
    refine ⟨j+1,withStack [k] y,Walk.cons (left := []) ⟨rfl,go⟩ (Region.Reference.walk_stack rest),?_⟩
    exact (same (active hit)).mpr hit

private theorem resume_depth : depth (stacked [k] (.stop out mem)) = 0 := by cases out <;> rfl

private theorem fold (path : Walk (step p policy oracle) n x events z) (here : current p policy watch z)
    (base : depth x.1 = 0) : ∃ j, Finds p policy oracle names watch j x := by
  induction n using Nat.strongRecOn generalizing x events z with
  | ind n ih =>
    cases path with
    | nil => exact ⟨0,.here (base_current here base)⟩
    | @cons _ _ y _ _ _ s rest =>
      rcases x with ⟨_ | ⟨f,ks,m⟩,a⟩
      · cases s
      have empty_ : ks = [] := List.length_eq_zero_iff.mp base
      subst ks
      rcases y with ⟨y,b⟩
      obtain ⟨rfl,raw⟩ := s
      by_cases low : depth y = 0
      · obtain ⟨k,done⟩ := ih _ (by omega) rest here low
        exact ⟨k,.pass (.direct raw low) done⟩
      have bound := Region.Reference.push_at_most_one raw
      cases y with
      | stop _ _ => exact (low rfl).elim
      | next g ks mid =>
        rcases ks with _ | ⟨k,tail⟩
        · exact (low rfl).elim
        have eq : tail = [] := by simpa [depth] using bound
        subst tail
        rcases split_stack (.next g [] mid,b) [k] rest with ⟨out,remain,w,rfl⟩|⟨_,⟨q,h⟩,_,final,inner,suffix,cost⟩
        · obtain ⟨j,seen⟩ := ih _ (by omega) w ((same remain).mp here) rfl
          obtain ⟨_,_,_,_,_,_,_,_,q,site,prep,hit,body,rfl,rfl,rfl⟩ := descended raw
          exact ⟨price names q+j,.enter site prep hit body (by omega) (by rw [show price names q+j-price names q = j by omega]; exact seen)⟩
        · cases q with
          | next _ _ _ => cases final
          | stop answer out =>
            obtain ⟨l,more⟩ := ih _ (by omega) suffix here resume_depth
            exact ⟨l,.pass (.call raw (Region.Reference.execution inner)) more⟩

theorem Possible.located (base : depth x.1 = 0) :
    Possible p policy oracle watch x ↔ ∃ n, Finds p policy oracle names watch n x :=
  ⟨fun ⟨_,_,w,h⟩ => fold w h base,fun ⟨_,v⟩ => v.possible⟩

end Requested

end SmallStep

end Vive.Compiler.Correspondence.Lexical
