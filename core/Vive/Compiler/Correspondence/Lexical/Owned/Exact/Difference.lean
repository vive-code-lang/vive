-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Exact.Demands

/-!
# The first differing opaque reply

The inputs to a demand are its call target, arguments, memory and
host state before the reply. A difference identifies a common
ordered prefix followed by two different replies at the same input.
-/
namespace Vive.Compiler.Correspondence.Lexical.Owned.Exact
open Core Reference Marked

def Demand.input (d : Demand σ) := (d.name,d.args,d.before,d.state)

inductive Difference : List (Demand σ) → List (Demand σ) → Prop where
  | head (input : x.input = y.input) (distinct : x ≠ y) : Difference (x :: before) (y :: after_)
  | tail (rest : Difference before after_) : Difference (x :: before) (x :: after_)

theorem Difference.location (d : @Difference σ left right) :
    ∃ before x y a b, left = before ++ x :: a ∧ right = before ++ y :: b ∧ x.input = y.input ∧ x ≠ y := by
  induction d with
  | head same diff => exact ⟨[],_,_,_,_,rfl,rfl,same,diff⟩
  | tail _ ih =>
    obtain ⟨prefix_,x,y,a,b,rfl,rfl,pre,diff⟩ := ih
    exact ⟨_ :: prefix_,x,y,a,b,rfl,rfl,pre,diff⟩

theorem Difference.append (d : @Difference σ left right) : Difference (left ++ a) (right ++ b) := by
  induction d with
  | head same diff => exact .head same diff
  | tail _ ih => exact .tail ih

theorem Difference.prepend (d : @Difference σ left right) : Difference (xs ++ left) (xs ++ right) := by
  induction xs with
  | nil => exact d
  | cons _ _ ih => exact .tail ih

theorem Program.Next.inside {p : Program} (h : p.Next name args prior point) : p.definition name ≠ none := by
  intro absent
  simp [Program.Next,Program.plan,Program.scripts,absent] at h

def Compared (q r : Demand σ) (x y : Tree σ) :=
  (r.ok = q.ok ∧ r.result = q.result ∧ r.after_ = q.after_ ∧ r.resumed = q.resumed ∧ y = x) ∨
    Difference (x.demands q) (y.demands r)

private theorem externalComparison {q r : Demand σ} (input : q.input = r.input) : Compared q r .external .external := by
  by_cases same : q = r
  · cases same
    exact .inl ⟨rfl,rfl,rfl,rfl,rfl⟩
  · exact .inr (.head input same)

theorem Records.comparison {run : Runs p supply name args prior m h ok out n k} (info : Records run tree)
    {new : Runs p other name args prior m h b cells mem host} (seen : Records new result) :
    Compared ⟨name,args,m,h,ok,out,n,k⟩ ⟨name,args,m,h,b,cells,mem,host⟩ tree result := by
  induction info generalizing b cells mem host result with
  | external h _ =>
    cases seen with
    | external _ used =>
      exact externalComparison rfl
    | done q | call q _ _ | release q _ | item q _ _ | text q _ _ => exact (q.inside h).elim
  | done left =>
    cases seen with
    | external h _ => exact (left.inside h).elim
    | call right _ _ | release right _ | item right _ _ | text right _ _ => cases left.unique right
    | done right =>
      cases left.unique right
      exact .inl ⟨rfl,rfl,rfl,rfl,rfl⟩
  | call left _ _ child more =>
    cases seen with
    | external h _ => exact (left.inside h).elim
    | done right | release right _ | item right _ _ | text right _ _ => cases left.unique right
    | call right other tail =>
      cases left.unique right
      rcases child other with ⟨rfl,rfl,rfl,rfl,rfl⟩ | diff
      · rcases more tail with ⟨rfl,rfl,rfl,rfl,rfl⟩ | later
        · exact .inl ⟨rfl,rfl,rfl,rfl,rfl⟩
        · exact .inr later.prepend
      · exact .inr diff.append
  | release left _ more =>
    cases seen with
    | external h _ => exact (left.inside h).elim
    | done right | call right _ _ | item right _ _ | text right _ _ => cases left.unique right
    | release right tail =>
      cases left.unique right
      rcases more tail with ⟨rfl,rfl,rfl,rfl,rfl⟩ | diff
      · exact .inl ⟨rfl,rfl,rfl,rfl,rfl⟩
      · exact .inr diff
  | item left first _ more =>
    cases seen with
    | external h _ => exact (left.inside h).elim
    | done right | call right _ _ | release right _ | text right _ _ => cases left.unique right
    | item right second tail =>
      cases left.unique right
      cases Option.some.inj (first.symm.trans second)
      simp only [Compared,Tree.demands_item _ first]
      rcases more tail with ⟨rfl,rfl,rfl,rfl,rfl⟩ | diff
      · exact .inl ⟨rfl,rfl,rfl,rfl,rfl⟩
      · exact .inr diff
  | text left first _ more =>
    cases seen with
    | external h _ => exact (left.inside h).elim
    | done right | call right _ _ | release right _ | item right _ _ => cases left.unique right
    | text right second tail =>
      cases left.unique right
      cases Option.some.inj (first.symm.trans second)
      rcases more tail with ⟨rfl,rfl,rfl,rfl,rfl⟩ | diff
      · exact .inl ⟨rfl,rfl,rfl,rfl,rfl⟩
      · exact .inr diff

end Vive.Compiler.Correspondence.Lexical.Owned.Exact
