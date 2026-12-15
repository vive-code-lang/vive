-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Cost.KeyRequests.Sources
import Vive.Core.Check.Names
import Vive.Analysis.Postorder.Cycles

/-! The structural recipes and their least closure, including owned-to-borrowed wrappers, hash folding and the ordering projection of a nominal type. -/
namespace ViveProofs.Cost.KeyRequests

open Vive.Core KeyLower KeyLower.Requests Result

open Vive.Analysis
open Reachable (Reach)

inductive Scalar : Ty → Prop
  | word : Scalar .word
  | octet : Scalar .octet
  | integer : Scalar (.integer n)
  | owner : Scalar .owner

def Primitive (kind : Keys.Kind) (t : Ty) := kind.borrowed? t = none ∧ kind ≠ .hashRef

/-- Comparison reads the declared ordering projection. Folding and
    equality read all fields in declaration order. -/
def fields (kind : Keys.Kind) (r : Record) (ts : List Ty) :=
  if kind == .compareRef then r.orderFieldsAt ts else r.fieldsAt ts

theorem contained (m : f ∈ fields k r ts) : f ∈ r.fieldsAt ts := by
  unfold fields Record.orderFieldsAt at m
  repeat' first | split at m | exact m | exact (List.mem_filter.mp m).1

/-- The immediate subroutines of a key worker in the order in which
    its structural traversal uses them. -/
inductive Recipe (records : List Record) : Key → List Key → Prop
  | borrowed (read : k.borrowed? t = some borrowed) : Recipe records (k,t) [(borrowed,t)]
  | fold : Recipe records (.hashRef,t) [(.foldRef,t)]
  | scalar (op : Primitive k t) (value : Scalar t) : Recipe records (k,t) []
  | record (op : Primitive k (.named n ts)) (decl : records.find? (·.name == n) = some r) :
      Recipe records (k,.named n ts) ((fields k r ts).map fun f => (k,f.ty))

theorem Recipe.lookup (plan : Recipe records key xs) : dependencies records key = .ok xs := by
  cases plan with
  | borrowed read => simp [dependencies,read,pure,Except.pure]
  | fold => simp [dependencies,Keys.Kind.borrowed?] <;> rfl
  | scalar op v => cases v <;> simp [dependencies,op.1,op.2,pure,Except.pure,bind,Except.bind]
  | record op r => simp [dependencies,op.1,op.2,findDecl?_eq,r,fields,pure,Except.pure,bind,Except.bind]

theorem recipe (read : dependencies records key = .ok xs) : Recipe records key xs := by
  obtain ⟨k,t⟩ := key
  simp only [dependencies,pure_bind,findDecl?_eq] at read
  split at read
  · cases read
    exact .borrowed (by assumption)
  rename_i absent
  split at read
  · rename_i hit
    have := beq_iff_eq.mp hit
    subst k
    cases read
    exact .fold
  rename_i diff
  have op : Primitive k t := ⟨by cases e : k.borrowed? t <;> first | rfl | exact (absent _ e).elim,fun h=>diff (by simp [h])⟩
  split at read
  · cases read; exact .scalar op .word
  · cases read; exact .scalar op .octet
  · cases read; exact .scalar op .integer
  · cases read; exact .scalar op .owner
  · split at read <;> cases read
    exact .record op (by assumption)
  cases read

theorem dependencies_iff : dependencies rs k = .ok xs ↔ Recipe rs k xs := ⟨recipe,Recipe.lookup⟩

inductive Required (rs : List Record) (root : Key → Prop) : Key → Prop
  | direct (first : root k) : Required rs root k
  | child (parent : Required rs root k) (rule : Recipe rs k xs) (member : u ∈ xs) : Required rs root u

theorem required_iff (src : ∀ k, k ∈ starts ↔ first k) :
    Reach starts (dependencies rs) k ↔ Required rs first k := by
  constructor
  · intro h
    induction h with
    | root mem => exact .direct ((src _).mp mem)
    | step _ read member ih => exact .child ih (recipe read) member
  intro h
  induction h with
  | direct mem => exact .root ((src _).mpr mem)
  | child _ rule member ih => exact .step ih rule.lookup member

abbrev Demand (p : Checked) (all : List ProcInstance) := Required p.records (Direct p all)

theorem demands (read : (gather p all []).error? = none) :
    Reach (roots p all) (dependencies p.records) k ↔ Demand p all k := required_iff (fun _=>roots_iff read)

def Concrete (rs : List Record) (t : Ty) := Scalar t ∨ ∃ n ts r, t = .named n ts ∧ rs.find? (·.name == n) = some r

theorem Concrete.recipe (ok : Concrete rs key.2) : ∃ xs, Recipe rs key xs := by
  obtain ⟨k,t⟩ := key
  cases read : k.borrowed? t
  · by_cases fold : k = .hashRef
    · subst k; exact ⟨_,.fold⟩
    have op : Primitive k t := ⟨read,fold⟩
    rcases ok with scalar|⟨_,_,_,rfl,known⟩
    · exact ⟨_,.scalar op scalar⟩
    exact ⟨_,.record op known⟩
  exact ⟨_,.borrowed read⟩

/-- Normalize any workers on the same type before visiting the fields. -/
theorem fromPrimitive {p : Keys.Kind → Prop} (k : Keys.Kind)
    (leaf : ∀ k, Primitive k t → p k)
    (step : ∀ a b, Recipe rs (a,t) [(b,t)] → p b → p a) : p k := by
  have plain (k : Keys.Kind) (n : k.borrowed? t = none) : p k := by
    by_cases h : k = .hashRef
    · subst k; exact step _ _ .fold (leaf .foldRef ⟨by simp [Keys.Kind.borrowed?],by simp⟩)
    exact leaf k ⟨n,h⟩
  cases read : k.borrowed? t
  · exact plain k read
  apply step _ _ (.borrowed read)
  apply plain
  cases k <;> simp only [Keys.Kind.borrowed?] at read
  all_goals split at read <;> cases read <;> simp [Keys.Kind.borrowed?]

private theorem fundamental (h : Required rs first (k,t)) : ∃ op, Primitive op t ∧ Required rs first (op,t) := by
  revert h
  apply fromPrimitive (rs:=rs) (t:=t) k
  · exact fun a prim h => ⟨a,prim,h⟩
  exact fun _ _ r ih h => ih (.child h r List.mem_cons_self)

theorem represented (sel : Required rs first k) (valid : ∀ k, Required rs first k → ∃ xs, Recipe rs k xs) :
    Concrete rs k.2 := by
  obtain ⟨op,t⟩ := k
  obtain ⟨normalized,⟨plain,leaf⟩,hit⟩ := fundamental sel
  obtain ⟨_,form⟩ := valid _ hit
  cases form with
  | borrowed b => rw [plain] at b; cases b
  | fold => exact (leaf rfl).elim
  | scalar _ ty => exact .inl ty
  | record _ r => exact .inr ⟨_,_,_,rfl,r⟩

end ViveProofs.Cost.KeyRequests
