-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Group.Order

/-! When a set of procedures contributes ordered requirement
    lists of fixed length, the joint list is uniquely permitted
    exactly when each member's list is uniquely permitted in
    the worlds satisfying every procedure. -/
namespace ViveProofs.Inference.Bodies.Group
open Vive.Surface Vive.Surface.Elaboration Unification

structure Decomposition where
  one : Work → World → List Demand → Prop
  many : World → List Work → List Demand → Prop
  start : ∀ {w ds}, many w [] ds ↔ ds = []
  more : ∀ {w a ws ds}, many w (a :: ws) ds ↔ ∃ xs ys, one a w xs ∧ many w ws ys ∧ ds = xs ++ ys
  all : ∀ {w ws}, (∃ ds, many w ws ds) ↔ ∀ a ∈ ws, ∃ ds, one a w ds

def Agreement (env : TypeEnv) (spec : World → List Demand → Prop) (w v : World) :=
  ∀ xs ys, spec w xs → spec v ys → xs = ys ∧ ∀ d ∈ xs, Demand.permitted env d

namespace Decomposition

variable (c : Decomposition)

theorem add (h : c.one a w xs) (k : c.many w ws ys) : c.many w (a::ws) (xs ++ ys) := c.more.mpr ⟨xs,ys,h,k,rfl⟩

def Regular (inputs : World → Prop) (ws : List Work) :=
  ∀ a ∈ ws, ∀ w v xs ys, inputs w → inputs v → c.one a w xs → c.one a v ys → xs.length = ys.length

theorem factors {inputs : World → Prop} (ws : List Work) (regular_ : c.Regular inputs ws)
    (hw : inputs w) (hv : inputs v) (left : ∃ ds, c.many w ws ds) (right : ∃ ds, c.many v ws ds) :
    Agreement env (c.many · ws) w v ↔ ∀ a ∈ ws, Agreement env (c.one a) w v := by
  induction ws with
  | nil => simp [Agreement,c.start]
  | cons a ws ih =>
    have split_ := regular_ a (.head _)
    have later : c.Regular inputs ws := fun j hit => regular_ j (.tail _ hit)
    obtain ⟨_,one⟩ := left
    obtain ⟨_,_,x,s,_⟩ := c.more.mp one
    obtain ⟨_,two⟩ := right
    obtain ⟨_,_,y,t,_⟩ := c.more.mp two
    rw [List.forall_mem_cons,←ih later ⟨_,s⟩ ⟨_,t⟩]
    constructor
    · intro ok
      constructor
      · intro xs ys p q
        obtain ⟨eq,uses⟩ := ok _ _ (c.add p s) (c.add q t)
        exact ⟨List.append_inj_left eq (split_ _ _ _ _ hw hv p q),(List.forall_mem_append.mp uses).1⟩
      · intro xs ys p q
        obtain ⟨eq,uses⟩ := ok _ _ (c.add x p) (c.add y q)
        exact ⟨List.append_inj_right eq (split_ _ _ _ _ hw hv x y),(List.forall_mem_append.mp uses).2⟩
    · rintro ⟨fst,snd⟩ _ _ p q
      obtain ⟨_,_,x,s,rfl⟩ := c.more.mp p
      obtain ⟨_,_,y,t,rfl⟩ := c.more.mp q
      obtain ⟨e,ok⟩ := fst _ _ x y
      obtain ⟨f,also⟩ := snd _ _ s t
      exact ⟨by rw [e,f],List.forall_mem_append.mpr ⟨ok,also⟩⟩

def Whole (inputs : World → Prop) (ws : List Work) (w : World) :=
  inputs w ∧ ∀ a ∈ ws, ∃ ds, c.one a w ds

theorem whole_iff : c.Whole inputs ws w ↔ inputs w ∧ ∃ ds, c.many w ws ds := by rw [Whole,c.all]

def Uniform (inputs : World → Prop) (env : TypeEnv) (ws : List Work) :=
  ∃ w, c.Whole inputs ws w ∧ ∀ v, c.Whole inputs ws v →
    ∀ a ∈ ws, Agreement env (c.one a) w v

theorem per_body (h : c.Regular inputs ws) :
    PrincipalType inputs (fun w _ => c.many w ws) env () ↔ c.Uniform inputs env ws := by
  constructor
  · rintro ⟨ds,⟨⟨w,hw,ok⟩,fixed⟩,allowed⟩
    refine ⟨w,c.whole_iff.mpr ⟨hw,ds,ok⟩,?_⟩
    intro v next
    obtain ⟨hv,j⟩ := c.whole_iff.mp next
    apply (c.factors ws h hw hv ⟨ds,ok⟩ j).mp
    intro xs ys p q
    rw [(fixed w () _ hw p).2,(fixed v () _ hv q).2]
    exact ⟨rfl,allowed⟩
  · rintro ⟨w,whole,fixed⟩
    obtain ⟨hw,ds,ok⟩ := c.whole_iff.mp whole
    have agree (v ys) (hv : inputs v) (j : c.many v ws ys) :=
      (c.factors ws h hw hv ⟨ds,ok⟩ ⟨ys,j⟩).mpr (fixed v (c.whole_iff.mpr ⟨hv,ys,j⟩)) ds ys ok j
    exact ⟨ds,⟨⟨w,hw,ok⟩,fun v _ ys hv j => ⟨rfl,(agree v ys hv j).1.symm⟩⟩,(agree w ds hw ok).2⟩

end Decomposition

end ViveProofs.Inference.Bodies.Group
