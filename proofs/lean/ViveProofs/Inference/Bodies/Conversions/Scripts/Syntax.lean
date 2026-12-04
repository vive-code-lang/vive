-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Conversions.Scripts.State

/-! A lexical block has one outgoing scope, an ordered
    list of conversion operands and an ordered list
    of restrictions. Offers in both sides of a branch
    contribute to the shared typing. -/
namespace ViveProofs.Inference.Bodies.Conversions.Scripts
open Vive.Surface Vive.Surface.Elaboration Unification

open Bodies.Blocks (Config config action observe output)


open Blocks (Accepts install bindUse assignUse countUse enterLoop enterScope)

mutual
  inductive Step (dest : Targets) (c : Config) : World → Stmt → Bool → World → Hints → List Demand → Prop
    | ret (v : Value dest c.path w e c.result h ds) : Step dest c w (.ret site (some e)) true w h ds
    | binding (v : Value dest c.path w e t h ds) (note : Accepts c.env c.binder ann t)
        (fresh : w.introduced n.text = false) : Step dest c w (.bind n ann e) false
          (install w n.text t) h (ds ++ [bindUse c n t])
    | assignment (hit : w.locals n.text = some t) (mutable_ : w.indices n.text = false)
        (rhs : Value dest c.path w e t h ds) : Step dest c w (.assign n e) false w h (ds ++ [assignUse c n t])
    | branch (test : Value dest c.path w e boolTy h ds)
        (yes : Block dest c (enterScope w) ys.toList a y l left) (no : Block dest c (enterScope w) ns.toList b n r right) :
      Step dest c w (.branch e ys ns) (a && b) w (h ++ l ++ r) (ds ++ left ++ right)
    | loop (test : Value dest c.path (enterLoop w) e boolTy h ds)
        (body : Block dest c (enterScope (enterLoop w)) xs.toList stop v k uses) :
      Step dest c w (.loop e xs) false w (h ++ k) (ds ++ uses)
    | count (end_ : Value dest c.path w e t h ds)
        (body : Block dest c (install (enterScope (enterLoop w)) n.text t true) xs.toList stop v k uses) :
      Step dest c w (.count n e xs) false w (h ++ k) (ds ++ countUse c n t :: uses)
    | transfer (inside : 0 < w.depth) : Step dest c w (.transfer t) true w [] []

  inductive Block (dest : Targets) (c : Config) : World → List Stmt → Bool → World → Hints → List Demand → Prop
    | empty : Block dest c w [] false w [] []
    | done (exit : Step dest c w a true v h ds) : Block dest c w [a] true v h ds
    | next (step : Step dest c w a false v h xs) (tail : Block dest c v as stop z k ys) :
        Block dest c w (a :: as) stop z (h ++ k) (xs ++ ys)
end

def step (dest : Targets) (c : Config) (s : Stmt) : Policy World (Bool × World) :=
  fun w out => Step dest c w s out.1.1 out.1.2 out.2

def block (dest : Targets) (c : Config) (xs : List Stmt) : Policy World (Bool × World) :=
  fun w out => Block dest c w xs out.1.1 out.1.2 out.2

theorem Step.depth (h : Step dest c w s flag z opts ds) : z.depth = w.depth := by cases h <;> rfl

theorem Block.depth (h : Block dest c w xs flag z opts ds) : z.depth = w.depth := by
  induction xs generalizing w opts ds with
  | nil => cases h; rfl
  | cons a xs ih =>
    cases h with
    | done first => exact first.depth
    | next first tail => exact (ih tail).trans first.depth

theorem ret_iff : step dest c (.ret site (some e)) w out ds ↔
    out.1 = (true,w) ∧ Value dest c.path w e c.result out.2 ds := by
  obtain ⟨⟨b,r⟩,h⟩ := out
  change Step _ _ _ _ b r h ds ↔ _
  constructor
  · intro x; cases x; exact ⟨rfl,by assumption⟩
  · rintro ⟨eq,v⟩; have both := Prod.mk.inj eq; obtain ⟨rfl,rfl⟩ := both; exact .ret v

theorem binding_iff : step dest c (.bind n ann e) w out ds ↔
    ∃ t uses, Value dest c.path w e t out.2 uses ∧ Accepts c.env c.binder ann t ∧ w.introduced n.text = false ∧
      out.1 = (false,install w n.text t) ∧ ds = uses ++ [bindUse c n t] := by
  obtain ⟨⟨b,r⟩,h⟩ := out
  change Step _ _ _ _ b r h ds ↔ _
  constructor
  · intro x; cases x; exact ⟨_,_,by assumption,by assumption,by assumption,rfl,rfl⟩
  · rintro ⟨_,_,v,note,fresh,eq,rfl⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq; exact .binding v note fresh

theorem assignment_iff : step dest c (.assign n e) w out ds ↔
    ∃ t uses, Value dest c.path w e t out.2 uses ∧ w.locals n.text = some t ∧ w.indices n.text = false ∧
      out.1 = (false,w) ∧ ds = uses ++ [assignUse c n t] := by
  obtain ⟨⟨b,r⟩,h⟩ := out
  change Step _ _ _ _ b r h ds ↔ _
  constructor
  · intro x; cases x; exact ⟨_,_,by assumption,by assumption,by assumption,rfl,rfl⟩
  · rintro ⟨_,_,v,hit,mutable_,eq,rfl⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq; exact .assignment hit mutable_ v

end ViveProofs.Inference.Bodies.Conversions.Scripts
