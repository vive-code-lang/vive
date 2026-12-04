-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Blocks.Annotation
import ViveProofs.Inference.Bodies.Blocks.Scope

/-! A source block types its statements in lexical order. A binding
    introduces its inferred value in the current scope and a return
    consumes the declared result contract. Nothing follows a transfer. -/
namespace ViveProofs.Inference.Bodies.Blocks
open Vive.Surface Vive.Surface.Elaboration Unification

structure Config where
  path : String
  env : TypeEnv
  binder : Option Ty
  result : Ty

def config (q : Problem) : Config := ⟨q.path,q.env,q.binder?,q.result⟩

theorem stable (h : Same q z (.within level)) : config z = config q := by
  have eq := congrArg config h
  exact eq

structure Entry (allowed : Token → Prop) (q : Problem) : Prop where
  context : Context allowed q
  result : Ordinary q.env q.result
  settled : q.pending.isEmpty = true

theorem Entry.after (ctx : Entry allowed q) (step : Change q z cs (.within level)) : Entry allowed z :=
  ⟨ctx.context.after step,by rw [step.same.env,step.same.result]; exact ctx.result,step.same.pending.symm ▸ ctx.settled⟩

inductive Form (allowed : Token → Prop) (env : TypeEnv) : Stmt → Prop
  | ret (value : Term allowed e) : Form allowed env (.ret site (some e))
  | binding (value : Term allowed e) (note : OrdinaryNote env ann) : Form allowed env (.bind n ann e)

def bindUse (c : Config) (name : Token) (ty : Ty) : Demand := ⟨c.path,name.toSite,.bindable,ty⟩

mutual
  inductive Step (c : Config) : World → Stmt → Bool → World → List Demand → Prop
    | ret (value : Typed c.path w e c.result ds) : Step c w (.ret site (some e)) true w ds
    | binding (value : Typed c.path w e t ds) (note : Accepts c.env c.binder ann t)
        (fresh : w.introduced n.text = false) : Step c w (.bind n ann e) false
          (install w n.text t) (ds ++ [bindUse c n t])

  inductive Block (c : Config) : World → List Stmt → Bool → World → List Demand → Prop
    | empty : Block c w [] false w []
    | done (exit : Step c w a true v xs) : Block c w [a] true v xs
    | next (step : Step c w a false v xs) (tail : Block c v as stop z ys) :
        Block c w (a :: as) stop z (xs ++ ys)
end

def step (c : Config) (s : Stmt) : Rule World (Bool × World) :=
  fun w out => Step c w s out.1 out.2

def block (c : Config) (xs : List Stmt) : Rule World (Bool × World) :=
  fun w out => Block c w xs out.1 out.2

def action (st : Stmt) (lead : Bool) : Solve Bool :=
  statement st lead (fun xs _ => statements xs)

theorem ret_iff : step c (.ret site (some e)) w out ds ↔ out = (true,w) ∧ Typed c.path w e c.result ds := by
  obtain ⟨exit,r⟩ := out
  constructor
  · intro h; cases h; exact ⟨rfl,by assumption⟩
  · rintro ⟨eq,value⟩; cases eq; exact .ret value

theorem binding_iff : step c (.bind name ann e) w out ds ↔
    ∃ t uses, Typed c.path w e t uses ∧ Accepts c.env c.binder ann t ∧ w.introduced name.text = false ∧
      out = (false,install w name.text t) ∧ ds = uses ++ [bindUse c name t] := by
  obtain ⟨exit,r⟩ := out
  constructor
  · intro h; cases h; exact ⟨_,_,by assumption,by assumption,by assumption,rfl,rfl⟩
  · rintro ⟨_,_,value,note,fresh,eq,rfl⟩
    cases eq; exact .binding value note fresh

def resume (c : Config) (xs : List Stmt) (previous : Bool) : Rule World (Bool × World) :=
  if previous then Rule.guarded (fun _ => xs = []) (Rule.value (true,·)) else block c xs

theorem empty : resume c [] prev = Rule.value (prev,·) := by
  funext w out ds
  apply propext
  obtain ⟨stop,v⟩ := out
  cases prev
  · constructor
    · intro h; cases h; exact ⟨rfl,rfl⟩
    · rintro ⟨eq,rfl⟩; cases eq; exact .empty
  · simp [resume,Rule.guarded]

theorem cons : block c (a::xs) = sequence (step c a) (resume c xs) := by
  funext w out ds
  apply propext
  obtain ⟨stop,v⟩ := out
  constructor
  · intro h; cases h with
    | done pass => exact ⟨(true,v),ds,[],pass,⟨rfl,rfl,rfl⟩,by simp⟩
    | next first tail => exact ⟨(false,_),_,_,first,tail,rfl⟩
  · rintro ⟨⟨b,after⟩,_,_,one,tail,rfl⟩
    cases b with
    | false => exact .next one tail
    | true =>
      obtain ⟨rfl,eq,rfl⟩ := tail
      cases eq
      rw [List.append_nil]
      exact .done one

end ViveProofs.Inference.Bodies.Blocks
