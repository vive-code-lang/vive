-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Blocks.Annotation
import ViveProofs.Inference.Bodies.Blocks.Frames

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
  ⟨ctx.context.after step,by rw [step.same.env,step.same.result]; exact ctx.result,step.same.settled.symm ▸ ctx.settled⟩

inductive Shape (allowed : Token → Prop) (accept : Option Token → Prop) (replacement : Prop) : Stmt → Prop
  | ret (value : Term allowed e) : Shape allowed accept replacement (.ret site (some e))
  | binding (value : Term allowed e) (note : accept ann) : Shape allowed accept replacement (.bind n ann e)
  | assignment (eligible : replacement) (value : Term allowed e) : Shape allowed accept replacement (.assign n e)
  | branch (cond : Term allowed e) (yes : ∀ s ∈ ys, Shape allowed accept replacement s) (no : ∀ s ∈ ns, Shape allowed accept replacement s) :
      Shape allowed accept replacement (.branch e ys ns)
  | loop (cond : Term allowed e) (body : ∀ s ∈ xs, Shape allowed accept replacement s) : Shape allowed accept replacement (.loop e xs)
  | count (endpoint : Term allowed e) (body : ∀ s ∈ xs, Shape allowed accept replacement s) : Shape allowed accept replacement (.count n e xs)
  | transfer : Shape allowed accept replacement (.transfer t)

def NoRecords (env : TypeEnv) := ∀ t, env.isRecord t = false

abbrev Form (allowed : Token → Prop) (env : TypeEnv) := Shape allowed (OrdinaryNote env) (NoRecords env)

def countUse (c : Config) (n : Token) (t : Ty) : Demand := ⟨c.path,n.toSite,.count,t⟩
def assignUse (c : Config) (n : Token) (t : Ty) : Demand := ⟨c.path,n.toSite,.assignable,t⟩
def bindUse (c : Config) (name : Token) (ty : Ty) : Demand := ⟨c.path,name.toSite,.bindable,ty⟩

mutual
  inductive Step (c : Config) : World → Stmt → Bool → World → List Demand → Prop
    | ret (value : Typed c.path w e c.result ds) : Step c w (.ret site (some e)) true w ds
    | binding (value : Typed c.path w e t ds) (note : Accepts c.env c.binder ann t)
        (fresh : w.introduced n.text = false) : Step c w (.bind n ann e) false
          (install w n.text t) (ds ++ [bindUse c n t])
    | assignment (target : w.locals n.text = some t) (mutable_ : w.indices n.text = false) (rhs : Typed c.path w e t ds) :
      Step c w (.assign n e) false w (ds ++ [assignUse c n t])
    | branch (test : Typed c.path w e boolTy ds)
        (yes : Block c (enterScope w) ys.toList a y left) (no : Block c (enterScope w) ns.toList b n right) :
      Step c w (.branch e ys ns) (a && b) w (ds ++ left ++ right)
    | loop (test : Typed c.path (enterLoop w) e boolTy ds)
        (body : Block c (enterScope (enterLoop w)) xs.toList stop v uses) :
      Step c w (.loop e xs) false w (ds ++ uses)
    | count (end_ : Typed c.path w e t ds)
        (body : Block c (install (enterScope (enterLoop w)) n.text t true) xs.toList stop v uses) :
      Step c w (.count n e xs) false w (ds ++ countUse c n t :: uses)
    | transfer (inside : 0 < w.depth) : Step c w (.transfer t) true w []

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
