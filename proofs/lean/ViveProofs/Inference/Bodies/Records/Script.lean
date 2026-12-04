-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Records.Term
import ViveProofs.Inference.Bodies.Blocks.Syntax

/-! The lexical body consists of annotated or independently
    grounded local bindings and a return. Each binding
    checks its annotation, requires a storable value and
    introduces its name once in the current scope. -/
namespace ViveProofs.Inference.Bodies.Records
open Vive.Surface Vive.Surface.Elaboration Unification

open Blocks (Config OrdinaryNote Accepts bindUse install)

def Stable (ann : Option Token) (e : Expr) := ann.isSome = true ∨ Grounded e

inductive Form (allowed : Token → Prop) (env : TypeEnv) : Stmt → Prop
  | ret (value : Term allowed e) : Form allowed env (.ret site (some e))
  | binding (value : Term allowed e) (note : OrdinaryNote env ann) (anchor : Stable ann e) :
    Form allowed env (.bind n ann e)

def Forms (allowed : Token → Prop) (env : TypeEnv) (xs : Array Stmt) := ∀ s ∈ xs, Form allowed env s

def step (c : Config) (s : Stmt) : Rule World (Bool × World) :=
  match s with
  | .ret _ (some e) => fun w out ds => Typed c.env c.path w e c.result ds ∧ out = (true,w)
  | .bind n ann e => fun w out ds => ∃ t us, Typed c.env c.path w e t us ∧ Accepts c.env c.binder ann t ∧
      w.introduced n.text = false ∧ out = (false,install w n.text t) ∧ ds = us ++ [bindUse c n t]
  | _ => fun _ _ _ => False

def resume (c : Config) : List Stmt → Bool → Rule World (Bool × World)
  | [],done => Rule.value (done,·)
  | _::_,true => fun _ _ _ => False
  | s::ss,false => Blocks.sequence (step c s) (resume c ss)

def block (c : Config) (xs : List Stmt) := resume c xs false

def Finishes (c : Config) (xs : List Stmt) : Rule World (Unit × World) :=
  fun w out => block c xs w (true,out.2)

theorem Stable.unique (h : Stable ann e) (a : Typed env path w e t ds) (b : Typed env path w e u us)
    (p : Accepts env binder ann t) (q : Accepts env binder ann u) : t = u := by
  obtain yes | grounded := h
  · obtain ⟨n,eq⟩ := Option.isSome_iff_exists.mp yes
    exact (p _ eq).2.trans (q _ eq).2.symm
  · exact grounded.unique a b

end ViveProofs.Inference.Bodies.Records
