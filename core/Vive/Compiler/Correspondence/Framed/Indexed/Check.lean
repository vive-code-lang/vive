-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Indexed.Inputs
import Vive.Compiler.Correspondence.Framed.Indexed.Code

/-! Match the sequence beginning after the right-hand side to the
    independently parsed selectors and the prepared positional values. -/
namespace Vive.Compiler.Correspondence.Framed.Indexed
open Core
open Frame.Order (Reached)
open Reference.ObjectCodec (aligned)
namespace Views

structure Receiver where
  root : Nat
  ty : Ty
  shape : ObjectShape
  leaf : Ty
  target : ObjectShape

def Receiver.Origin (r : Receiver) (p : Frame.Order.Program) (q : CheckedProc) (store : Store) (a : Assignment) :=
  Capture.operand p.script store.receiver = .ok (.reg r.root) ∧ kind q r.root = .view true r.ty ∧
    ObjectShape.ofType p.graph.records r.ty = .ok r.shape ∧ aligned r.shape ∧ kind q a.item = r.leaf ∧
    ObjectShape.ofType p.graph.records r.leaf = .ok r.target

private def receiver (p : Frame.Order.Program) (q : CheckedProc) (store : Store) (a : Assignment) :
    Result {r // Receiver.Origin r p q store a} :=
  match home : Capture.operand p.script store.receiver with
  | .ok (.reg src) =>
    match view : kind q src with
    | .view true ty =>
      let leaf := kind q a.item
      match head : ObjectShape.ofType p.graph.records ty, tail_ : ObjectShape.ofType p.graph.records leaf with
      | .ok s,.ok t =>
        if form : aligned s then .ok ⟨⟨src,ty,s,leaf,t⟩,home,view,head,form,rfl,tail_⟩
        else .error "invalid row layout"
      | .error e,_ | _,.error e => .error e
    | _ => .error "missing mutable typed view"
  | _ => .error "missing typed view receiver"

def keys (first : Index) (rest : List Index) (value : Index → α) :=
  places first.fields (rest.map fun j => (value j,j.fields))

def saved (x : Index) := x.value.saved

def Applies (r : Receiver) (p : Frame.Order.Program) (q : CheckedProc) (a : Assignment)
    (first : Index) (rest : List Index) (pc : Nat) :=
  Code p.graph.records q a.item r.leaf r.target r.ty r.shape (keys first rest saved) pc r.root first.value.saved ∧
    Usable a p.graph q (states p.graph q) pc r.root

private def probe (p : Frame.Order.Program) (q : CheckedProc) (table : Sites p q) (a : Assignment)
    (first : Index) (rest : List Index) (r : Receiver) (pc : Nat) : Result (PLift (Applies r p q a first rest pc)) := do
  let found ← checkCode p.graph.records q a.item r.leaf r.target r.ty r.shape pc r.root first.value.saved (keys first rest saved)
  if readable : Usable a p.graph q table.states pc r.root then return ⟨found.down,table.flow ▸ readable⟩
  else throw s!"a view store operand is unavailable at {pc}"

private def inspect (p : Frame.Order.Program) (q : CheckedProc) (table : Sites p q) (a : Assignment)
    (first : Index) (rest : List Index) (r : Receiver) :
    (sites : List (Nat × Nat)) → Result (PLift (∀ pc, (a.rhs.ready,pc) ∈ sites → Applies r p q a first rest pc))
  | [] => .ok ⟨by simp⟩
  | (i,pc)::sites => do
    let tail_ ← inspect p q table a first rest r sites
    if h : a.rhs.ready = i then
      let at_ ← probe p q table a first rest r pc
      return ⟨by
        intro k mem
        rcases List.mem_cons.mp mem with same|seen
        · cases (Prod.mk.inj same).2
          exact at_.down
        · exact tail_.down _ seen⟩
    else return ⟨fun k mem => tail_.down k ((List.mem_cons.mp mem).resolve_left (fun eq => h (Prod.mk.inj eq).1))⟩

def Certified (store : Store) (p : Frame.Order.Program) (q : CheckedProc) (a : Assignment) :=
  store.kind = "view" → ∃ first rest r, a.indices = first::rest ∧ Receiver.Origin r p q store a ∧
    ∀ pc, Reached p q a.rhs.ready pc → Applies r p q a first rest pc

def check (store : Store) (p : Frame.Order.Program) (q : CheckedProc) (a : Assignment)
    (table : Thunk (Result (Sites p q))) : Result (PLift (Certified store p q a)) := do
  if other : store.kind ≠ "view" then return ⟨fun h => (other h).elim⟩
  match head : a.indices with
  | [] => throw "missing typed view index"
  | x::xs =>
    let r ← receiver p q store a
    let pos ← table.get
    let all ← inspect p q pos a x xs r.val pos.pcs.val
    return ⟨fun _ => ⟨x,xs,r.val,head,r.property,fun k h => all.down k ((pos.pcs.property _ _).mpr h)⟩⟩

end Views

def Store.Valid (s : Store) (p : Frame.Order.Program) (q : CheckedProc) := ∃ a, Prepared s p q a ∧ Views.Certified s p q a

private def check (p : Frame.Order.Program) (q : CheckedProc) (x : Store) (table : Thunk (Result (Sites p q))) :
    Result (PLift (x.Valid p q)) := do
  let a ← prepare x p q
  let code ← Views.check x p q a.val table
  return ⟨a.val,a.property,code.down⟩

private def verify (p : Frame.Order.Program) (q : CheckedProc) (table : Thunk (Result (Sites p q))) :
    (xs : List Store) → Result (PLift (∀ x ∈ xs, x.Valid p q))
  | [] => .ok ⟨by simp⟩
  | x::xs => do
    let valid ← (check p q x table).mapError fun e => s!"{x.receiver}: {e}"
    let rest ← verify p q table xs
    return ⟨List.forall_mem_cons.mpr ⟨valid.down,rest.down⟩⟩

def all (p : Frame.Order.Program) (q : CheckedProc) (xs : List Store) :=
  verify p q (Thunk.mk fun _ => sites p q) xs

end Vive.Compiler.Correspondence.Framed.Indexed
