-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Ports
import Vive.Compiler.Correspondence.Lexical.Block

/-! Bind a typed source argument list in declaration order. A copyable
    value supplies its scalar lanes. A view supplies one named
    descriptor with the declared storage medium. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core Core.Reference
namespace Borrowed

inductive Formal where
  | word
  | view (name : String) (kind : Surface.ViewKind)
  deriving DecidableEq, Repr

inductive Actual where
  | word (v : UInt64)
  | view (v : Borrow)

def Actual.encode : Actual → Value
  | .word v => .word v
  | .view v => v.encode

abbrev Actuals := List Actual
abbrev Formals := List Formal

def Formals.names : Formals → List String
  | [] => []
  | .word::fs => names fs
  | .view n _::fs => n::names fs

def Formals.words (k : Nat) : Formals → List Nat
  | [] => []
  | .word::fs => k :: words (k+1) fs
  | .view _ _ :: fs => words (k+1) fs

def Formals.ports (k : Nat) : Formals → Ports
  | [] => []
  | .word::fs => ports (k+1) fs
  | .view n ty::fs => ⟨n,.ofView ty,k⟩ :: ports (k+1) fs

private def named (env : Roots) (n : String) (b : Borrow) : Roots := fun x => if x = n then some b else env x

def Formals.read : Formals → Actuals → Option (Packet × Roots)
  | [], [] => some ([],.empty)
  | .word::fs,.word x::xs => (read fs xs).map fun (ws,roots) => (x::ws,roots)
  | .view n ty::fs,.view b::xs =>
    if b.medium = .ofView ty ∧ n ∉ Formals.names fs then (read fs xs).map fun (ws,roots) => (ws,named roots n b)
    else none
  | _, _ => none

inductive Given (env : Roots) : Formals → Actuals → Packet → Prop where
  | nil : Given env [] [] []
  | word (next : Given env fs xs ws) : Given env (.word::fs) (.word x::xs) (x::ws)
  | view (known : env n = some b) (type : b.medium = .ofView ty) (next : Given env fs xs ws) :
      Given env (.view n ty::fs) (.view b::xs) ws

private theorem Given.rename (ok : Given roots fs xs ws) (fresh : n ∉ fs.names) : Given (named roots n v) fs xs ws := by
  induction ok with
  | nil => exact .nil
  | word _ ih => exact .word (ih fresh)
  | @view k b ty fs _ _ h typ _ ih =>
    have diff : k ≠ n := fun eq => fresh (by simp [Formals.names,eq])
    exact .view (by simpa [named,diff] using h) typ (ih (fun a => fresh (List.mem_cons_of_mem _ a)))

theorem Formals.given {fs : Formals} (read_ : fs.read xs = some (ws,roots)) : Given roots fs xs ws := by
  induction fs generalizing xs ws roots with
  | nil => cases xs <;> cases read_; exact .nil
  | cons f fs ih =>
    cases xs with
    | nil => cases f <;> cases read_
    | cons x xs =>
      cases f <;> cases x <;> simp only [read] at read_ <;> try contradiction
      case word.word =>
        obtain ⟨⟨_,_⟩,tail,eq⟩ := Option.map_eq_some'.mp read_
        cases eq; exact .word (ih tail)
      case view.view n k b =>
        split at read_ <;> try contradiction
        rename_i h
        obtain ⟨⟨_,_⟩,tail,eq⟩ := Option.map_eq_some'.mp read_
        cases eq; exact .view (by simp [named]) h.1 ((ih tail).rename h.2)

theorem Given.count (h : Given env fs xs ws) : xs.length = fs.length := by induction h <;> simp_all

theorem Given.width (h : Given env fs xs ws) : (fs.words k).length = ws.length := by
  induction h generalizing k <;> simp_all [Formals.words]

structure Declaration where
  params : Formals
  body : Procedure

private def parameters (types : Surface.TypeEnv) : Named Surface.Ty → Result (Formals × Named Shape)
  | [] => .ok ([],[])
  | (name,t)::xs => do
    let (schema,words) ← parameters types xs
    if let .view k := t then return (.view name k :: schema,words)
    let shape ← Shape.read types t
    return (List.replicate shape.width .word ++ schema,(name,shape)::words)

def Declaration.read (types : Surface.TypeEnv) (fn : Surface.CheckedFunction)
    (scopeKey : Surface.Token → String := (·.text)) : Result Declaration := do
  let (formals,values) ← Borrowed.parameters types fn.params.toList
  return ⟨formals,← Procedure.fromParams types fn values scopeKey⟩

def returned (xs : Actuals) (slots : Slots) (k := 0) :=
  ∀ i b, xs[i]? = some (.view b) → slots[k+i]? = some (some b.encode)

def callArgs (xs : Actuals) (out : Nat) : Slots := (xs.map (some ∘ Actual.encode) ++ List.replicate out none).toArray
abbrev start (q : CheckedProc) (xs : Actuals) (out : Nat) := Machine.frame q (callArgs xs out)

end Borrowed

end Vive.Compiler.Correspondence.Lexical
