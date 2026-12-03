-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Control.Lookup
import Vive.C.Scalar.Program

/-! A projection of a live C state changes only the label in each
    frame and its two saved return addresses. Every execution step
    commutes with that projection, even at an undefined operation. -/
namespace ViveProofs.Renderer.Control
open Vive.C.Scalar Vive.C.Scalar.Control

def saved (f : Program.Saved) : Program.Saved :=
  ⟨normalized f.caller,f.store,(mapping f.caller).call f.site⟩

def logical : Program.State → Program.State
  | .running w next stack => .running (normalized w) ((mapping w).exit next) (stack.map saved)
  | .returned ok s => .returned ok s
  | .undefined => .undefined

@[simp] theorem symbol (m : Layout) (site : Invocation) : (m.call site).symbol = site.symbol := rfl
@[simp] theorem pc (m : Layout) (s : Exit) : (m.exit s).label = m.name s.label := rfl
@[simp] theorem store (m : Layout) (s : Exit) : (m.exit s).store = s.store := rfl

private theorem call (xs : List String) (w : Worker) (site : Invocation) (s : Store) :
    Program.enter xs ((mapping w).call site) (normalized w) s (parents.map saved) =
      logical (Program.enter xs site w s parents (Worker.physical xs)) := by
  simp only [Program.enter, Program.enterWith, symbol,resolved]
  cases Worker.physical xs site.symbol with
  | none => rfl
  | some callee =>
    simp only [Option.map,params,cells,locations,entering]
    cases site.enter callee.params (callee.storage []) w.address s <;> simp [logical,Layout.exit,saved]

private theorem finish (ok : Bool) (s : Store) :
    Program.finish ok s (parents.map saved) = logical (Program.finish ok s parents) := by
  cases parents <;> simp [Program.finish,logical,saved,continuation,restore,Layout.exit]

theorem step (xs : List String) (w : Worker) (cur : Exit) (parents : List Program.Saved) (ops : Helpers) :
    Program.step xs (normalized w) ((mapping w).exit cur) (parents.map saved) ops =
      logical (Program.step xs w cur parents ops (Worker.physical xs)) := by
  simp only [Program.step,pc,store,lookup]
  cases w.fetch cur.label with
  | none => rfl
  | some b =>
    cases b with
    | ret ok => exact finish ok cur.store
    | call site => exact call xs w site cur.store
    | transfer f =>
      simp only [Option.map,Layout.block,locations,body]
      cases f.exec w.address cur.store ops <;> rfl

theorem initial (xs : List String) (sym : String) (s : Store) :
    Program.start xs sym s = logical (Program.start xs sym s (Worker.physical xs)) := by
  simp only [Program.start,resolved]
  cases Worker.physical xs sym <;> simp [logical,Layout.exit]

theorem program (xs : List String) (n : Nat) (p : Program.State) (ops : Helpers) :
    Program.run xs n (logical p) ops = logical (Program.run xs n p ops (Worker.physical xs)) := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    cases p with
    | undefined | returned => rfl
    | running w cur parents =>
      change Program.run xs n (Program.step xs (normalized w) ((mapping w).exit cur) (parents.map saved) ops) ops = _
      rw [step,ih]
      rfl

def invokePhysical (xs : List String) (sym : String) (n : Nat) (s : Store) (ops : Helpers := .specified) :=
  Program.run xs n (Program.start xs sym s (Worker.physical xs)) ops (Worker.physical xs)

theorem invoke (xs : List String) (sym : String) (n : Nat) (s : Store) (ops : Helpers) :
    Program.invoke xs sym n s ops = logical (invokePhysical xs sym n s ops) := by
  rw [Program.invoke,initial,program]
  rfl

theorem returned (p : Program.State) : logical p = .returned flag out ↔ p = .returned flag out := by
  cases p <;> simp [logical]

theorem undefined (p : Program.State) : logical p = .undefined ↔ p = .undefined := by
  cases p <;> simp [logical]

end ViveProofs.Renderer.Control
