-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Exchange.Primitive
import Vive.Compiler.Optimization.Exchange.Selection
import Vive.C.Exchange.Loop

/-! Statement-entry correspondence. A dense descriptor contains the
logical length. Each source operand agrees with its resolved C word.
The membership directory and the shape of occupied sparse cells are
supplied by the table representation. -/
namespace ViveProofs.Renderer.Exchange
open Vive Core Core.Reference Compiler.Optimization.Exchange
open C.Exchange (WordStore Presence Ports Reads Key Heap)
open C.Compaction.Rearrange (Path)

def arguments : Move → List Arg
  | .swap i j | .reverse i j => [i,j]
  | .exchange i _ | .member i .. => [i]

def operand (s : Slots) (a : Arg) := (readArg s a).toOption.getD 0

def targets (s : Slots) : Move → Key → Prop
  | .swap i j => C.Exchange.touched (operand s i).toNat (operand s j).toNat
  | .reverse i j => C.Exchange.span (operand s i).toNat (operand s j).toNat
  | .exchange i _ | .member i .. => C.Exchange.touched (operand s i).toNat none

def ports (p : C.Exchange.Plan) : Ports := match p.action with
  | .field _ f b => .row p.store b f
  | .exchange _ b _ => ⟨p.store,[],b⟩
  | _ => .indexed p.store

def shaped (rows : C.Exchange.Rows) (slots : Slots) : Move → Prop
  | .member i f _ => C.Exchange.editable rows (operand slots i).toNat f
  | _ => False

def table (q : Request) (slots : Slots) (root : C.Scalar.Place) (s : WordStore) (live : Presence) : Storage → Prop
  | .vector =>
    ∃ cap xs n, liveAt slots q.store = .ok (.buffer cap xs) ∧ Reads s (C.Exchange.len root) n ∧ n.toNat = xs.size
  | .fixed n => ∃ xs : Array Value, liveAt slots q.store = .ok (.record xs.toList) ∧ n = xs.size ∧ n < UInt64.size
  | .slots => ∃ n rows, liveAt slots q.store = .ok (.indexed n rows) ∧ (live root).Models rows ∧ shaped rows slots q.move

def auxiliaries (s : WordStore) : C.Exchange.Action → Prop
  | .swap _ _ a => C.Exchange.Defined s a
  | _ => True

structure Inputs (slot : Request) (e : Native.Emitter) (p : Plan) (slots : Slots) (s : WordStore) (live : Presence) : Prop where
  root : table slot slots p.expected.store s live p.storage
  item : ∀ k, slot.move.other = some k → ∃ val, liveAt slots k = .ok val
  index : ∀ i ∈ arguments slot.move, readArg slots i = .ok (operand slots i)
  word : ∀ i ∈ arguments slot.move, ∀ x, arg e i = some x → Reads s x (operand slots i)
  extra : auxiliaries s p.expected.action

theorem Inputs.locations (h : Inputs q e p slots s occupied) (sep : q.move.other ≠ some q.store) : locations q slots := by
  have root_ := h.root
  refine ⟨?_,?_⟩
  · cases storage : p.storage <;> simp only [storage,table] at root_
    case vector =>
      obtain ⟨_,_,_,hit,_⟩ := root_
      exact C.Exchange.in_rows (live hit)
    case fixed =>
      obtain ⟨_,hit,_⟩ := root_
      exact C.Exchange.in_rows (live hit)
    case slots =>
      obtain ⟨_,_,hit,_⟩ := root_
      exact C.Exchange.in_rows (live hit)
  · intro i some_
    obtain ⟨_,hit⟩ := h.item i some_
    exact ⟨C.Exchange.in_rows (live hit),fun same => sep (some_.trans (congrArg some same))⟩

/-- One complete instruction. Both machines take the same branch.
On success read the values back from the modified Core frame,
including the external slot. Refusal leaves the frame and heap intact. -/
def Refines (policy : RunPolicy) (q : Request) (slots : Slots) (mem : Memory)
    (t : Ports) (ps : List Path) (project : Value → Path → β) (yes no : String)
    (run_ : Option (String × Heap β)) (h : Heap β) :=
  ∃ ref, runOp policy slots mem q.op = .ok ref ∧ ref.mem = mem ∧
    (ref.ok = false → ref.slots = slots) ∧
    C.Exchange.Agrees t ps project (targets slots q.move) yes no run_ h
      (if ref.ok then some (visible q ref.slots) else none)

theorem refines {make : α → Patch} {step : Option α}
    (valid : locations q slots) (available : ∀ x, q.move.other = none → (make x).item = none)
    (core : runOp policy slots mem q.op = .ok (effect q slots mem (step.map make)))
    (native_ : C.Exchange.Agrees t ps project (targets slots q.move) yes no run_ h
      (step.map fun x => Patch.visible q.move (make x))) :
    Refines policy q slots mem t ps project yes no run_ h := by
  refine ⟨_,core,?_⟩
  cases step with
  | none => exact ⟨rfl,fun _ => rfl,native_⟩
  | some x =>
    refine ⟨rfl,Bool.noConfusion,?_⟩
    change C.Exchange.Agrees _ _ _ _ _ _ _ _ (some (visible q (install q slots (make x))))
    rwa [installed valid (available x)]

end ViveProofs.Renderer.Exchange
