-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Arithmetic

/-! Effects of C assignments, conditional jumps and builtin calls. -/

namespace ViveProofs.Renderer
open Vive.Core Arithmetic
open Vive.C.Scalar

variable {s : State} {store : Store} {addr : Address} {dst : Place} {r : IntRep}
variable {k : Continuation} {test x y : Expr} {no : String}

theorem execute_append (xs ys : List Action) : execute addr (xs ++ ys) k = execute addr xs (execute addr ys k) :=
  List.foldr_append

theorem execute_cons (a : Action) (xs : List Action) (s : State) :
    execute addr (a :: xs) k s = a.exec addr (execute addr xs k) s := rfl

theorem execute_nil : execute addr [] k = k := rfl

theorem branch_exec (h : Test (s.lookup addr) test b) :
    (Action.branch test no).exec addr k s = if b then some ⟨no,s.store⟩ else k s := by
  unfold Test at h
  rw [Action.exec, h]
  cases b <;> rfl

abbrev initial (store : Store) (r : IntRep) : State := State.enter [.fixed r] store

abbrev temp := Object.temp 0

def stage (store : Store) (r : IntRep) (n : Int) : State :=
  ⟨store,put (initial store r).locals 0 ⟨.fixed r,some n,true⟩⟩

theorem write_temp (n : Int) :
    (initial store r).write addr temp n = some (stage store r (represent r n)) := rfl

theorem stage_get (n : Int) :
    (stage store r n).lookup addr temp = some ⟨.fixed r,some n,true⟩ := rfl

theorem stage_eval (n : Int) :
    Eval ((stage store r n).lookup addr) (.load temp) (.fixed r) n := rfl

theorem assign_temp (h : Eval ((initial store r).lookup addr) x ty n) :
    (Action.assign temp x).exec addr k (initial store r) = k (stage store r (represent r n)) := by
  unfold Eval at h
  rw [Action.exec, h]
  rfl

def written (store : Store) (addr : Address) (dst : Place) (r : IntRep) (n : Int) :=
  put store (addr dst) ⟨.fixed r,some n,true⟩

def Writable (store : Store) (addr : Address) (dst : Place) (r : IntRep) :=
  ∃ v, store (addr dst) = some ⟨.fixed r,v,true⟩

/-- Ordinary store to an object of matching destination type. -/
theorem write_outer (h : Writable s.store addr dst r) (fit : InRange r n) :
    s.write addr (.outer dst) n = some {s with store := written s.store addr dst r n} := by
  obtain ⟨contents,get⟩ := h
  have eq : (CType.fixed r).convert n = n := represent_id r n fit
  simp [State.write,State.lookup,get,eq,written,guard]

def finish (store : Store) (addr : Address) (dst : Place) (r : IntRep) (yes no : String) : Option Int → Exit
  | none => ⟨no,store⟩
  | some n => ⟨yes,written store addr dst r n⟩

abbrev exitTo (label : String) : Continuation := fun s => some ⟨label,s.store⟩

theorem commit (available : Writable store addr dst r) (fit : InRange r n) :
    (Action.assign (.outer dst) (.load temp)).exec addr (exitTo yes) (stage store r n) =
      some ⟨yes,written store addr dst r n⟩ := by
  change ((stage store r n).write addr (.outer dst) n >>= exitTo yes) = _
  rw [write_outer available fit]
  rfl

def thenStage (store : Store) (r : IntRep) (no : String) (k : Continuation) : Compiler.Outcome → Option Exit
  | .undefined => none
  | .refused => some ⟨no, store⟩
  | .value v => k (stage store r v)

/-- Even a failing overflow builtin writes to its result pointer. The
    staged write disappears with the block's automatic storage. -/
theorem overflow_temp (op : Builtin) (hx : Eval ((initial store r).lookup addr) x tx a)
    (hy : Eval ((initial store r).lookup addr) y ty b) :
    (Action.overflow op x y temp no).exec addr k (initial store r) =
      thenStage store r no k (Compiler.overflow r (op.exact a b)) := by
  unfold Eval at *
  rw [Action.exec, hx, hy]
  let v := op.exact a b
  change (if some (represent r v) != some v then some (Exit.mk no store)
    else k (stage store r (represent r v))) = thenStage store r no k (Compiler.overflow r v)
  by_cases fit : InRange r v
  · simp [Compiler.overflow, fit, represent_id _ _ fit, thenStage]
  · have changed : represent r v ≠ v := fun h => fit (h ▸ represent_range r v)
    simp [Compiler.overflow, fit, changed, thenStage]

end ViveProofs.Renderer
