-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.Instructions
import Vive.Core.Native.Transfers.Return
import Vive.Core.Reference.Machine

/-! Vacant places have no observable value. Native storage need not
    clear them. The host supplies the interpretation of C lvalues. -/
namespace Vive.Core.Native
namespace Transfers
open Reference Reference.Machine

abbrev Store (α : Type) := α → Option Value

def Live (e : Emitter) (address : String → α) (cells : Store α) (slots : Slots) : Prop :=
  ∀ i : Nat, ∀ v, slots[i]? = some (some v) → cells (address (e.place i)) = some v

def Apart (e : Emitter) (address : String → α) (slots : Slots) (dst : Nat) :=
  ∀ i : Nat, ∀ v, slots[i]? = some (some v) → i ≠ dst → address (e.place i) ≠ address (e.place dst)

def write [DecidableEq α] (cells : Store α) (dest : α) (value : Option Value) : Store α :=
  fun location => if location = dest then value else cells location

def copy [DecidableEq α] (address : String → α) (cells : Store α) (op : PlaceMove) :=
  write cells (address op.destination) (cells (address op.source))

theorem copy_same [DecidableEq α] (address : String → α) (cells : Store α) (op : PlaceMove)
    (same : address op.source = address op.destination) : copy address cells op = cells := by
  funext loc
  by_cases hit : loc = address op.destination <;> simp [copy,write,same,hit]

variable {address : String → α} {cells : Store α} {e : Emitter} {pc : Nat} {s : Slots}

theorem Live.hide (live : Live e address cells s) (i : Nat) : Live e address cells (s.set! i none) := by
  intro j v seen
  by_cases eq : i = j
  · subst j
    by_cases inside : i < s.size <;> simp [Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds,inside] at seen
  · rw [Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_ne eq] at seen
    exact live j v seen

theorem Live.suspend (live : Live e address cells s) (xs : List Nat) : Live e address cells (moveArgs s xs) := by
  induction xs generalizing s with
  | nil => exact live
  | cons i rest ih => exact ih (live.hide i)

private theorem Live.put [DecidableEq α] (live : Live e address cells s) (apart : Apart e address s dst)
    (contents : Option Value) (logical : Option Value) (valid : ∀ v, logical = some v → contents = some v) :
    Live e address (write cells (address (e.place dst)) contents) (s.set! dst logical) := by
  intro i v hit
  by_cases same : dst = i
  · subst i
    by_cases inside : dst < s.size <;> simp [Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds,inside] at hit
    simpa [write] using valid _ hit
  · rw [Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_ne same] at hit
    simp [write,apart _ _ hit (Ne.symm same),live _ _ hit]

/-- A distinct live value cannot alias the writable destination. The
    consumed source itself may share storage with the destination. -/
theorem Live.moved [DecidableEq α] (live : Live e address cells s)
    (hit : e.proc.code[pc]? = some (.step (.move src dst) y z))
    (typed : e.typeAt src = .ok ty) (get : s[src]? = some (some v))
    (apart : Apart e address (s.set! src none) dst) :
    let op := e.placeMove ty src dst
    let slots := (s.set! src none).set! dst (some v)
    Instructions.emitOp e plans pc (.move src dst) y z mode gate narrow =
      .ok (op.render e.layout ++ " " ++ C.go y) ∧
    advance e.graph policy ⟨e.proc,pc,s⟩ stack m = .ok (.next ⟨e.proc,y,slots⟩ stack m) ∧
    Live e address (copy address cells op) slots := by
  refine ⟨?_,?_,(live.hide src).put apart _ _ (fun _ h => (live _ _ get).trans h)⟩
  · change (do
      let t ← e.typeAt src
      return (e.placeMove t src dst).render e.layout ++ " " ++ C.go y) = _
    rw [typed]; rfl
  · simp [advance,hit,runOp,liveAt,get,bind,Except.bind,pure,Except.pure]

/-- Explicit drop refers to the identical owned value, and may leave
    arbitrary bytes at its old address. The destructor is an ABI primitive. -/
theorem Live.dropped [DecidableEq α] (live : Live e address cells s)
    (hit : e.proc.code[pc]? = some (.step (.drop src) y z))
    (typed : e.typeAt src = .ok ty) (get : s[src]? = some (some v))
    (apart : Apart e address s src) (stale : Option Value) :
    Instructions.emitOp e plans pc (.drop src) y z mode gate narrow =
      .ok (e.disposeValue ty (e.place src) ++ " " ++ C.go y) ∧
    cells (address (e.place src)) = some v ∧
    advance e.graph policy ⟨e.proc,pc,s⟩ stack m = .ok (.next ⟨e.proc,y,s.set! src none⟩ stack (release v m)) ∧
    Live e address (write cells (address (e.place src)) stale) (s.set! src none) := by
  refine ⟨?_,live _ _ get,?_,live.put apart _ _ (by simp)⟩
  · change (do
      let t ← e.typeAt src
      return e.disposeValue t (e.place src) ++ " " ++ C.go y) = _
    rw [typed]; rfl
  · simp [advance,hit,runOp,liveAt,get,bind,Except.bind,pure,Except.pure]

theorem Live.vacated (live : Live e address cells s) (hit : e.proc.code[pc]? = some (.step op y z))
    (clear : op = .endLoans xs ∨ ∃ i, op = .clear i ∧ xs = [i]) :
    Instructions.emitOp e plans pc op y z mode gate narrow = .ok (C.go y) ∧
    advance e.graph policy ⟨e.proc,pc,s⟩ stack m = .ok (.next ⟨e.proc,y,moveArgs s xs⟩ stack m) ∧
    Live e address cells (moveArgs s xs) := by
  rcases clear with rfl | ⟨i,rfl,rfl⟩ <;>
    exact ⟨rfl,by simp [advance,hit,runOp,moveArgs,bind,Except.bind,pure,Except.pure],live.suspend _⟩

/-- Interpret writes through the actual addresses. Storage in a vacated
    output may contain arbitrary bytes after the call. -/
def publish [DecidableEq α] (e : Emitter) (address : String → α) (before stale : Store α)
    (plan : List Argument) (returned : Slots) : Store α := fun loc =>
  let placed := fun (x : Argument × Nat) => decide (address (e.place x.1.slot) = loc) && x.1.writes
  match plan.zipIdx.find? placed with
  | some (_,j) => returned[j]! <|> stale loc
  | none => before loc

private theorem search {p q : β → Bool} {xs : List β}
    (agree : ∀ x ∈ xs, p x = q x) : xs.find? p = xs.find? q := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.find?_cons,agree x (.head _),ih (fun a h => agree a (.tail _ h))]

/-- Only live caller places need separation from other writable actuals.
    The same slot may occur repeatedly. -/
theorem Live.published [DecidableEq α] (live : Live e address cells s)
    (apart : ∀ a ∈ plan, a.writes → Apart e address (leave s returned plan) a.slot) :
    Live e address (publish e address cells stale plan returned) (leave s returned plan) := by
  intro i v seen
  have eq : plan.zipIdx.find? (fun x => decide (address (e.place x.1.slot) = address (e.place i)) && x.1.writes) =
      plan.zipIdx.find? (fun (a,_) => a.slot == i && a.writes) := by
    apply search
    rintro ⟨a,j⟩ member
    by_cases put : a.writes
    · by_cases same : a.slot = i
      · simp [same]
      · have used := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp member)
        have away := apart a used put i v seen (Ne.symm same)
        simp [Ne.symm away,same]
    · simp [put]
  obtain ⟨room,result⟩ := Array.getElem?_eq_some_iff.mp seen
  have old : i < s.size := by simpa [leave] using room
  simp only [leave,Array.getElem_ofFn] at result
  simp only [publish,eq]
  cases h : plan.zipIdx.find? (fun (a,_) => a.slot == i && a.writes) with
  | none =>
    simp only [h] at result ⊢
    exact live i v (by rw [getElem?_pos s i old]; exact congrArg some result)
  | some x =>
    obtain ⟨a,j⟩ := x
    simp only [h] at result ⊢
    rw [result]
    rfl

end Transfers
end Vive.Core.Native

namespace Vive.Core.SlotRestore

/-- Loan returns are the exceptional payload edges in the analysis. Their
    native instructions leave every field of the descriptor untouched. -/
theorem loanStatement :
    Native.Instructions.emitOp e plans pc (.restore src loan extent elem edit) y n body gate fp fit =
      .ok (C.go y) := rfl

end Vive.Core.SlotRestore
