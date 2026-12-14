-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Correspondence
import Vive.Core.Native.ObjectC.Machine.Replacement
import Vive.Core.Native.ObjectC.Machine.Change

namespace Vive.Core.Native.ObjectC.Machine
open Reference
open C.Objects (View Assignment)
open C.Objects.Machine (Datum Bases)
variable {ctx : Scope} {base : Bases} {m : Memory} {c : Cells} {slots : Slots}

theorem Store.published (h : Match ctx base m slots c) (valid : ctx.object op) (shape : Inspectable op)
    (place : ctx.home op.destination = some p) (raw : Assignment Datum) (seen : Published op x (raw.map f))
    (run : runOp policy slots m (.object op) = .ok ⟨true,slots.set! op.destination (some x),m⟩) :
    Holds ctx.alignments base m (ctx.kind op.destination) x (C.Objects.Machine.published ctx.vars p raw) := by
  cases raw with
  | array xs => cases seen; contradiction
  | inline data =>
    cases seen with
    | @loaded _ s _ _ _ _ width image =>
      exact loaded place valid.2.1 width image
  | descriptor d =>
    cases seen with
    | @whole _ _ dst src descriptor =>
      have fit : dst < slots.size := h.width.symm ▸ Nat.lt_of_lt_of_le (Scope.bound place) h.fits
      have result : (slots.set! dst (some x))[dst]! = some x := by
        simp [CallInventory.value_eq_join,fit]
      have view := valid.2
      cases kind : ctx.kind src <;> rw [kind] at view <;> try contradiction
      simp only [ObjectOp.destination,valid.1,kind]
      cases descriptor with
      | window =>
        have seen := Interleaving.Objects.reborrowed run result
        rw [CallInventory.value_eq_join] at seen
        exact .view (h.resident kind (occupiedCells.full seen))
      | span | slice =>
        obtain ⟨_,seen,same⟩ := Interleaving.Objects.reborrowedValue run result
        rw [CallInventory.value_eq_join] at seen
        obtain ⟨_,_,held⟩ := h.has (Scope.named kind) (occupiedCells.full seen)
        rw [kind] at held
        cases held
        cases same
    | @window dst src off count layout =>
      have within := (Interleaving.Objects.viewed run).narrowed
      simp only [ObjectOp.destination,valid.2.1]
      exact .view (h.derived (Scope.bound place) valid.1 valid.2.1 within)
    | @projected dst src arg pr =>
      have within := (Interleaving.Objects.selected run shape.2.2).narrowed
      simp only [ObjectOp.destination,valid.2.1]
      exact .view (h.derived (Scope.bound place) valid.1 valid.2.1 within)

/-- Live storage of a suspended caller stays allocated for its
    full extent, even if the callee edits the contents. -/
def Keeps (as : Requirements) (m next : Memory) :=
  ∀ {ctx base s c} {_same : ctx.alignments = as}, Match ctx base m s c → Match ctx base next s c

theorem Keeps.refl (m : Memory) : Keeps as m m := fun ok => ok

def Follows (ctx : Scope) (base : Bases) (m : Memory) (old : Cells) (dst : Option Nat) (effect : Effect) (yes no : String)
    (result : Option C.Objects.Machine.Status) :=
  ∃ vals, result = some (.running ⟨if effect.ok then yes else no,vals,effect.mem.regions⟩) ∧
    Match ctx base effect.mem effect.slots vals ∧ Keeps ctx.alignments m effect.mem ∧ Change old dst none vals

theorem Store.result (h : Match ctx base m slots c) (valid : ctx.object op) (shape : Inspectable op)
    (run : runOp policy slots m (.object op) = .ok effect) (out : C.Objects.Exit Datum)
    (matches_ : Matches ctx.homes yes no slots m op effect (out.map f)) :
    Follows ctx base m c (some op.destination) effect yes no ((C.Objects.Machine.publish ctx.vars c out).map .running) := by
  generalize eq : out.map f = native at matches_
  cases matches_ with
  | refused =>
    rw [C.Objects.Exit.empty eq]
    exact ⟨c,rfl,h,id,.same⟩
  | store =>
    rw [C.Objects.Exit.empty eq]
    exact ⟨c,rfl,h.modified h rfl valid.1 run,fun {_ _ _ _ eq} ok => ok.modified h eq valid.1 run,.same⟩
  | publish place item =>
    obtain ⟨v,mapped,rfl⟩ := C.Objects.Exit.full eq
    rw [←mapped] at item
    have held := h.published valid shape place v item run
    refine ⟨_,?_,h.updated (Scope.bound place) held,id,.set (assignedObject v)⟩
    simp only [C.Objects.Machine.publish,C.Objects.Machine.install,C.Objects.assign,h.set place,bind,pure,Option.bind,if_true]
    rfl

end Vive.Core.Native.ObjectC.Machine
