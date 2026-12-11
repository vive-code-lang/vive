import Init.Data.Array.Lemmas
import Vive.Analysis.Indexed

/-! Move between caller slots and the callee's contiguous argument prefix. -/
namespace Vive.Core.CallSlots

/-- Formals can read whole slots or projected fields from the caller. -/
@[inline] def gatherFrom (read : Nat → α) (args : List Nat) : Array α :=
  args.foldl (fun out i => out.push (read i)) (Array.emptyWithCapacity args.length)

theorem gatherFrom_eq (read : Nat → α) (args : List Nat) :
    (args.map read).toArray = gatherFrom read args := by
  unfold gatherFrom
  rw [← List.foldl_map (f := read) (g := Array.push), List.foldl_push]
  simp [Array.emptyWithCapacity]

@[inline] def gather [Inhabited α] (slots : Array α) (args : List Nat) : Array α :=
  gatherFrom (fun i => slots[i]!) args

theorem gather_eq [Inhabited α] (slots : Array α) (args : List Nat) :
    (args.map (fun i => slots[i]!)).toArray = gather slots args :=
  gatherFrom_eq _ _

@[inline] def restore [Inhabited α] (saved : Array α) (args : List Nat) (returned : Array α) : Array α :=
  Analysis.Indexed.foldl args saved fun rows j i => rows.set! i returned[j]!

theorem restore_eq [Inhabited α] (saved : Array α) (args : List Nat) (returned : Array α) :
    args.zipIdx.foldl (fun (s : Array α) (i,j) => s.set! i returned[j]!) saved =
      restore saved args returned := rfl

end Vive.Core.CallSlots
