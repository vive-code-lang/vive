import Init.Data.Array.Lemmas
import Vive.Analysis.Indexed

/-! Move between caller slots and the callee's contiguous argument prefix. -/
namespace Vive.Core.CallSlots

@[inline] def gather [Inhabited α] (slots : Array α) (args : List Nat) : Array α :=
  args.foldl (fun out i => out.push slots[i]!) (Array.emptyWithCapacity args.length)

theorem gather_eq [Inhabited α] (slots : Array α) (args : List Nat) :
    (args.map (fun i => slots[i]!)).toArray = gather slots args := by
  unfold gather
  rw [← List.foldl_map (f := fun i => slots[i]!) (g := Array.push), List.foldl_push]
  simp [Array.emptyWithCapacity]

@[inline] def restore [Inhabited α] (saved : Array α) (args : List Nat) (returned : Array α) : Array α :=
  Analysis.Indexed.foldl args saved fun rows j i => rows.set! i returned[j]!

theorem restore_eq [Inhabited α] (saved : Array α) (args : List Nat) (returned : Array α) :
    args.zipIdx.foldl (fun (s : Array α) (i,j) => s.set! i returned[j]!) saved =
      restore saved args returned := rfl

end Vive.Core.CallSlots
