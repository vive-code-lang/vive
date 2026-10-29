import Init.Data.Array.Lemmas

/-! Move between caller slots and the callee's contiguous argument prefix. -/
namespace Vive.Values.CallSlots

@[inline] def gather [Inhabited α] (slots : Array α) (args : List Nat) : Array α :=
  args.foldl (fun out i => out.push slots[i]!) (Array.emptyWithCapacity args.length)

theorem gather_eq [Inhabited α] (slots : Array α) (args : List Nat) :
    (args.map (fun i => slots[i]!)).toArray = gather slots args := by
  unfold gather
  rw [← List.foldl_map (f := fun i => slots[i]!) (g := Array.push), List.foldl_push]
  simp [Array.emptyWithCapacity]

@[inline] def restore [Inhabited α] (saved : Array α) (args : List Nat) (returned : Array α) : Array α :=
  go args 0 saved
where
  go : List Nat → Nat → Array α → Array α
    | [], _, s => s
    | i :: rest, j, s => go rest (j + 1) (s.set! i returned[j]!)


theorem restore_eq [Inhabited α] (saved : Array α) (args : List Nat) (returned : Array α) :
    args.zipIdx.foldl (fun (s : Array α) (i,j) => s.set! i returned[j]!) saved =
      restore saved args returned := by
  have go (xs : List Nat) (j : Nat) (s : Array α) :
      (xs.zipIdx j).foldl (fun (s : Array α) (i,k) => s.set! i returned[k]!) s =
        restore.go returned xs j s := by
    induction xs generalizing j s with
    | nil => rfl
    | cons i rest ih => exact ih (j + 1) (s.set! i returned[j]!)
  exact go args 0 saved

end Vive.Values.CallSlots
