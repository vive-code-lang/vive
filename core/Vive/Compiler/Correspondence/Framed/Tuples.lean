-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Operands

/-! A tuple publishes the pre-assignment values of its right-hand
    sides. Direct scalar writes may implement this when none of their
    later sources has been overwritten. -/
namespace Vive.Compiler.Correspondence.Framed.Tuple

abbrev Copy := String × String
abbrev Store (α : Type) := String → α

private def touched (dst src : String) (written : List String) : List String :=
  if dst = src then written else dst :: written

def independent (written : List String) : List Copy → Bool
  | [] => true
  | (dst, src) :: rest => !written.contains src && independent (touched dst src written) rest

def put (s : Store α) (dst : String) (value : α) : Store α :=
  fun key => if dst = key then value else s key

def directly (s : Store α) : List Copy → Store α
  | [] => s
  | (dst, src) :: rest => directly (put s dst (s src)) rest

def staged (original s : Store α) : List Copy → Store α
  | [] => s
  | (dst, src) :: rest => staged original (put s dst (original src)) rest

private theorem direct_of (safe : independent written copies = true)
    (same : ∀ key ∉ written, s key = original key) : directly s copies = staged original s copies := by
  induction copies generalizing s written with
  | nil => rfl
  | cons head rest ih =>
    obtain ⟨dst, src⟩ := head
    simp only [independent, Bool.and_eq_true] at safe
    have now : s src = original src := same src (by simpa using safe.1)
    simp only [directly, staged, now]
    apply ih safe.2
    intro key old
    unfold touched at old
    unfold put
    by_cases id : dst = src
    · rw [if_pos id] at old
      split
      · rename_i dstKey
        rw [←id, dstKey]
      · exact same key old
    · rw [if_neg id, List.mem_cons] at old
      split
      · rename_i dstKey
        exact (old (.inl dstKey.symm)).elim
      · exact same key (fun h => old (.inr h))

theorem direct_eq_staged (s : Store α) (safe : independent [] copies = true) :
    directly s copies = staged s s copies :=
  direct_of safe (fun _ _ => rfl)

def simple : Surface.Expr → Read (Option String)
  | .literal _ n => pure (some (toString n))
  | .unary { text := "..", .. } (.literal _ 0) => pure (some "0")
  | .boolean _ b => pure (some (if b then "1" else "0"))
  | .name t => do
    let src ← name t.text
    if (← typeOf src) = some "word" then return some src
    return none
  | _ => pure none

def propose (dst : List String) (args : List Surface.Expr) :
    Read (Option {sources : List String // independent [] (dst.zip sources) = true}) := do
  if !Vive.allDistinct dst then return none
  let types ← dst.mapM typeOf
  if types.any (Option.any (· != "word")) then return none
  let values ← args.mapM simple
  let some sources := values.mapM id | return none
  if h : independent [] (dst.zip sources) then return some ⟨sources, h⟩
  return none

end Vive.Compiler.Correspondence.Framed.Tuple
