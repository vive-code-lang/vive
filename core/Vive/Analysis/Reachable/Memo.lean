-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Reachable.Fold
import Std.Data.HashSet.Lemmas

/-! A traversal can visit distinct witnesses of the same fact. Preserve
    discovery order while computing each shared expansion once. -/
namespace Vive.Analysis.Reachable

variable {α κ : Type} [BEq α] [Hashable α] [LawfulBEq α] [BEq κ] [Hashable κ] [LawfulBEq κ]

namespace Memo

def Agrees (key : α → κ) (next : α → Except String (List α)) :=
  ∀ a b, key a = key b → next a = next b

structure Seen (facts : List α) where
  set : Std.HashSet α
  exact : ∀ f, set.contains f = facts.contains f

def Seen.add {fs : List α} (seen : Seen fs) (f : α) : Seen (f :: fs) :=
  ⟨seen.set.insert f, fun x => by
    by_cases same : f = x <;> simp [Std.HashSet.contains_insert,List.contains_cons,seen.exact,same,Ne.symm]⟩

abbrev Expanded (key : α → κ) (next : α → Except String (List α)) (k : κ) :=
  { children : List α // ∀ f, key f = k → next f = .ok children }

abbrev Traversal (next : α → Except String (List α)) (pending visited : List α) :=
  { out : Except String (List α) // ∀ fs, out = .ok fs → Scan next pending visited fs }

variable (key : α → κ) (next : α → Except String (List α)) (agree : Agrees key next)

@[inline] def expand (f : α) (cache : Std.DHashMap κ (Expanded key next)) :
    Except String (Expanded key next (key f) × Std.DHashMap κ (Expanded key next)) := do
  let k := key f
  if let some saved := cache.get? k then return (saved,cache)
  match h : next f with
  | .error err => throw err
  | .ok children =>
    let item : Expanded key next k := ⟨children,fun _ same => (agree _ _ same).trans h⟩
    return (item,cache.insert k item)

@[specialize key next] def walk (pending visited : List α) (seen : Seen visited)
    (cache : Std.DHashMap κ (Expanded key next)) : Option (Traversal next pending visited) := do
  match pending with
  | [] => return ⟨.ok visited.reverse,fun _ h => by cases h; exact .finish⟩
  | f :: rest =>
    if known : seen.set.contains f then
      let tail ← walk rest visited seen cache
      return ⟨tail.val,fun fs ok => .skip ((seen.exact f) ▸ known) (tail.property fs ok)⟩
    else
      match expand key next agree f cache with
      | .error err => return ⟨.error err,fun _ impossible => by cases impossible⟩
      | .ok (value,cache) =>
        let tail ← walk (value.val ++ rest) (f :: visited) (seen.add f) cache
        return ⟨tail.val,fun fs ok => .visit ((seen.exact f) ▸ Bool.eq_false_iff.mpr known)
          (value.property f rfl) (tail.property fs ok)⟩
partial_fixpoint

@[inline] def start (roots : List α) : Traversal next roots [] :=
  (walk key next agree roots [] ⟨{},fun _ => by simp⟩ {}).getD
    ⟨.error "",fun _ h => by cases h⟩

end Memo

/-- The key controls memoization only. The visited set distinguishes every
    input value, including multiple witnesses with the same key. -/
@[inline] def memoFromRoots (roots : List α) (key : α → κ)
    (next : α → Except String (List α)) (agree : Memo.Agrees key next) : Except String (List α) :=
  (Memo.start key next agree roots).val

end Vive.Analysis.Reachable
