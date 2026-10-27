import Vive.Values.Compaction.Cursor

open Vive.Values

namespace HeapRoot

/-- Opening a nonempty root leaves exactly its former position vacant. -/
theorem take_root (root : α) (xs : List α) :
    (Compaction.start (root :: xs).toArray).next =
      some (root, { kept := #[], holes := 1, unread := xs }) := by
  simp [Compaction.start, Compaction.next]

/-- Replacing the root leaves every other resident in its original position,
    before the ordinary heap sift. -/
theorem replace_root (root : α) (xs : List α) :
    let openRoot : Compaction α := ⟨#[], 1, xs⟩
    (openRoot.keep root >>= Compaction.close) = some (root :: xs).toArray := by
  simp [Compaction.keep, Compaction.close, Compaction.finish, Compaction.contents]

theorem pop_singleton (root : α) :
    let openRoot : Compaction α := ⟨#[], 1, []⟩
    (Compaction.start #[root]).next = some (root, openRoot) ∧
      openRoot.nextBack = none ∧ openRoot.close = some #[] := by
  simp [Compaction.start, Compaction.next, Compaction.nextBack, Compaction.close,
    Compaction.finish, Compaction.contents]

/-- On removal the former last element takes the root vacancy; the middle
    elements retain their order until the heap sift. -/
theorem pop_root (mid : List α) (last : α) :
    let openRoot : Compaction α := ⟨#[], 1, mid ++ [last]⟩
    (do let (x, rest) ← openRoot.nextBack
        let filled ← rest.keep x
        filled.close) = some (last :: mid).toArray := by
  simp [Compaction.nextBack, Compaction.keep, Compaction.close, Compaction.finish,
    Compaction.contents, List.getLast?_concat, List.dropLast_concat]

end HeapRoot
