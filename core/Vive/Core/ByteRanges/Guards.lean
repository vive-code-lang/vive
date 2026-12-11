/-! Pair views with the later arguments that need a host overlap check. -/
namespace Vive.Core.ByteRanges

/-- Each formal gets one row. Its partners are the later formals that need
    an overlap check with it. -/
def guardRows (writes : α → Bool) : List α → List (α × List α)
  | [] => []
  | a :: rest =>
    (a, rest.filter fun b => writes a || writes b) :: guardRows writes rest

/-- A writer pairs with the entire suffix. A reader pairs with only its
    writers. Share both lists so preparing the rows takes linear space and
    time even when many pairs will be emitted. -/
private def suffixRows (writes : α → Bool) : List α → List α × List (α × List α)
  | [] => ([], [])
  | a :: rest =>
    let (writers, rows) := suffixRows writes rest
    let writer := writes a
    (if writer then a :: writers else writers, (a, if writer then rest else writers) :: rows)

private theorem suffixRows_eq (writes : α → Bool) (args : List α) :
    suffixRows writes args = (args.filter writes, guardRows writes args) := by
  induction args with
  | nil => rfl
  | cons a rest ih =>
    have all : rest.filter (fun _ => true) = rest := List.filter_eq_self.mpr (fun _ _ => rfl)
    cases h : writes a <;> simp [suffixRows, ih, guardRows, h, all]

private def sharedRows (writes : α → Bool) : List α → List (α × List α)
  | [] => []
  | [a] => [(a, [])]
  | a :: rest@(_ :: _) =>
    let (writers, rows) := suffixRows writes rest
    (a, if writes a then rest else writers) :: rows

@[csimp] private theorem guardRows_eq : @guardRows = @sharedRows := by
  funext α writes args
  match args with
  | [] | [_] => rfl
  | a :: b :: rest => exact (congrArg Prod.snd (suffixRows_eq writes (a :: b :: rest))).symm

/-- All per-view checks occur, and every pair containing a writer is checked. -/
theorem guardRows_iff (writes : α → Bool) (single : α → Prop) (pair : α → α → Prop)
    (args : List α) :
    (∀ row ∈ guardRows writes args, single row.1 ∧ ∀ b ∈ row.2, pair row.1 b) ↔
      (∀ a ∈ args, single a) ∧ args.Pairwise (fun a b => (writes a || writes b) → pair a b) := by
  induction args with
  | nil => simp [guardRows]
  | cons a rest ih =>
    simp only [guardRows, List.forall_mem_cons, List.mem_filter, List.pairwise_cons, ih]
    constructor
    · rintro ⟨⟨ha, checks⟩, singles, pairs⟩
      exact ⟨⟨ha, singles⟩, (fun b hb w => checks b ⟨hb,w⟩), pairs⟩
    · rintro ⟨⟨ha, singles⟩, checks, pairs⟩
      exact ⟨⟨ha, (fun b hb => checks b hb.1 hb.2)⟩, singles, pairs⟩

end Vive.Core.ByteRanges
