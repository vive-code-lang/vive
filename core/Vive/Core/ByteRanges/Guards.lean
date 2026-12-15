/-! Pair views with the later arguments that need a host overlap check. -/
namespace Vive.Core.ByteRanges

/-- Each formal gets one row. Its partners are the later formals that need
    an overlap check with it. -/
def guardRows (writes : α → Bool) : List α → List (α × List α)
  | [] => []
  | a :: rest =>
    (a, rest.filter fun b => writes a || writes b) :: guardRows writes rest

/-- Readers pair with the remaining writers. Writers pair with every
    later formal. Share both suffixes while walking in declaration order. -/
private def sharedRows (writes : α → Bool) (args : List α) :=
  go args (args.filter writes) []
where
  go (args writers : List α) (rows : List (α × List α)) : List (α × List α) :=
    match args with
    | [] => rows.reverse
    | a :: rest =>
      if writes a then go rest writers.tail ((a,rest) :: rows)
      else go rest writers ((a,writers) :: rows)

@[csimp] private theorem guardRows_eq : @guardRows = @sharedRows := by
  funext α writes args
  have walk (rows) : sharedRows.go writes args (args.filter writes) rows =
      rows.reverse ++ guardRows writes args := by
    induction args generalizing rows with
    | nil => simp [sharedRows.go,guardRows]
    | cons a rest ih =>
      cases h : writes a <;> simp [sharedRows.go,guardRows,h,ih]
      exact (List.filter_eq_self.mpr (fun _ _ => rfl)).symm
  simpa [sharedRows] using (walk []).symm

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
