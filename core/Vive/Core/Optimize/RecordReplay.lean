import Vive.Core.IR.Program

/-! Entry words that determine the state after one successful record. -/
namespace Vive.Core.RecordReplay

structure Write where
  pc : Nat
  dst : Nat
  reads : List Nat

def registers (args : List Arg) : List Nat :=
  args.filterMap fun | .reg i => some i | .lit _ => none

/-- Word inputs needed when a demanded destination is overwritten. -/
def beforeWrite (dst : Nat) (reads live : List Nat) :=
  reads.foldr List.insert (live.filter (· != dst))

theorem mem_beforeWrite {i dst : Nat} {reads live : List Nat} :
    i ∈ beforeWrite dst reads live ↔ i ∈ reads ∨ i ∈ live ∧ i ≠ dst := by
  induction reads with
  | nil => simp [beforeWrite]
  | cons a rest ih => simpa [beforeWrite,or_assoc] using
      (show i = a ∨ i ∈ beforeWrite dst rest live ↔
        i = a ∨ i ∈ rest ∨ i ∈ live ∧ i ≠ dst by rw [ih])

/-- The list is in reverse program order. An item's inputs are needed
    only if a later observation needs its output. -/
def selectWrites (dst : α → Nat) (reads : α → List Nat) (live : List Nat) : List α → List α
  | [] => []
  | op :: rest =>
    if dst op ∈ live then op :: selectWrites dst reads (beforeWrite (dst op) (reads op) live) rest
    else selectWrites dst reads live rest

theorem selectWrites_sublist (dst : α → Nat) (reads : α → List Nat) (live : List Nat) (ops : List α) :
    (selectWrites dst reads live ops).Sublist ops := by
  induction ops generalizing live with
  | nil => exact .slnil
  | cons op rest ih =>
    by_cases keep : dst op ∈ live
    · simpa [selectWrites,keep] using List.Sublist.cons₂ op (ih (beforeWrite (dst op) (reads op) live))
    · simpa [selectWrites,keep] using List.Sublist.cons op (ih live)

def Write.before (w : Write) (live : List Nat) : List Nat :=
  if w.dst ∈ live then beforeWrite w.dst w.reads live else live

/-- The last assignment is first in `writes`, so this follows uses back to
    the start of the row. Pure calculations with dead results do not add uses. -/
def inputs (writes : List Write) (live : List Nat) : List Nat :=
  writes.foldl (fun need w => w.before need) live

def replayable (writes : List Write) (cursor : Nat) : Bool :=
  let changed := writes.map Write.dst
  (inputs writes changed).all fun i => i == cursor || !changed.contains i

end Vive.Core.RecordReplay
