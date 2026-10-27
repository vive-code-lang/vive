import Lean.Elab.Tactic.Omega
import Vive.Values.Reference.Operations

namespace Vive.Std.BTreeInto

/-- The smallest nonempty degree-five tree has one key at height one.
    Each further level has at least five children per non-root internal node. -/
def minEntries : Nat → Nat
  | 0 => 0
  | 1 => 1
  | h+2 => 5 * minEntries (h+1) + 4

private theorem enough_large (h : Nat) : 4*(h+2) ≤ minEntries (h+2) := by
  induction h with
  | zero => decide
  | succ h ih =>
    change 4*(h+1+2) ≤ 5*minEntries (h+2) + 4
    omega

/-- The existing link allocation is at least four words and at least the
    number of live entries. Each word pair represents one ancestor. -/
theorem both_spines_fit (reserved : 4 ≤ cap) (occupied : minEntries h ≤ cap) :
    2*h ≤ cap/2 ∧ cap/2 + 2*h ≤ cap := by
  have enough : 4*h ≤ cap := by
    cases h with
    | zero => omega
    | succ h => cases h with
      | zero => omega
      | succ h => exact Nat.le_trans (enough_large h) occupied
  omega

theorem disjoint_frames (reserved : 4 ≤ cap) (occupied : minEntries h ≤ cap)
    (first : i < 2*h) (last : j < 2*h) : i < cap/2+j ∧ cap/2+j < cap := by
  have halves := both_spines_fit reserved occupied
  omega

def remains (n front back k : Nat) : Prop := front ≤ k ∧ k < n-back
def nextRank (n front back : Nat) (reverse : Bool) := if reverse then n-(back+1) else front

/-- Unique resident slots plus the remaining count suffice to stop two
    independently advanced spines before either can transfer the same slot twice. -/
theorem transfer_exact (id : Nat → Nat) (unique : ∀ {a b}, id a = id b → a = b)
    (open_ : front+back < n) (reverse : Bool) :
    let chosen := nextRank n front back reverse
    remains n front back chosen ∧ ∀ k,
      remains n (if reverse then front else front+1) (if reverse then back+1 else back) k ↔
        remains n front back k ∧ id k ≠ id chosen := by
  have different : ∀ a b, id a ≠ id b ↔ a ≠ b :=
    fun a b => ⟨fun neq eq => neq (congrArg id eq), fun neq eq => neq (unique eq)⟩
  cases reverse <;> simp only [nextRank,remains,Bool.false_eq_true,if_false,if_true,different]
  all_goals constructor
  all_goals first | (intro k; constructor <;> intro passed <;> omega) | (constructor <;> omega)

theorem fused (done : front+back = n) : ¬ remains n front back k := by
  unfold remains
  omega

/-- Initialization reserves at least four entries. Growth can enlarge the node
    owner even when a later link or entry reservation refuses. Both stores for
    empty reuse and the entire first node the next split may allocate fit. -/
theorem reset_words_fit {cap words : Nat} (reserved : 4 ≤ cap)
    (retained : (cap/4 + 3)*20 ≤ words) : 20 < words ∧ 30 < words ∧ 40+20 ≤ words := by
  omega

open Vive.Values Vive.Values.Reference

/-- The exact count used by empty recovery is the checked Reference operation's
    result. Reading it changes neither the indexed storage nor the allocator. -/
theorem remaining_count {cells : Array (Option Value)}
    (resident : readIndexed s arr = .ok (n,cells)) :
    runOp policy s mem (.slen dst arr) =
      .ok ⟨true,s.set! dst (some (.word n.toUInt64)),mem⟩ := by
  simp [runOp, resident, bind, Except.bind, pure, Except.pure]

/-- Each successful consuming take transfers the original resident value,
    vacates only its chosen index and decrements the count without allocating. -/
theorem take_resident {cells : Array (Option Value)}
    (resident : readIndexed s arr = .ok (n+1,cells)) (key : readArg s idx = .ok i)
    (occupied : cells[i.toNat]?.join = some value) :
    runOp policy s mem (.stake arr idx dst) =
      .ok ⟨true,(s.set! arr (some (.indexed n (cells.set! i.toNat none)))).set! dst value,mem⟩ := by
  change cells[i.toNat]?.bind id = some value at occupied
  simp [runOp, resident, key, occupied, bind, Except.bind, pure, Except.pure]

/-- The same nonempty descriptor that refuses storage release preserves its
    entire slot frame and allocator, even with holes in the table. -/
theorem refuse_release {cells : Array (Option Value)}
    (resident : liveAt s arr = .ok (.indexed (n+1) cells)) :
    runOp policy s mem (.releaseEmpty arr) = .ok ⟨false,s,mem⟩ := by
  simp [runOp, resident, bind, Except.bind, pure, Except.pure]

/-- Resetting a reachable header word keeps both its owner identity and memory
    accounting. Its neighbors retain their previous contents. -/
theorem reset_header {ownerId : Nat} {cells : Array UInt64} (owner : liveAt s arr = .ok (.owner ownerId cells))
    (inside : i.toNat < cells.size) :
    runOp policy s mem (.store arr (.lit i) (.lit 0)) =
      .ok ⟨true,s.set! arr (some (.owner ownerId (cells.set! i.toNat 0))),mem⟩ := by
  simp [runOp, readArg, owner, Nat.not_le_of_lt inside, bind, Except.bind, pure, Except.pure]

/-- The unreserved representation succeeds under any allocator-denial policy.
    The reference machine issues an identity for a zero-length owner but leaves
    both allocation attempts and held capacity unchanged. -/
theorem zero_owner : runOp policy s mem (.alloc dst (.lit 0)) =
    .ok ⟨true,s.set! dst (some (.owner mem.owners #[])),{ mem with owners := mem.owners+1 }⟩ := by
  rfl

theorem zero_indexed : runOp policy s mem (.sinit dst (.lit 0)) =
    .ok ⟨true,s.set! dst (some (.indexed 0 #[])),mem⟩ := by
  rfl

theorem release_drained {cells : Array (Option Value)}
    (empty : liveAt s arr = .ok (.indexed 0 cells)) :
    runOp policy s mem (.releaseEmpty arr) =
      .ok ⟨true,s.set! arr none,{ mem with held := mem.held - cells.size }⟩ := by
  simp [runOp, empty, bind, Except.bind, pure, Except.pure]

end Vive.Std.BTreeInto
