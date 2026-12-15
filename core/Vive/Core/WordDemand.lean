import Vive.Certification.Traversal
import Vive.Core.StoredWordPlan
import Vive.Core.LowWord.Rules

/-! A native local can keep its low 32 bits if every consumer either uses
    only those bits or reads the word at a point where its upper bits are zero. -/
namespace Vive.Core

/-- A word stored in a private local, beyond the formal arguments. -/
abbrev LocalWord (p : CheckedProc) (i : Nat) : Prop :=
  p.decl.args.length ≤ i ∧ (p.decl.locals[i-p.decl.args.length]?).any (·.ty == .word)

namespace WordDemand

inductive Need where
  | full
  | result (slot : Nat)
  deriving Inhabited

/-- A missing operand in this list needs only the low word. Shift counts use
    at most six low bits, even when the full shifted value is observed. -/
def reads : Op → Option (List (Arg × Need))
  | .set dst a => some [(a, .result dst)]
  | .bin f dst a b =>
    if LowWord.masked f a b || LowWord.signedLow f then some []
    else if LowWord.modular f then some [(a, .result dst), (b, .result dst)]
    else match f with
      | .shl => some [(a, .result dst)]
      | .shr | .ashr _ => some [(a, .full)]
      | _ => some [(a, .full), (b, .full)]
  | .divmod _ _ a b | .cmp _ a b => some [(a, .full), (b, .full)]
  | .select _ dst a b yes no => some [(a, .full), (b, .full), (yes, .result dst), (no, .result dst)]
  | .byteLoad _ _ index _ | .octetLoad _ _ index _ => some [(index, .full)]
  | .byteStore _ index value _ => some [(index, .full), (value, .full)]
  | .countZeros _ _ a => some [(a, .full)]
  | .len .. | .octetFind .. | .clear _ => some []
  | _ => none

abbrev Mask := Array Bool

def narrow (mask : Mask) (i : Nat) := (mask[i]?).getD false
def fits (bounds : StoredWord.Plan p) (pc i : Nat) :=
  (bounds.bound? pc i).any (· < 2^32)

def permitted (mask : Mask) (bounds : StoredWord.Plan p) (pc : Nat) : Arg × Need → Bool
  | (.lit _, _) => true
  | (.reg i, need) => !narrow mask i || fits bounds pc i || match need with
    | .full => false
    | .result dst => narrow mask dst

def valid (mask : Mask) (bounds : StoredWord.Plan p) (pc : Nat) : Instr → Bool
  | .step op .. => (reads op).any fun uses => uses.all (permitted mask bounds pc)
  | _ => true

/-- Check the same width choices at every instruction, whether proposed
    by the optimizer or recovered from a rendered worker. -/
abbrev ValidMask (mask : Mask) (bounds : StoredWord.Plan p) : Prop :=
  Certification.Every p.code fun pc ins => valid mask bounds pc ins

private structure Graph where
  wide : Mask
  work : List Nat
  sources : Array (List Nat)

private def Graph.keep (g : Graph) (slot : Nat) : Graph :=
  if narrow g.wide slot then g else
    { g with wide := g.wide.setIfInBounds slot true, work := slot :: g.work }

private def Graph.keepArg (g : Graph) : Arg → Graph
  | .reg i => g.keep i
  | .lit _ => g

private def Graph.add (g : Graph) (bounds : StoredWord.Plan p) (pc : Nat) : Arg × Need → Graph
  | (.lit _, _) => g
  | (.reg src, need) =>
    if fits bounds pc src then g else match need with
    | .full => g.keep src
    | .result dst =>
      if src == dst then g else
        {g with sources := g.sources.setIfInBounds dst (src :: (g.sources[dst]?).getD [])}

private def Graph.close : Nat → Graph → Option Mask
  | fuel, g => match g.work with
    | [] => some g.wide
    | dst :: work => match fuel with
      | 0 => none
      | more+1 =>
        let next := ((g.sources[dst]?).getD []).foldl Graph.keep {g with work}
        Graph.close more next

private def proposal (p : CheckedProc) (bounds : StoredWord.Plan p) : Option Mask := do
  -- A full read needs a range proof. A low-bit consumer supplies its
  -- own evidence. Neither depends on how the loop count was computed.
  guard (bounds.isSome || p.code.any fun
    | .step (.bin f _ a b) .. => LowWord.signedLow f || LowWord.masked f a b
    | _ => false)
  let size := p.decl.slots.length
  let mut g : Graph := ⟨Array.replicate size false, [], Array.replicate size []⟩
  for i in [0:p.decl.args.length] do g := g.keep i
  for pc in [0:p.code.size] do
    if let .step op .. := p.code[pc]! then
      let uses ← reads op
      -- Leave addresses, comparisons and word-shift counts in their native carrier.
      -- A word shift already consumes only six count bits. Truncating an arithmetic
      -- count first can hide its relation to other uses of the original word from LLVM.
      match op with
      | .byteLoad _ _ index _ | .byteStore _ index _ _ => g := g.keepArg index
      | .cmp _ a b => g := (g.keepArg a).keepArg b
      | .bin .shl _ _ count | .bin .shr _ _ count | .bin (.ashr .u64) _ _ count => g := g.keepArg count
      | _ => pure ()
      g := uses.foldl (fun partialGraph use => partialGraph.add bounds pc use) g
  g.close size

/-- Slot choices apply only to private word locals. -/
@[inline] def localMask (p : CheckedProc) (pick : Nat → Bool) : Mask :=
  let n := p.decl.args.length
  Array.replicate n false ++ p.decl.locals.toArray.mapIdx fun j slot => slot.ty == .word && pick (n+j)

theorem localMask_formal (formal : i < p.decl.args.length) : narrow (localMask p pick) i = false := by
  simp [narrow,localMask,Array.getElem?_append_left,formal]

theorem narrow_localMask : narrow (localMask p pick) i ↔ LocalWord p i ∧ pick i := by
  by_cases formal : i < p.decl.args.length
  · simp [localMask_formal formal,LocalWord,Nat.not_le.mpr formal]
  have outside := Nat.le_of_not_gt formal
  have idx : (Array.replicate p.decl.args.length false).size ≤ i := by simpa using outside
  simp only [narrow,localMask,Array.getElem?_append_right idx,Array.size_replicate,
    Array.getElem?_mapIdx,List.getElem?_toArray,Nat.add_sub_of_le outside,LocalWord,outside,true_and]
  cases p.decl.locals[i-p.decl.args.length]? <;> simp

structure Certificate (p : CheckedProc) (bounds : StoredWord.Plan p) where
  mask : Mask
  privateLocals : ∃ pick, mask = localMask p pick
  checked : ValidMask mask bounds

def analyze (p : CheckedProc) (bounds : StoredWord.Plan p) : Option (Certificate p bounds) := do
  let wide ← proposal p bounds
  let mask := localMask p fun i => !narrow wide i
  if proof : ValidMask mask bounds then
    some ⟨mask,⟨_,rfl⟩,proof⟩
  else none

def Certificate.locals (c : Certificate p bounds) :=
  (List.range c.mask.size).filter (narrow c.mask)

end WordDemand
end Vive.Core

