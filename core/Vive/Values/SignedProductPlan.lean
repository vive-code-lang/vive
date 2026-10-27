import Vive.Values.RangeFacts

/-! A signed byte or halfword expanded by Core's arithmetic shift remains a
    full Core word. Keep that fact across joins until the word is replaced. -/
namespace Vive.Values.SignedProduct

abbrev Facts := List Nat

def literalFits (v : UInt64) : Bool :=
  v.toNat < 32768 || 2^64-32768 ≤ v.toNat

def known (f : Facts) : Arg → Bool
  | .reg i => f.contains i
  | .lit v => literalFits v

def join (a b : Facts) : Facts := a.filter b.contains

def preserve (op : Op) (ok : Bool) (f : Facts) : Facts :=
  ((Range.writtenSlots ok op).map fun changed => f.filter fun i => !changed.contains i).getD []

def transfer (op : Op) (ok : Bool) (f : Facts) : Facts :=
  let kept := preserve op ok f
  match op with
  | .bin (.ashr .u8) d .. | .bin (.ashr .u16) d .. => kept.insert d
  | .set d a => if known f a then kept.insert d else kept
  | _ => kept

def edges (p : CheckedProc) (pc : Nat) (f : Facts) : List (Nat × Facts) :=
  (p.code[pc]?).elim [] fun instr => instr.mapEdges f (fun ok op => transfer op ok f)

structure Certificate (p : CheckedProc) where
  table : Array (Option Facts)
  closed : Optimize.forward p.code.size [] join (edges p) = some table

abbrev Plan (p : CheckedProc) := Option (Certificate p)

def Plan.admits (plan : Plan p) (pc : Nat) (a b : Arg) : Bool :=
  plan.any fun c => (c.table[pc]?).join.any fun f => known f a && known f b

/-- Most procedures do not multiply expanded signed words and need no table. -/
def analyze (p : CheckedProc) : Plan p := Id.run do
  unless p.code.any (fun | .step (.bin .mul ..) .. => true | _ => false) do return none
  unless p.code.any (fun | .step (.bin (.ashr .u8) ..) .. | .step (.bin (.ashr .u16) ..) .. => true | _ => false) do
    return none
  match closed : Optimize.forward p.code.size [] join (edges p) with
  | some table => return some ⟨table,closed⟩
  | none => return none

end Vive.Values.SignedProduct
