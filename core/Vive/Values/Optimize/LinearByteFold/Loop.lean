import Vive.Values.SlotUse

/-! Recognition of checked byte-fold loops. -/

namespace Vive.Values.LinearByteFold

inductive Source where
  | call (name : String)
  | literal (table : WordTable)

structure Loop where
  head : Nat
  view : Nat
  index : Nat
  state : Nat
  bound : Arg
  source : Source
  finish : Option Nat

private def lookup? : Op → Option (Nat × Source)
  | .call name [] [arg] [] => some (arg, .call name)
  | .lookup arg table => some (arg, .literal table)
  | _ => none

private def pair (x y a b : Nat) : Bool :=
  (x == a && y == b) || (x == b && y == a)

private structure LoopGuard where
  index : Nat
  bound : Arg
  again : Nat
  finish : Nat

private def guard? : Option Instr → Option LoopGuard
  | some (.step (.cmp .eq (.reg i) limit) finish again) => some ⟨i,limit,again,finish⟩
  | some (.step (.cmp .lt (.reg i) limit) again finish) => some ⟨i,limit,again,finish⟩
  | _ => none

/-- Follow only the successful successors. The block guard proves the read
    in bounds, and a materialized table accepts every masked lookup index. -/
def find? (p : CheckedProc) (head : Nat) : Option Loop := do
  let entry := guard? p.code[head]?
  let first := (entry.map (·.again)).getD head
  let .step (.byteLoad octet view (.reg read) .u8) mix _ ← p.code[first]? | none
  let .step (.bin .xor key (.reg left) (.reg right)) mask _ ← p.code[mix]? | none
  let .step (.bin .band masked (.reg original) (.lit byteMask)) lookup _ ← p.code[mask]? | none
  let .step op shift _ ← p.code[lookup]? | none
  let (actual, source) ← lookup? op
  let .step (.bin .shr state (.reg previous) (.lit bits)) combine _ ← p.code[shift]? | none
  let .step (.bin .xor dst (.reg a) (.reg b)) bump _ ← p.code[combine]? | none
  let .step (.bin .add pos (.reg posIn) (.lit stride)) back _ ← p.code[bump]? | none
  let test ← match entry with
    | some test => do
      let .jump target ← p.code[back]? | none
      guard (target == head)
      pure test
    | none => do
      let test ← guard? p.code[back]?
      guard (test.again == head)
      pure test
  let index := test.index
  let bound := test.bound
  let changed := [index,state,octet,key]
  guard (index == read && index == pos && pos == posIn && stride == 1 &&
    pair left right state octet && masked == key && original == key && actual == key &&
    byteMask == 255 && bits == 8 && previous == state && dst == state && pair a b state key &&
    (view :: changed).Nodup && changed.all (fun i => bound != .reg i) &&
    p.decl.args.length ≤ octet && p.decl.args.length ≤ key &&
    (p.decl.slots[view]?).any (fun v => v.ty == .bytes || v.ty == .mutbytes))
  -- Scratch occurs only in this sequence. Require the exit suffix to be closed
  -- so an alternate backedge cannot enter halfway through the recurrence.
  let scratch := [first,mix,mask,lookup,combine]
  let isolated := p.code.toList.zipIdx.all fun (ins,pc) =>
    let silent := match ins with
      | .step op .. => SlotUse.disjoint octet op && SlotUse.disjoint key op
      | _ => true
    if pc < test.finish then scratch.contains pc || silent
    else silent && (ins.mapEdges () fun _ _ => ()).all (fun edge => test.finish ≤ edge.1)
  return ⟨head, view, index, state, bound, source, if isolated then some test.finish else none⟩

end Vive.Values.LinearByteFold
