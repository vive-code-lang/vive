import Vive.Core.IR.Program

/-! A private word can use 32-bit storage when every read of that word is
    insensitive to its upper bits. This is a use property, so an intervening
    addition may produce a full word even when a later mask discards it. -/
namespace Vive.Core.LowWord

def names (i : Nat) : Arg → Bool
  | .reg j => i == j
  | .lit _ => false

def modular : Bin → Bool
  | .add | .sub | .mul | .xor | .band | .bor => true
  | _ => false

/-- A bounded bitwise result fits even when its destination is a full word. -/
@[inline] def bitwise32 (fits : Arg → Bool) (op : Bin) (x y : Arg) : Bool :=
  match op with
  | .band => fits x || fits y
  | .bor | .xor => fits x && fits y
  | _ => false

theorem bitwise32_fits {a b : UInt64} {l r : Arg} {fits : Arg → Bool} (picked : bitwise32 fits op l r)
    (left : fits l → a.toNat < 2^32) (right : fits r → b.toNat < 2^32) :
    modular op ∧ (op.eval a b).toNat < 2^32 := by
  cases op <;> try contradiction
  case band =>
    refine ⟨rfl,?_⟩
    change (a &&& b).toNat < 2^32
    rw [UInt64.toNat_and]
    rcases Bool.or_eq_true_iff.mp picked with l | r
    · exact Nat.lt_of_le_of_lt Nat.and_le_left (left l)
    · exact Nat.lt_of_le_of_lt Nat.and_le_right (right r)
  case bor =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp picked
    exact ⟨rfl, by simpa [IR.Bin.eval,UInt64.toNat_or] using Nat.or_lt_two_pow (left ha) (right hb)⟩
  case xor =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp picked
    exact ⟨rfl, by simpa [IR.Bin.eval,UInt64.toNat_xor] using Nat.xor_lt_two_pow (left ha) (right hb)⟩

def signedLow : Bin → Bool
  | .ashr .u8 | .ashr .u16 | .ashr .u32 => true
  | _ => false

def smallMask : Arg → Bool
  | .lit x => x.toNat < 2^32
  | _ => false

def masked : Bin → Arg → Arg → Bool
  | .band, a, b => smallMask a || smallMask b
  | _, _, _ => false

def permits (i : Nat) : Op → Bool
  | .set d a => !names i a || d == i
  | .bin f d a b =>
    !(names i a || names i b) || signedLow f || (d == i && modular f) || masked f a b
  | .cmp _ a b => !(names i a || names i b)
  | .len _ src => i != src
  | .byteLoad _ view off _ => i != view && !names i off
  | _ => false

private def observes (slot : Option Nat) : Instr → Bool
  | .step (.bin f d a b) .. =>
    let input := slot.all fun i => names i a || names i b
    input && (signedLow f || (masked f a b && slot.all (· != d)))
  | _ => false

private def recurrence : Instr → Option Nat
  | .step (.bin f d a b) .. =>
    match f with
    | .add | .sub | .mul | .bor => if names d a || names d b then some d else none
    | _ => none
  | _ => none

def accepts (i : Nat) : Instr → Bool
  | .step op .. => permits i op
  | _ => true

private def candidates (p : CheckedProc) : List Nat := Id.run do
  let mut words := []
  for ins in p.code do
    if let some i := recurrence ins then
      if !words.contains i then words := i :: words
  return words

private def localWord (p : CheckedProc) (i : Nat) :=
  p.decl.args.length ≤ i && (p.decl.locals[i-p.decl.args.length]?).any (·.ty == .word)

def hasLowRead (p : CheckedProc) := p.code.any (observes none)

def select (p : CheckedProc) : List Nat :=
  if hasLowRead p then (candidates p).filter fun i =>
    localWord p i && p.code.any (observes (some i)) && p.code.all (accepts i)
  else []

theorem selected_local {p : CheckedProc} (hit : i ∈ select p) : p.decl.args.length ≤ i := by
  unfold select at hit
  split at hit
  · have word := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (List.mem_filter.mp hit).2).1).1
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp word).1
  · contradiction

theorem selected_at {p : CheckedProc} {pc yes no : Nat} (hit : i ∈ select p)
    (atPC : p.code[pc]? = some (.step op yes no)) :
    permits i op = true := by
  unfold select at hit
  split at hit
  · obtain ⟨bound,same⟩ := Array.getElem?_eq_some_iff.mp atPC
    have all := (Bool.and_eq_true_iff.mp (List.mem_filter.mp hit).2).2
    simpa [same,accepts] using Array.all_eq_true.mp all pc bound
  · contradiction

end Vive.Core.LowWord
