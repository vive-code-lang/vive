-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Values.IR

namespace Vive.Values.BytePredicateRun

/-- Evaluate the same immediate comparison and branch as the checked procedure. -/
structure Test where
  op : Cmp
  literal : UInt64
  literalLeft : Bool
  takeTrue : Bool

def Test.accepts (t : Test) (byte : BitVec 8) : Bool :=
  let x := byte.toNat.toUInt64
  let ok := if t.literalLeft then t.op.eval t.literal x else t.op.eval x t.literal
  ok == t.takeTrue

structure Mask where
  bits : BitVec 8
  value : BitVec 8

def Mask.accepts (m : Mask) (x : BitVec 8) : Bool := (x &&& m.bits) == m.value

structure Certificate (t : Test) extends Mask where
  exact : ∀ byte, toMask.accepts byte = t.accepts byte

/-- The accepting bytes agree on their fixed bits. Check that these bits alone
    characterize the original branch before admitting a word-at-a-time test. -/
def certify? (t : Test) : Option (Certificate t) := do
  let bytes := List.finRange 256
  let (ones, any) := bytes.foldl (init := (255#8,0#8)) fun (all,any) i =>
    let b := BitVec.ofNat 8 i.val
    if t.accepts b then (all &&& b, any ||| b) else (all,any)
  let bits := ~~~(ones ^^^ any)
  let m : Mask := ⟨bits,ones &&& bits⟩
  if h : bytes.all (fun i => m.accepts (.ofNat 8 i.val) == t.accepts (.ofNat 8 i.val)) then
    return ⟨m, fun x => by
      let i : Fin 256 := ⟨x.toNat,x.isLt⟩
      have mem : i ∈ bytes := List.mem_ofFn.mpr ⟨i,rfl⟩
      simpa [i] using beq_iff_eq.mp (List.all_eq_true.mp h i mem)⟩
  else none

def word (a b c d e f g h : BitVec 8) : BitVec 64 := a ++ b ++ c ++ d ++ e ++ f ++ g ++ h
def broadcast (x : BitVec 8) := word x x x x x x x x

private theorem append_eq {a c : BitVec n} {b d : BitVec m} :
    a ++ b = c ++ d ↔ a = c ∧ b = d := by
  constructor
  · intro h
    constructor
    · apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have bits := congrArg (fun x : BitVec (n+m) => x.getLsbD (m+i)) h
      have high : ¬ m+i < m := by omega
      have offset : m+i-m = i := by omega
      simpa only [BitVec.getLsbD_append,if_neg high,offset] using bits
    · apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have bits := congrArg (fun x : BitVec (n+m) => x.getLsbD i) h
      simpa [BitVec.getLsbD_append, hi] using bits
  · rintro ⟨rfl,rfl⟩
    rfl

private theorem masked_append (a k x : BitVec n) (b l y : BitVec m) :
    (((a ++ b) &&& (k ++ l)) == (x ++ y)) =
      (((a &&& k) == x) && ((b &&& l) == y)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [BitVec.and_append,beq_iff_eq,append_eq,Bool.and_eq_true]

/-- A packed comparison holds exactly when every byte takes the continuation.
    The equivalence holds for either ordering of the bytes in a native word. -/
theorem block_exact (m : Certificate t) (a b c d e f g h : BitVec 8) :
    (((word a b c d e f g h &&& broadcast m.bits) == broadcast m.value)) =
      (t.accepts a && t.accepts b && t.accepts c && t.accepts d &&
       t.accepts e && t.accepts f && t.accepts g && t.accepts h) := by
  simp only [← m.exact,Mask.accepts,broadcast,word]
  repeat rw [masked_append]

structure Plan where
  view : Nat
  index : Nat
  byte : Nat
  limit : Arg
  test : Test
  mask : Certificate test

private def bump? (p : CheckedProc) (index pc : Nat) : Option Nat := do
  let .step (.bin .add dst (.reg src) (.lit 1)) next _ ← p.code[pc]? | none
  guard (index == src && index == dst)
  return next

private def test? (p : CheckedProc) (byte pc : Nat) (again : Nat → Bool) : Option Test := do
  let .step (.cmp op a b) yes no ← p.code[pc]? | none
  guard (again yes != again no)
  match a,b with
  | .reg src,.lit k => guard (byte == src); return ⟨op,k,false,again yes⟩
  | .lit k,.reg src => guard (byte == src); return ⟨op,k,true,again yes⟩
  | _,_ => none

/-- Only the cursor and the byte change on a successful lap. The original
    comparison, failing load, and multibyte or other exits stay reachable. -/
def find? (p : CheckedProc) (head : Nat) : Option Plan := do
  let (index,limit,read) ← match p.code[head]? with
    | some (.step (.cmp .lt (.reg i) limit) yes _) => some (i,limit,yes)
    | some (.step (.cmp .eq (.reg i) limit) _ no) => some (i,limit,no)
    | _ => none
  let .step (.byteLoad byte view (.reg cursor) .u8) next _ ← p.code[read]? | none
  guard (index == cursor && [view,index,byte].Nodup && limit != .reg index && limit != .reg byte &&
    (p.decl.slots[view]?).any (fun s => s.ty == .bytes || s.ty == .mutbytes))
  let test ← match bump? p index next with
    | some cond => test? p byte cond (· == head)
    | none => test? p byte next (fun pc => bump? p index pc == some head)
  return ⟨view,index,byte,limit,test,← certify? test⟩

end Vive.Values.BytePredicateRun
