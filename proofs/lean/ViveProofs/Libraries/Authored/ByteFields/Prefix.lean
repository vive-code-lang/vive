-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Rule
import Vive.Core.Reference.Library.ByteIO.Reader
import ViveProofs.Libraries.Authored.ByteFields.Prefix.Digits

/-! An independent read-only collection contract for the padded prefix.
    The tree checks the actual word operations and each complete field
    read, including the arithmetic guards on the short branches. -/
namespace ViveProofs.Libraries.Authored.ByteFields.Prefix
open Vive.Core Reference Library Collection
open Adapter (Formula Diagram)
open ByteIO.Reader (pos source)
open Bytes.Lanes (forward)

private abbrev Read := Tree (Option (List Term))
private def guard_ (q : Question) (body : Read) : Read := .branch q body (.leaf none)
private def out (v : Scalar) : Read := .leaf (some [bits v])
private def load (l : ByteLayout) (i : Scalar) (k : Scalar → Read) : Read :=
  guard_ (.fits source i (Load.width l)) (k (compute (.byte source l) i 0))
private def limit : Scalar := OfNat.ofNat ((UInt64.size - 1) / 8)
private def shift (x n : Scalar) (k : Scalar → Read := out) : Read :=
  guard_ (.cmp .le n limit) (k (x <<< Formula.binary .mul 8 n))
private def size := length source
private def padding : Scalar := 8-(size-pos)
private def suffix (x : Scalar) := out (x <<< Formula.binary .mul padding 8)
private def wide : Read :=
  let last := size - 8
  .branch (.cmp .le pos last) (load .u64be pos out) (load .u64be last suffix)
private def extend (l : ByteLayout) (x : Scalar) (k : Scalar → Read) : Read :=
  let w := Load.width l
  let body := load l 0 fun a =>
    shift a (size-w) fun high =>
    load l (size-w) fun b => k (high ||| b)
  .branch (.cmp .le w size) body (k x)
private def read : Read :=
  guard_ (.cmp .lt pos size) <|
    .branch (.cmp .le 8 size) wide <|
      load .u8 0 fun a => extend .u16be a fun b => extend .u32be b suffix

private def contract := readOnly [store source,bits pos] 1 read

private def view (r : Input) := Store.bytes (r.store source)
private def reads (r : Input) (t : Read) := (t.eval (Question.test r)).map (List.map (value r))

variable {r : Input}

private theorem choose (q : Question) (a b : Read) :
    reads r (.branch q a b) = if q.test r then reads r a else reads r b := by
  simp only [reads,Diagram.eval]; split <;> rfl
private theorem finish (x : Scalar) : reads r (out x) = some [.word (evaluate r x)] := by
  simp [reads,out,Diagram.eval]

private theorem field (h : index r i + l.bytes ≤ (view r).length)
    (then_ : ∀ x, evaluate r x = (view r).wordAt r.mem (index r i) l → reads r (k x) = a) :
    reads r (load l i k) = a := by
  have yes : Question.test r (.fits source i (Load.width l)) := by
    rw [Question.test,Load.width_exact]
    exact decide_eq_true h
  rw [load,guard_,choose,if_pos yes]
  exact then_ _ rfl

private theorem binary (op : IR.Bin) (x y : Scalar) :
    evaluate r (Formula.binary op x y) = op.eval (evaluate r x) (evaluate r y) :=
  Formula.evalWith_binary ..

private theorem shift_eq (x n : Scalar) (h : index r n < 8) :
    evaluate r (x <<< Formula.binary .mul 8 n) = forward (evaluate r x) (index r n) := by
  change evaluate r (Formula.binary .shl x _) = _
  rw [binary,binary]
  change evaluate r x <<< ((8 * evaluate r n) % 64) = evaluate r x <<< (8*index r n).toUInt64
  congr 1
  apply UInt64.toNat_inj.mp
  unfold index at *
  simp [UInt64.toNat_mod,UInt64.toNat_mul]
  omega

private theorem shifted (h : index r n < 8)
    (then_ : ∀ t, evaluate r t = forward (evaluate r x) (index r n) → reads r (k t) = a) :
    reads r (shift x n k) = a := by
  have yes : Question.test r (.cmp .le n limit) := by
    have value : index r limit = (2^64 - 1) / 8 :=
      UInt64.toNat_ofNat_of_lt' (by decide)
    rw [Laws.le,value]
    exact decide_eq_true (Nat.le_trans (Nat.le_of_lt h) (by decide))
  rw [shift,guard_,choose,if_pos yes]
  exact then_ _ (shift_eq x n h)

private theorem eight : index r 8 = 8 := rfl
private def expected (r : Input) := some [Value.word (padded (view r) r.mem (index r pos))]

private theorem suffix_eq (x : Scalar) (len : index r size = (view r).length)
    (inside : index r pos < (view r).length) (tail : (view r).length ≤ index r pos + 8) :
    reads r (suffix x) = some [.word (forward (evaluate r x) (8-((view r).length-index r pos)))] := by
  have rest : index r (size-pos) = (view r).length-index r pos := by rw [Laws.sub _ (by omega),len]
  have pad : index r padding = 8-((view r).length-index r pos) := by
    rw [padding,Laws.sub _ (by rw [eight,rest]; omega),eight,rest]
  have same : evaluate r (Formula.binary .mul padding 8) = evaluate r (Formula.binary .mul 8 padding) := by
    rw [binary,binary]
    exact UInt64.mul_comm ..
  rw [suffix,finish,←pad,←shift_eq x padding (by omega)]
  change some [Value.word (evaluate r (Formula.binary .shl x _))] =
    some [Value.word (evaluate r (Formula.binary .shl x _))]
  rw [binary .shl,binary .shl,same]

private theorem large (len : index r size = (view r).length) (inside : index r pos < (view r).length)
    (room : 8 ≤ (view r).length) : reads r wide = expected r := by
  have last : index r (size-8) = (view r).length-8 := by rw [Laws.sub _ (by rw [len,eight]; omega),len,eight]
  unfold wide
  simp only [choose,Laws.le,decide_eq_true_eq]
  split
  · apply field (by change index r pos + 8 ≤ _; omega)
    intro x h
    rw [finish,h,whole _ _ (by omega)]; rfl
  · apply field (by change index r (size-8) + 8 ≤ _; omega)
    intro x h
    rw [suffix_eq x len inside (by omega),h,whole _ _ (by omega),advance _ _ (by omega) (by omega),
      show index r (size-8) + (8-((view r).length-index r pos)) = index r pos by omega]
    rfl

private theorem extended (len : index r size = (view r).length) (room : (view r).length < 8)
    (then_ : ∀ t, evaluate r t = (if l.bytes ≤ (view r).length then joined (view r) r.mem l else evaluate r x) →
      reads r (k t) = a) : reads r (extend l x k) = a := by
  let w := Load.width l
  have width : index r w = l.bytes := Load.width_exact r l
  simp only [extend,choose,Laws.le,Load.width_exact,len,decide_eq_true_eq]
  split
  · rename_i fit
    have last : index r (size-w) = (view r).length-l.bytes := by rw [Laws.sub _ (by omega),len,width]
    apply field (by rw [Laws.atZero]; omega)
    intro first h
    apply shifted (by rw [last]; omega)
    intro high eq
    apply field (by rw [last]; omega)
    intro low tail
    apply then_
    change evaluate r (Formula.binary .bor high low) = _
    rw [binary,eq,h,tail,Laws.atZero,last,if_pos fit]
    rfl
  · apply then_
    rw [if_neg (by assumption)]

private theorem read_spec (len : index r size = (view r).length) :
    reads r read = if index r pos < (view r).length then expected r else none := by
  simp only [read,guard_,choose,Laws.lt,Laws.le,decide_eq_true_eq,len,eight]
  split <;> try rfl
  rename_i inside
  split
  · exact large len inside (by assumption)
  have room : (view r).length < 8 := by omega
  apply field (by rw [Laws.atZero]; change 0+1 ≤ _; omega)
  intro x hx
  apply extended len room
  intro y hy
  apply extended len room
  intro z hz
  rw [suffix_eq z len inside (by omega),hz,hy,hx,Laws.atZero]
  unfold expected
  simp only [ByteLayout.bytes]
  split
  · rw [overlap _ _ _ (.inl rfl) (by assumption) (by change _ ≤ 8; omega) room inside]
  split
  · rw [overlap _ _ _ (.inl rfl) (by assumption) (by change _ ≤ 4; omega) room inside]
  have one : (view r).length = 1 := by omega
  have low := overlap (view r) r.mem .u8 (.inr rfl) (by rw [one]; decide) (by rw [one]; decide) room inside
  have eq : joined (view r) r.mem .u8 = (view r).wordAt r.mem 0 .u8 := by
    simp [joined,one,ByteLayout.bytes,forward,Endian.bits]
  rw [eq] at low
  rw [low]

structure Request where
  view : ByteView
  offset : UInt64
  sized : Bytes.sized view
  mem : Memory
  policy : RunPolicy

def Request.args (r : Request) (x : Option UInt64) := #[Bytes.view r.view,word r.offset,x.map Value.word]
def Request.answer (r : Request) :=
  if r.offset.toNat < r.view.length then some (padded r.view r.mem r.offset.toNat) else none
def spec (r : Request) : Adapter.Call :=
  ⟨r.args none,r.mem,r.policy,0,r.answer.isSome,r.args r.answer,r.mem⟩

private def encode (r : Request) := ByteIO.Reader.input ⟨r.view,r.offset,0,r.mem,r.policy⟩

private theorem agrees (r : Request) : contract.spec (encode r) = spec r := by
  rw [contract,Laws.read]
  change Laws.observed (encode r) _ _ (reads (encode r) read) = _
  rw [read_spec (Laws.atLength (encode r) source r.sized)]
  have view_ : view (encode r) = r.view := rfl
  have index_ : index (encode r) pos = r.offset.toNat := rfl
  simp only [expected,view_,index_,spec,Request.answer]
  split <;> rfl

def check? := Delegate.lift spec encode agrees

end ViveProofs.Libraries.Authored.ByteFields.Prefix
