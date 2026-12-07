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
private def shift (x n : Scalar) (k : Scalar → Read := out) : Read :=
  guard_ (.cmp .eq (Formula.binary .mulHi 8 n) 0) (k (x <<< Formula.binary .mul 8 n))
private def size := length source
private def wide : Read :=
  let last := size - 8
  .branch (.cmp .le pos last) (load .u64be pos out) <|
    load .u64be last fun tail =>
    guard_ (.cmp .le last pos) (shift tail (pos-last))
private def short (l : ByteLayout) (rest : Read) : Read :=
  let w := Load.width l
  let body := load l 0 fun a =>
    load l (size-w) fun b =>
    guard_ (.cmp .le size 8) <|
    shift b (8-size) fun y =>
    shift ((a <<< Formula.binary .mul 8 (8-w)) ||| y) pos
  .branch (.cmp .le w size) body rest
private def read : Read :=
  guard_ (.cmp .lt pos size) <|
    .branch (.cmp .le 8 size) wide <|
      short .u32be <| short .u16be <| load .u8 0 fun b => out (b <<< 56)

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
  have yes : Question.test r (.cmp .eq (Formula.binary .mulHi 8 n) 0) := by
    rw [Laws.eq,index,binary]
    change decide ((8 * index r n / 2^64).toUInt64.toNat = 0) = true
    rw [Nat.div_eq_of_lt (by omega)]; decide
  rw [shift,guard_,choose,if_pos yes]
  exact then_ _ (shift_eq x n h)

private theorem eight : index r 8 = 8 := rfl
private def expected (r : Input) := some [Value.word (padded (view r) r.mem (index r pos))]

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
    have d : index r (pos-(size-8)) = index r pos - index r (size-8) := Laws.sub _ (by omega)
    rw [guard_,choose,Laws.le,if_pos (decide_eq_true (by omega))]
    apply shifted (by omega)
    intro y eq
    rw [finish,eq,h,whole _ _ (by omega),advance _ _ (by omega) (by omega),
      show index r (size-8) + index r (pos-(size-8)) = index r pos by omega]
    rfl

private theorem pieces (len : index r size = (view r).length) (inside : index r pos < (view r).length)
    (l : ByteLayout) (big : l.bigEndian) (fit : l.bytes ≤ (view r).length)
    (cover : (view r).length ≤ 2*l.bytes) (room : (view r).length < 8) :
    reads r (short l rest) = expected r := by
  let w := Load.width l
  have lo : 0 < l.bytes := by cases l <;> decide
  have width : index r w = l.bytes := Load.width_exact r l
  have last : index r (size-w) = (view r).length-l.bytes := by rw [Laws.sub _ (by omega),len,width]
  have high : index r (8-w) = 8-l.bytes := by rw [Laws.sub _ (by rw [eight]; omega),eight,width]
  have low : index r (8-size) = 8-(view r).length := by rw [Laws.sub _ (by rw [eight]; omega),eight,len]
  unfold short
  dsimp only
  rw [choose,Laws.le,Load.width_exact,len,if_pos (decide_eq_true fit)]
  apply field (by rw [Laws.atZero]; omega)
  intro x hx
  apply field (by rw [last]; omega)
  intro y hy
  rw [guard_,choose,Laws.le,len,eight,if_pos (decide_eq_true (by omega))]
  apply shifted (by omega)
  intro z hz
  apply shifted (by omega)
  intro t ht
  have val : evaluate r ((x <<< Formula.binary .mul 8 (8-w)) ||| z) =
      padded (view r) r.mem 0 := by
    change evaluate r (Formula.binary .bor _ _) = _
    rw [binary,shift_eq _ _ (by omega),hx,hz,hy,Laws.atZero,last,high,low]
    exact overlap _ _ l (.inl big) fit cover (by omega)
  rw [finish,ht,val,advance _ _ (by omega) (by omega),Nat.zero_add]
  rfl

private theorem shorter (small : index r size < l.bytes) :
    reads r (short l rest) = reads r rest := by
  simp [short,choose,Load.width_exact,show ¬ l.bytes ≤ index r size by omega]

private theorem read_spec (len : index r size = (view r).length) :
    reads r read = if index r pos < (view r).length then expected r else none := by
  simp only [read,guard_,choose,Laws.lt,Laws.le,decide_eq_true_eq,len,eight]
  split <;> try rfl
  rename_i inside
  split
  · exact large len inside (by assumption)
  by_cases mid : 4 ≤ (view r).length
  · exact pieces len inside _ rfl mid (by change _ ≤ 8; omega) (by omega)
  rw [shorter (by change _ < 4; omega)]
  by_cases two : 2 ≤ (view r).length
  · exact pieces len inside _ rfl two (by change _ ≤ 4; omega) (by omega)
  rw [shorter (by change _ < 2; omega)]
  have one : (view r).length = 1 := by omega
  have zero : index r pos = 0 := by omega
  apply field (by rw [Laws.atZero,one]; decide)
  intro x hx
  rw [finish]
  have low := overlap (view r) r.mem .u8 (.inr rfl) (by rw [one]; decide) (by rw [one]; decide) (by omega)
  rw [one] at low
  simp only [ByteLayout.bytes,Nat.sub_self,UInt64.or_self] at low
  unfold expected
  rw [zero,←low]
  change some [Value.word (evaluate r (Formula.binary .shl x 56))] = _
  rw [binary,hx,Laws.atZero]; rfl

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
