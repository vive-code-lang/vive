-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Rectangle.Values
import ViveProofs.Renderer.Views.Affine.Access

/-! A point interpretation combines symbolic words with at most
    one published byte. Temporary writes stay within the set of
    slots recorded in the final symbolic state. -/
namespace ViveProofs.Renderer.Views.Rectangle
open Vive C.Views C.Views.Rectangle
open Paint (slot)
variable {q : Plan} {j : Job} {x : Point} {orig pre m : Heap} {basis s : Slots} {vars : Vars} {ctx tail out : Context}

structure Work (q : Plan) (vars : Vars) (j : Job) (basis : Slots) (orig : Heap) (x : Point) (pre : Heap)
    (out ctx : Context) (s : Slots) (m : Heap) : Prop where
  board : Board q vars j basis s out
  holds : Holds q j orig m
  words : Aligned q j orig x ctx.slots s
  edited : m = effect q j orig ctx.edit pre x

def Covers (prev next_ : Context) := ∀ i, next_.slots.lookup i = none → prev.slots.lookup i = none

theorem existsKey (same : Covers (ctx.set i arg) out) : out.slots.lookup i ≠ none := by
  intro e; have := same i e; simp [Context.set] at this

private theorem update (same : Covers (ctx.set i arg) out) : Covers ctx out := by
  intro k h
  have old := same k h
  have ne : k≠i := by rintro rfl; exact existsKey same h
  simpa [Context.set,List.lookup,beq_eq_false_iff_ne.mpr ne] using old

private theorem extend (h : Rule q vars ctx k a b tail) (z : Covers tail out) : Covers ctx out := by
  cases h with
  | word => exact update z
  | bytes b => cases b with
    | read => exact update z
    | store => exact z

theorem covers (trail : C.Views.Rectangle.Span q path ctx out) : Covers ctx out := by
  induction trail with
  | done => exact fun _ v => v
  | skip _ h => exact h
  | keep cmd _ h => exact extend cmd h

private theorem low (sm : C.Views.Rectangle.small a) : (AtomVal q j orig x a).toNat < 2^32 := by
  cases a
  · contradiction
  · exact Words.LowBits.bounded_mask (.inr (of_decide_eq_true sm))
  · simp only [AtomVal,UInt8.toNat_toUInt64]
    have := (((loc j.src q.input x).load? orig).getD 0).toNat_lt
    omega

private theorem permission (dst : writable q vars p a = some i) :
    number? vars p = some i ∧ some i ∉ protectedKeys q vars ∧ (word32 vars i → C.Views.Rectangle.small a) := by
  simpa only [writable,Option.filter_eq_some,decide_eq_true_eq] using dst

private theorem save (dst : writable q vars p a = some i) (size : vars.length ≤ s.size) :
    putWord vars s p (AtomVal q j orig x a) = some (slot s i (AtomVal q j orig x a)) := by
  obtain ⟨pos,_,cap⟩ := permission dst
  have b := Nat.lt_of_lt_of_le (number_bound pos) size
  have eq : convert (word32 vars i) (AtomVal q j orig x a) = AtomVal q j orig x a := by
    cases e : word32 vars i
    · rfl
    · apply UInt64.toNat_inj.mp
      change (AtomVal q j orig x a).toUInt32.toUInt64.toNat = _
      rw [UInt32.toNat_toUInt64,UInt64.toNat_toUInt32,Nat.mod_eq_of_lt (low (cap e))]
  simp [putWord,pos,b,slot,guard,eq]

variable (h : Work q vars j basis orig x pre out ctx s m) (sub : Covers tail out)
include h

theorem Work.set (sub : Covers (ctx.set i a) out) (dst : writable q vars p a = some i) :
    Work q vars j basis orig x pre out (ctx.set i a) (slot s i (AtomVal q j orig x a)) m :=
  ⟨h.board.update (permission dst).2.1 (existsKey sub),h.holds,h.words.set (Nat.lt_of_lt_of_le (number_bound (permission dst).1) h.board.size),h.edited⟩

variable (gap : C.Views.Rectangle.disjoint j.src j.dst) (pt : j.grid.bounds x)

include gap pt in
theorem Work.store (wr : q.output=some a) (old : ctx.edit=none) :
    Work q vars j basis orig x pre out {ctx with edit:=some t} s ((loc j.dst q.output x).put m (AtomVal q j orig x t).toUInt8) := by
  refine ⟨h.board,h.holds.put gap wr pt,h.words,?_⟩
  rw [h.edited,old]
  rfl

include gap pt sub in
theorem byte (op : C.Views.Rectangle.Byte q vars ctx t tail) :
    Renderer.Test (lookup vars s) (C.Views.Affine.checkedByte t) true ∧
    ∃ r b, access vars none t s m = some ⟨t.success,r,b⟩ ∧ Work q vars j basis orig x pre out tail r b := by
  have check {a : Port} {d : Descriptor} (hit : matching t a vars ctx) (ptr : getView vars s t.view = some d)
      (fit : a.linear.index x < d.len.toNat) : Renderer.Test (lookup vars s) (C.Views.Affine.checkedByte t) true ∧
        value (lookup vars s) t.index = some (a.linear.index x).toUInt64 := by
    have val := analyze_ok h.words hit.2
    have test_ := (asWord val).lt (asWord (sizeField ptr))
    have cap : d.len.toNat < UInt64.size := d.len.toNat_lt
    have lt : (a.linear.index x).toUInt64 < d.len := UInt64.lt_iff_toNat_lt.mpr (by rw [UInt64.toNat_ofNat_of_lt' (by omega)]; assumption)
    simp only [AtomVal,lt,decide_true] at test_
    exact ⟨test_,integer val⟩
  cases op with
  | @read dst a i opcode port_ matches_ dest =>
    obtain ⟨fit,at_,live⟩ := h.holds.src a port_ x pt
    have ptr : getView vars s t.view = some j.src := by simpa [port_,port,matches_.1] using h.board.src
    obtain ⟨yes,val⟩ := check matches_ ptr fit
    let v := ((loc j.src q.input x).load? orig).getD 0
    have sample : j.src.load? m (a.linear.index x).toUInt64 = some v := by
      unfold v
      rw [←h.holds.memory a port_ x pt]
      simp [Descriptor.load?,at_,Location.load?,live]
    refine ⟨yes,_,_,?_,h.set sub dest⟩
    have put := save (j:=j) (orig:=orig) (x:=x) dest h.board.size
    change putWord vars s dst v.toUInt64 = _ at put
    simp only [access,enabled,Option.bind_eq_bind,Option.some_bind,if_true,opcode,val,ptr,sample,put]
    rfl
  | @store f a t' opcode port_ matches_ old rhs =>
    obtain ⟨fit,at_,live⟩ := h.holds.dst a port_ x pt
    have ptr : getView vars s t.view true = some j.dst := by simpa [port_,port,matches_.1] using h.board.dst
    have ro : getView vars s t.view = some j.dst := by
      obtain ⟨i,k,r⟩ := Option.bind_eq_some.mp ptr
      simp [getView,readonly k,r]
    obtain ⟨yes,val⟩ := check matches_ ro fit
    have amt := integer (analyze_ok h.words rhs)
    refine ⟨yes,_,_,?_,h.store gap pt port_ old⟩
    simp [access,enabled,opcode,val,ptr,amt,Descriptor.store?,at_,Location.store?,live]

include gap pt sub in
theorem row_ok (op : Rule q vars ctx k raw cold tail) :
    ∃ t b, raw.eval vars s m = some (.running ⟨k,t,b⟩) ∧ cold.eval vars s m = some (.running ⟨k,t,b⟩) ∧
      Work q vars j basis orig x pre out tail t b := by
  cases op with
  | @word place atom i a b dst rhs fit =>
    have same_ : (Block.assign place a k).eval vars s m = (Block.assign place b k).eval vars s m := by
      rcases fit with rfl|alt
      · rfl
      · exact Affine.pair alt
    have val := integer (analyze_ok h.words rhs)
    have put := save (j:=j) (orig:=orig) (x:=x) dst h.board.size
    rw [←same_]
    refine ⟨_,_,?_,?_,h.set sub dst⟩ <;> simp [Block.eval,val,put]
  | bytes op dest norm =>
    obtain ⟨flag,r,b,read,ok⟩ := byte h sub gap pt op
    have eq := Affine.matchByte (a:=none) (s:=s) (m:=m) norm.1 norm.2.1.symm (by simp) norm.2.2 flag
    exact ⟨_,_,by simp [Block.eval,read,dest],by simp [Block.eval,←eq,read,dest],ok⟩

end ViveProofs.Renderer.Views.Rectangle
