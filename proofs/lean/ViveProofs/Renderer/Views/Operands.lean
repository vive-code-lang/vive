-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Storage
import ViveProofs.Renderer.Plain.Operations
import Vive.C.Views.Worker.Width
import ViveProofs.Renderer.Words.Algebra
import ViveProofs.Renderer.ByteAccess.Parsing.Numbers

namespace ViveProofs.Renderer.Views
open Vive Vive.Core Reference Native
open C.Views (Vars word? view? readWord readView getView putWord)
open C.Scalar (Expr Place)
open Workers (WordVal word_cast)
variable {get : C.Scalar.Lookup} {operand : Arg}
variable {vars : Vars} {m : Reference.Memory} {s : Reference.Slots} {c : C.Views.Slots} {i : Nat}

private theorem named_bound (hit : C.Views.namedAt vars i) : i < vars.length := by
  cases h : vars[i]? with
  | none => simp [C.Views.namedAt,h] at hit
  | some v => exact (List.getElem?_eq_some_iff.mp h).1

theorem number_bound {p : Place} (pos : C.Views.number? vars p = some i) : i < vars.length :=
  named_bound (C.Views.named_number pos)

theorem index_bound {p : Place} (pos : C.Views.index? vars p = some i) : i < vars.length :=
  named_bound (C.Views.named_index pos)

theorem flagSlot {p : Place} (src : C.Views.flag? vars p = some i) :
    C.Views.index? vars p = some i ∧ C.Views.number? vars p = none := by
  obtain ⟨idx,ty⟩ := Option.filter_eq_some.mp src
  change _ = some i at idx
  cases which : vars[i]? <;> simp [which] at ty
  exact ⟨idx,by simp [C.Views.number?,C.Views.typed?,idx,which,ty]⟩

theorem Storage.integerSlot (h : Storage n m s c homes) (read : readInteger s (.reg i) = .ok x)
    (visible : Present homes i) : C.Views.readWord c i = some x := by
  obtain ⟨v,live,got⟩ := Result.bind_ok read
  obtain ⟨_,found,holds⟩ := h.paired (Workers.live_cell live) (fun _ _ => visible)
  cases holds <;> cases got <;> simp [C.Views.readWord,found]

theorem fixedSlot {p : Place} (src : C.Views.fixed? vars p = some i) :
    C.Views.index? vars p = some i ∧ C.Views.number? vars p = none ∧ C.Views.flag? vars p = none := by
  obtain ⟨idx,ty⟩ := Option.filter_eq_some.mp src
  change _ = some i at idx
  cases which : vars[i]? <;> simp [which] at ty
  rename_i v
  cases k : v.mode.kind <;> simp [k] at ty
  exact ⟨idx,by simp [C.Views.number?,C.Views.typed?,idx,which,k],by simp [C.Views.flag?,C.Views.typed?,idx,which,k]⟩

theorem scalar_bound {p : Place} (pos : C.Views.scalar? vars p = some i) : i < vars.length := by
  cases loc : C.Views.number? vars p with
  | some j =>
    simp [loc] at pos
    subst j
    exact number_bound loc
  | none =>
    cases flag : C.Views.flag? vars p with
    | some j =>
      simp [loc,flag] at pos
      subst j
      exact index_bound (flagSlot flag).1
    | none => exact index_bound (fixedSlot (by simpa [loc,flag] using pos)).1

theorem wide {p : Place} (pos : word? vars p = some i) : C.Views.number? vars p = some i ∧ C.Views.word32 vars i = false := by
  simpa [word?,Option.filter_eq_some] using pos

theorem Storage.number (h : Storage n m s c homes) [Named homes vars]
    (pos : C.Views.number? vars p = some i) (read : readArg s (.reg i) = .ok x) :
    readWord c i = some x :=
  h.word read (Named.named i (C.Views.named_number pos))

theorem Storage.wideWord (h : Storage n m s c homes) [Named homes vars]
    (pos : C.Views.word? vars p = some i) (read : readArg s (.reg i) = .ok x) :
    readWord c i = some x :=
  h.number (wide pos).1 read

theorem word_bound {p : Place} (pos : word? vars p = some i) : i < vars.length := number_bound (wide pos).1

/-- A scalar write replaces just its declared slot. At full width it preserves every bit. -/
theorem storedSlot (put : putWord vars c p x = some out) :
    ∃ i w, C.Views.scalar? vars p = some i ∧ i < c.size ∧ out = c.set! i (some (.word w)) := by
  obtain ⟨j,pos,more⟩ := Option.bind_eq_some.mp put
  obtain ⟨_,ok,done⟩ := Option.bind_eq_some.mp more
  exact ⟨j,_,pos,by unfold guard at ok; split at ok <;> first | assumption | contradiction,(Option.some.inj done).symm⟩

theorem storedWord (key : word? vars p = some i) (put : putWord vars c p x = some out) :
    i < c.size ∧ out = c.set! i (some (.word x)) := by
  obtain ⟨j,_,dst,bound,_⟩ := storedSlot put
  obtain ⟨number,full⟩ := wide key
  simp [number] at dst
  subst j
  exact ⟨bound,by simpa [putWord,number,guard,bound,C.Views.convert,full] using put.symm⟩

theorem readonly {p : Place} (pos : view? vars p edit = some i) : view? vars p = some i := by
  obtain ⟨idx,kind⟩ := Option.filter_eq_some.mp pos
  refine Option.filter_eq_some.mpr ⟨idx,?_⟩
  cases h : vars[i]? with
  | none => simp [h] at kind
  | some v => cases ty : v.mode.kind <;> simp [h,ty] at kind ⊢

theorem integer (v : WordVal get e x) : C.Views.value get e = some x := by
  rw [C.Views.value,v]
  simp [C.Views.toWord,word_cast]

theorem condition (v : Renderer.Test get e b) : C.Views.test get e = some b := by
  rw [C.Views.test,v]
  cases b <;> rfl

theorem asWord (v : WordVal get e x) : ByteAccess.Parsing.Word get e x := ⟨.u64,v,(word_range x).2⟩

theorem lookup_number {p : Place} (pos : C.Views.number? vars p = some i) (hit : readWord c i = some n) :
    C.Views.lookup vars c (.outer p) = some (C.Views.integerCell n (C.Views.word32 vars i)) := by
  cases p with
  | field => simp [C.Views.number?] at pos
  | name | deref => simp [C.Views.lookup, pos, hit]

theorem lookup_word {p : Place} (pos : word? vars p = some i) (hit : readWord c i = some n) :
    C.Views.lookup vars c (.outer p) = some (C.Views.integerCell n) := by
  obtain ⟨slot,ty⟩ := wide pos
  simpa [ty] using lookup_number slot hit

theorem numberCell {p : Place} (pos : C.Views.number? vars p = some i) (x : readWord c i = some n) :
    Eval (C.Views.lookup vars c) (.load (.outer p)) (if C.Views.word32 vars i then .u32 else .u64) n.toNat := by
  rw [Eval, Expr.eval, lookup_number pos x]
  rfl

theorem cell {p : Place} (pos : word? vars p = some i) (x : readWord c i = some n) :
    WordVal (C.Views.lookup vars c) (.load (.outer p)) n := by
  obtain ⟨slot,ty⟩ := wide pos
  simpa [WordVal,ty] using numberCell slot x

theorem sizeField (found : getView vars c p = some d) :
    WordVal (C.Views.lookup vars c) (.load (.outer (.field p "len"))) d.len := by
  simp [WordVal,Eval,Expr.eval,C.Views.lookup,found]; rfl

theorem test_lt (a : WordVal get left x) (b : WordVal get right y) :
    C.Views.test get (.binary .lt left right) = some (decide (x < y)) :=
  condition ((asWord a).lt (asWord b))

theorem test_eq (a : WordVal get left x) (b : WordVal get right y) :
    C.Views.test get (.binary .eq left right) = some (decide (x = y)) :=
  condition ((asWord a).equal (asWord b))

/-- A byte load with an optional length test reads the descriptor at the
    current index and places the widened byte in the destination. -/
theorem load_byte {b : C.Views.Transfer} {a : C.Views.Descriptor} {heap : C.Views.Heap} {idx : UInt64} {x : UInt8}
    (load : b.view = src ∧ b.index = cursor ∧ b.action = .load dst ∧
      (g = none ∨ g = some (.binary .lt cursor (.load (.outer (.field src "len"))))))
    (source : getView vars c src = some a) (pos : WordVal (C.Views.lookup vars c) cursor idx)
    (inside : idx < a.len) (read : a.load? heap idx = some x) (store : putWord vars c dst x.toUInt64 = some out) :
    (C.Views.Block.byte g b).eval vars c heap = some (.running ⟨b.success,out,heap⟩) := by
  obtain ⟨view,addr,act,guard_⟩ := load
  have allow : C.Views.enabled (C.Views.lookup vars c) g = some true := by
    rcases guard_ with rfl | rfl
    · rfl
    · exact (test_lt pos (sizeField source)).trans (by simp [inside])
  simp [C.Views.Block.eval, C.Views.access, allow, view, addr, act, integer pos, source, read, store]

theorem Storage.integerArg (h : Storage n m s c homes) [Named homes vars] (read : readInteger s operand = .ok x) (source : ViewC.reads vars operand e) :
    WordVal (C.Views.lookup vars c) e x := by
  unfold ViewC.reads at source
  split at source
  · cases read
    obtain ⟨rfl,rfl⟩ := source
    exact eval_literal (word_range _)
  · exact cell source (h.integerSlot read (Named.named _ (C.Views.named_word source)))
  · obtain ⟨rfl,pos⟩ := source
    have value_ := numberCell pos (h.integerSlot read (Named.named _ (C.Views.named_number pos)))
    rw [WordVal,Eval,Expr.eval,value_]
    simp [C.Scalar.converted,word_cast]
  · contradiction

theorem Storage.arg (h : Storage n m s c homes) [Named homes vars] (read : readArg s operand = .ok x) (source : ViewC.reads vars operand e) :
    WordVal (C.Views.lookup vars c) e x := by
  apply h.integerArg _ source
  cases operand with
  | lit => exact read
  | reg =>
    obtain ⟨v,live,got⟩ := Result.bind_ok read
    cases v <;> cases got
    simp [readInteger,live,bind,Except.bind,pure,Except.pure]

theorem Storage.extent (h : Storage n m s c homes) (read : readLength s i = .ok x) (layout : Descriptors vars s) (source : ViewC.length vars i e) :
    WordVal (C.Views.lookup vars c) e x.toUInt64 := by
  unfold ViewC.length at source
  split at source
  · obtain ⟨d,found,eq⟩ := h.length read (fun _ => layout source)
    rw [←eq]
    exact sizeField (by simp [getView,source,found])
  · contradiction

theorem Storage.binding (h : Storage n m s c homes) (view : readByteView s i = .ok v)
    (source : view? vars place write = some i) :
    ∃ d, getView vars c place = some d ∧ getView vars c place write = some d ∧ Encodes d v ∧ Backed m v := by
  obtain ⟨d,found,enc,live⟩ := h.view view
  exact ⟨d,by simp [getView,readonly source,found],by simp [getView,source,found],enc,live⟩

theorem Storage.boundedTarget (h : Storage vars.length m s c homes) (which : C.Views.number? vars p = some i)
    (fits : C.Views.Fits vars i w) : putWord vars c p w = some (c.set! i (some (.word w))) := by
  simp [putWord,which,fits.exact,h.physical_bound (number_bound which),guard]

theorem put_octet (which : C.Views.number? vars p = some i) (bound : i < (c : C.Views.Slots).size) (x : UInt8) :
    putWord vars c p x.toUInt64 = some (c.set! i (some (.word x.toUInt64))) := by
  have fits : C.Views.Fits vars i x.toUInt64 := by
    intro _
    have := x.toNat_lt
    simpa using (show x.toNat < 2^32 by omega)
  simp [putWord,which,fits.exact,bound,guard]

theorem Storage.octetTarget (h : Storage vars.length m s c homes) (which : C.Views.number? vars p = some i) (x : UInt8) :
    putWord vars c p x.toUInt64 = some (c.set! i (some (.word x.toUInt64))) := by
  exact put_octet which (h.physical_bound (number_bound which)) x

theorem Storage.target (h : Storage vars.length m s c homes) (which : word? vars p = some i) (n : UInt64) :
    putWord vars c p n = some (c.set! i (some (.word n))) := by
  obtain ⟨idx,ty⟩ := wide which
  exact h.boundedTarget idx (by simp [C.Views.Fits,ty])

theorem shiftAction (eq : ViewC.shifted ir = some op) (a : WordVal get left x) (b : WordVal get right y) :
    WordVal get (.binary op left (.binary .band right (.literal .int 63))) (ir.eval x y) := by
  cases ir <;> cases eq
  · exact (eval_binary .shl a (Words.eval_masked b)).trans (Words.shl x y)
  · exact (eval_binary .shr a (Words.eval_masked b)).trans (Words.shr x y)

theorem applied (eq : ViewC.operator op = some f) (a b : UInt64) :
    C.Scalar.binary f (Words.number a) (Words.number b) = some (Words.number (op.eval a b)) := by
  cases op <;> cases eq
  exact Words.add _ _
  exact Words.sub _ _
  exact Words.mul _ _
  exact Words.band _ _
  exact Words.bor _ _
  exact Words.xor _ _

theorem Storage.binary (h : Storage n m s c homes) [Named homes vars] (source : ViewC.binary vars (ViewC.operator op) a b e)
    (lhs : readArg s a = .ok x) (rhs : readArg s b = .ok y) : WordVal (C.Views.lookup vars c) e (op.eval x y) := by
  unfold ViewC.binary at source
  split at source
  · obtain ⟨fn,l,r⟩ := source
    unfold WordVal Eval
    rw [eval_binary _ (h.arg lhs l) (h.arg rhs r)]
    exact applied fn x y
  · contradiction

theorem Storage.cmp (h : Storage n m s c homes) [Named homes vars] (source : ViewC.binary vars (some (ViewC.compare op)) a b e)
    (lhs : readArg s a = .ok x) (rhs : readArg s b = .ok y) :
    C.Views.test (C.Views.lookup vars c) e = some (op.eval x y) := by
  unfold ViewC.binary at source
  split at source
  · obtain ⟨fn,l,r⟩ := source
    cases fn
    exact condition (Words.cmp op (h.arg lhs l) (h.arg rhs r))
  · contradiction

namespace Integer
variable {v : UInt64}

theorem decoded (r : IntRep) (v : UInt64) : Arithmetic.InRange r (r.decode v) := by
  rw [Arithmetic.decode_eq]; exact Arithmetic.represent_range _ _

theorem input (h : Eval get x ty v.toNat) (r : IntRep) :
    Eval get (.cast (.fixed r) x) (.fixed r) (r.decode v) := by
  simpa [Plain.representation,Arithmetic.decode_eq] using eval_cast h (.fixed r)

theorem evalInput (h : Storage vars.length m s c homes) [Named homes vars]
    (source : ViewC.Integer.operand vars r a e) (read : readInteger s a = .ok x) :
    Eval (C.Views.lookup vars c) (.cast (.fixed r) e) (.fixed r) (r.decode x) := by
  unfold ViewC.Integer.operand at source
  split at source
  · rename_i i p
    rcases source with a | ⟨b,rep⟩
    · exact input (numberCell a (h.integerSlot read (Named.named _ (C.Views.named_number a)))) r
    obtain ⟨idx,num,flag⟩ := fixedSlot b
    have got := h.integerSlot read (Named.named _ (C.Views.named_index idx))
    have val : Eval (C.Views.lookup vars c) (.load (.outer p)) (.fixed r) (r.decode x) := by
      cases p with
      | field => cases idx
      | name | deref => simp [Eval,C.Scalar.Expr.eval,C.Views.lookup,num,flag,b,got,rep]
    exact eval_cast_eq val (decoded r x)
  · exact input (h.integerArg read source) r

end Integer
end ViveProofs.Renderer.Views
