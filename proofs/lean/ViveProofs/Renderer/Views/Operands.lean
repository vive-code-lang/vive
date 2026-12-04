-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Storage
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

theorem number_bound {p : Place} (pos : C.Views.number? vars p = some i) : i < vars.length := by
  unfold C.Views.number? at pos
  split at pos
  · contradiction
  have yes := (Option.filter_eq_some.mp pos).2
  cases h : vars[i]? with
  | none => simp [h] at yes
  | some v => exact (List.getElem?_eq_some_iff.mp h).1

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

theorem numberCell {p : Place} (pos : C.Views.number? vars p = some i) (x : readWord c i = some n) :
    Eval (C.Views.lookup vars c) (.load (.outer p)) (if C.Views.word32 vars i then .u32 else .u64) n.toNat := by
  cases p
  case field => simp [C.Views.number?] at pos
  all_goals simp [Eval,Expr.eval,C.Views.lookup,pos,x]; rfl

theorem cell {p : Place} (pos : word? vars p = some i) (x : readWord c i = some n) :
    WordVal (C.Views.lookup vars c) (.load (.outer p)) n := by
  obtain ⟨slot,ty⟩ := wide pos
  simpa [WordVal,ty] using numberCell slot x

theorem sizeField (found : getView vars c p = some d) :
    WordVal (C.Views.lookup vars c) (.load (.outer (.field p "len"))) d.len := by
  simp [WordVal,Eval,Expr.eval,C.Views.lookup,found]; rfl

theorem Storage.arg (h : Storage n m s c homes) [Named homes vars] (read : readArg s operand = .ok x) (source : ViewC.reads vars operand e) :
    WordVal (C.Views.lookup vars c) e x := by
  unfold ViewC.reads at source
  split at source
  · cases read
    obtain ⟨rfl,rfl⟩ := source
    exact eval_literal (word_range _)
  · exact cell source (h.wideWord source read)
  · obtain ⟨rfl,pos⟩ := source
    have value_ := numberCell pos (h.number pos read)
    rw [WordVal,Eval,Expr.eval,value_]
    simp [C.Scalar.converted,word_cast]
  · contradiction

theorem Storage.extent (h : Storage n m s c homes) (read : readLength s i = .ok x) (source : ViewC.length vars i e) :
    WordVal (C.Views.lookup vars c) e x.toUInt64 := by
  unfold ViewC.length at source
  split at source
  · obtain ⟨d,found,eq⟩ := h.length read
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

end ViveProofs.Renderer.Views
