-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Effects

/-! Relate a Reference effect to the continuation, local values, and
    shared allocation contents of a parsed C statement. -/
namespace ViveProofs.Renderer.Views
open Vive Vive.Core Reference Native
open C.Views (Vars Block)
open Workers (WordVal word_cast)
variable {vars : Vars} {m : Memory} {s : Slots} {c : C.Views.Slots}

def Follows (b : Block) (vars : Vars) (m : Memory) (c : C.Views.Slots) (yes no : Nat) (effect : Effect) (homes : Locations := none) :=
  ∃ out, b.eval vars c m.regions =
    some (.running ⟨C.label (if effect.ok then yes else no),out,effect.mem.regions⟩) ∧
    Storage vars.length effect.mem effect.slots out homes ∧ Effects vars c out m effect.mem

theorem assignedWithin (h : Storage vars.length m s c homes) (dst : C.Views.number? vars target = some i)
    (ok : C.Views.Fits vars i x)
    (value : C.Views.value (C.Views.lookup vars c) expr = some x) :
    Follows (.assign target expr (C.label yes)) vars m c yes no ⟨true,s.set! i (some (.word x)),m⟩ homes := by
  refine ⟨_,?_,h.updated (number_bound dst) .word,.assign _ _⟩
  simp [Block.eval,value,h.boundedTarget dst ok]

theorem assigned (h : Storage vars.length m s c homes) (dst : C.Views.word? vars target = some i)
    (value : C.Views.value (C.Views.lookup vars c) expr = some x) :
    Follows (.assign target expr (C.label yes)) vars m c yes no ⟨true,s.set! i (some (.word x)),m⟩ homes :=
  assignedWithin h (wide dst).1 (by simp [C.Views.Fits,(wide dst).2]) value

private theorem readBoolean (h : Storage vars.length m s c homes) [Named homes vars]
    (src : C.Views.flag? vars p = some i) (read : readArg s (.reg i) = .ok x) :
    Eval (C.Views.lookup vars c) (.load (.outer p)) .boolean x.toNat := by
  obtain ⟨idx,n⟩ := flagSlot src
  have got := h.word read (Named.named i (C.Views.named_index idx))
  cases p with
  | name | deref => simp [Eval,C.Scalar.Expr.eval,C.Views.lookup,n,src,got]
  | field => simp [C.Views.flag?] at src

private theorem readFlag (h : Storage vars.length m s c homes) [Named homes vars]
    (src : C.Views.flag? vars p = some i) (read : readArg s (.reg i) = .ok x) :
    WordVal (C.Views.lookup vars c) (.cast .u64 (.load (.outer p))) x :=
  eval_cast_eq (readBoolean h src read) (word_range x)

private theorem readUnsigned (h : Storage vars.length m s c homes) [Named homes vars]
    (src : ViewC.reads vars a e) (read : readInteger s a = .ok x) :
    WordVal (C.Views.lookup vars c) (.cast .u64 e) x := by
  exact eval_cast_eq (h.integerArg read src) (word_range _)

private theorem intComparison (op : IntOp) (shape : op.src = IntDomain.word.rep) (out : op.dst = .word)
    (cmp : ViewC.intCompare op.fn = some f) (x y : UInt64) :
    op.eval x y = some (if f.eval x y then 1 else 0) := by
  have source (v : UInt64) : op.src.decode v = (v.toNat : Int) := by rw [shape,IntDomain.decode_word]
  have target (v : UInt64) : intWord (op.dst.rep.decode v) = v := by
    rw [out]
    exact IntRep.encode_decode64 false v
  have same : (x.toNat : Int) = (y.toNat : Int) ↔ x = y := by rw [← UInt64.toNat_inj]; omega
  cases kind : op.fn <;> simp [kind,ViewC.intCompare] at cmp
  all_goals
    subst f
    simp +decide [IntOp.eval,source,target,kind,IntFn.checked,IR.Cmp.eval,
      UInt64.lt_iff_toNat_lt,UInt64.le_iff_toNat_le,same] <;> split <;> rfl

private theorem assignFlag (h : Storage vars.length m s c homes)
    (target_ : C.Views.flag? vars target = some i) (result : Renderer.Test (C.Views.lookup vars c) expr b) :
    Follows (.assign target expr (C.label yes)) vars m c yes no
      ⟨true,s.set! i (some (.word (if b then 1 else 0))),m⟩ homes := by
  obtain ⟨idx,n⟩ := flagSlot target_
  have bound := index_bound idx
  refine ⟨_,?_,h.updated bound .word,.assign _ _⟩
  cases b <;> cases size : C.Views.word32 vars i <;>
    simp [Block.eval,C.Views.value,result,C.Views.putWord,n,target_,h.physical_bound bound,guard,size,C.Views.convert] <;> rfl

private theorem flagRange {x : UInt64} (h : x.toNat ≤ 1) : x = 0 ∨ x = 1 := by
  simp [← UInt64.toNat_inj]
  omega

theorem xorFlags (st : Storage vars.length m s c homes) [Named homes vars]
    (left : C.Views.flag? vars x = some i) (right : C.Views.flag? vars z = some j)
    (a : ∀ {v}, readArg s (.reg i) = .ok v → v.toNat ≤ 1)
    (b : ∀ {v}, readArg s (.reg j) = .ok v → v.toNat ≤ 1)
    (dst : C.Views.flag? vars target = some d)
    (run : runOp policy s m (.scalar d (.boolXor i j)) = .ok eff) :
    Follows (.assign target (.binary .ne (.load (.outer x)) (.load (.outer z))) (C.label y)) vars m c y n eff homes := by
  obtain ⟨_,both,done⟩ := Result.bind_ok run
  obtain ⟨u,first,rest⟩ := Result.bind_ok both
  obtain ⟨v,last,finish⟩ := Result.bind_ok rest
  cases finish
  cases done
  apply assignFlag st dst
  rw [Renderer.Test,eval_binary .ne (readBoolean st left first) (readBoolean st right last)]
  rcases flagRange (a first) with rfl | rfl <;> rcases flagRange (b last) with rfl | rfl <;> rfl

private theorem flagLiteral {get : C.Scalar.Lookup} (b : Bool) : Renderer.Test get (.literal .int (if b then 1 else 0)) b := by
  cases b <;> rfl

private theorem boolean (h : Storage vars.length m s c homes) [Named homes vars]
    (source : ViewC.boolean vars target i op expr) (ran : runOp policy s m (.scalar i op) = .ok effect) :
    Follows (.assign target expr (C.label yes)) vars m c yes no effect homes := by
  obtain ⟨value,read,more⟩ := Result.bind_ok ran
  unfold ViewC.boolean at source
  split at source
  · obtain ⟨dst,rfl,rfl⟩ := source
    cases read
    cases more
    exact assignFlag h dst (flagLiteral _)
  · obtain ⟨dst,rfl,src⟩ := source
    obtain ⟨x,live,ok⟩ := Result.bind_ok read
    cases ok
    cases more
    exact assigned h dst (integer (readFlag h src live))
  · obtain ⟨dst,shape,out,rel,rfl,rfl,aa,bb⟩ := source
    obtain ⟨cmp,r,c⟩ := Option.map_eq_some.mp rel
    cases c
    obtain ⟨x,left,next⟩ := Result.bind_ok read
    obtain ⟨y,right,eval⟩ := Result.bind_ok next
    simp [intComparison _ shape out r,out,integerValue,show IntDomain.word ≠ .octet by decide] at eval
    cases eval
    cases more
    exact assignFlag h dst (Words.cmp cmp (readUnsigned h aa left) (readUnsigned h bb right))
  · contradiction

theorem assignments (h : Storage vars.length m s c homes) [Named homes vars] (layout : Descriptors vars s) (source : ViewC.assignments vars target expr op)
    (ran : runOp policy s m op = .ok effect) :
    Follows (.assign target expr (C.label yes)) vars m c yes no effect homes := by
  unfold ViewC.assignments at source
  split at source
  · obtain ⟨_,read,e⟩ := Result.bind_ok ran
    cases e
    exact assigned h source.1 (integer (h.arg read source.2))
  · obtain ⟨_,left,rest⟩ := Result.bind_ok ran
    obtain ⟨_,right,e⟩ := Result.bind_ok rest
    cases e
    exact assigned h source.1 (integer (h.binary source.2 left right))
  · obtain ⟨_,read,e⟩ := Result.bind_ok ran
    cases e
    exact assigned h source.1 (integer (h.extent read layout source.2))
  · exact boolean h source ran
  · contradiction

theorem branch (h : Storage vars.length m s c homes) [Named homes vars] (source : ViewC.binary vars (some (ViewC.compare f)) a b expr)
    (ran : runOp policy s m (.cmp f a b) = .ok effect) :
    Follows (.branch expr (C.label yes) (C.label no)) vars m c yes no effect homes := by
  obtain ⟨x,left,rest⟩ := Result.bind_ok ran
  obtain ⟨y,right,e⟩ := Result.bind_ok rest
  cases e
  refine ⟨_,?_,h,.refl⟩
  simp [Block.eval,h.cmp source left right]
  cases f.eval x y <;> rfl

theorem cleared (h : Storage vars.length m s c homes) (i : Nat) :
    Follows (.jump (C.label yes)) vars m c yes no ⟨true,s.set! i none,m⟩ homes :=
  ⟨c,rfl,h.clear i,.refl⟩

end ViveProofs.Renderer.Views
