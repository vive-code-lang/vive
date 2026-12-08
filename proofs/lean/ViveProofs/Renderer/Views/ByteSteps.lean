-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Steps
import Vive.Core.Optimize.IndexedAccess

/-! An actual parsed C branch selects the same byte address and
    continuation as its selected primitive. Distinct descriptors can
    name overlapping ranges of the shared array object. -/
namespace ViveProofs.Renderer.Views
open Vive Vive.Core Reference Native
open C.Views (Vars Block Transfer)
open Library.Bytes.Access (Probe)
variable {vars : Vars} {m : Memory} {s : Slots} {c : C.Views.Slots} {t : Transfer}

private theorem room (bound : Encodes d v) (loaded : C.Views.getView vars c t.view = some d)
    (idx : Workers.WordVal (C.Views.lookup vars c) t.index x) :
    Renderer.Test (C.Views.lookup vars c) t.toOperands.room (x.toNat < v.length) := by
  simpa only [Transfer.Operands.room,UInt64.lt_iff_toNat_lt,bound.length] using
    (asWord idx).lt (asWord (sizeField loaded))

def Positioned (s : Slots) (op : Op) :=
  ∀ {i idx width v x}, Optimizer.Access.ofOp op = some ⟨.bytes,i,idx,width⟩ →
    readByteView s i = .ok v → readArg s idx = .ok x → x.toNat + width ≤ v.length

def Narrow (s : Slots) : Op → Prop
  | .byteStore _ _ arg layout => ∀ {v}, readArg s arg = .ok v → v ≤ layout.maxValue
  | _ => True

variable {get : C.Scalar.Lookup} {b size : Bool}

private theorem testedRead {ok : Prop} [Decidable ok] (test : Renderer.Test get e (decide ok)) (omit_ : b = false → ok) :
    C.Views.enabled get (ViewC.readTest b e) = some (decide ok) := by
  cases b
  · simp [C.Views.enabled,ViewC.readTest,omit_ rfl]
  · exact condition test

private theorem testedWrite {ok : Prop} [Decidable ok] {y : UInt64}
    (room_ : Renderer.Test get e (decide ok)) (value_ : Workers.WordVal get val y)
    (omitRoom : b = false → ok) (omitSize : size = false → y ≤ 255) :
    C.Views.enabled get (ViewC.writeTest b size e val) = some (decide (ok ∧ y ≤ 255)) := by
  have width := (asWord value_).bound
  cases b <;> cases size
  · simp [C.Views.enabled,ViewC.writeTest,omitRoom rfl,omitSize rfl]
  · simpa [C.Views.enabled,ViewC.writeTest,omitRoom rfl,ByteAccess.Parsing.small] using condition width
  · simpa [C.Views.enabled,ViewC.writeTest,omitSize rfl] using condition room_
  · simpa [C.Views.enabled,ViewC.writeTest,ByteAccess.Parsing.small] using condition (eval_and room_ width)

private theorem refused {cond : Option C.Scalar.Expr} (h : Storage vars.length m s c homes) (failure : cond.isSome → t.failure = some (C.label no))
    (fail : C.Views.enabled (C.Views.lookup vars c) cond = some false) :
    Follows (.byte cond t) vars m c yes no ⟨false,s,m⟩ homes := by
  have present : cond.isSome := by cases cond <;> simp [C.Views.enabled] at *
  refine ⟨_,?_,h,.refl⟩
  simp [Block.eval,C.Views.access,fail,failure present]

theorem testedByte (h : Storage vars.length m s c homes) [Named homes vars] (source : ViewC.byteWith bounds size vars test t op)
    (success : t.success = C.label yes) (failure : test.isSome → t.failure = some (C.label no))
    (positioned : bounds = false → Positioned s op) (fits : size = false → Narrow s op)
    (ran : runOp policy s m op = .ok effect) :
    Follows (.byte test t) vars m c yes no effect homes := by
  unfold ViewC.byteWith at source
  split at source
  · rename_i dst src index
    split at source <;> try contradiction
    rename_i place action
    obtain ⟨target,ptr,idx,rfl⟩ := source
    obtain ⟨v,readV,rest⟩ := Result.bind_ok ran
    obtain ⟨x,readX,_⟩ := Result.bind_ok rest
    obtain ⟨d,found,_,enc,backed⟩ := h.binding readV ptr
    let p : Probe := ⟨policy,m,v,x,0⟩
    have res := (p.load (dst := dst) readV readX).symm.trans ran
    have expr := h.arg readX idx
    have reach : bounds = false → x.toNat < v.length := fun h => positioned h (width := 1) rfl readV readX
    have check := testedRead (room enc found expr) reach
    cases res
    by_cases hit : x.toNat < v.length
    · simp only [p,Probe.readable,hit,decide_true,↓reduceIte]
      refine ⟨_,?_,h.updated (number_bound target) .word,.assign _ _⟩
      simp [Block.eval,C.Views.access,check,hit,integer expr,action,found,enc.read (backed.live hit) hit,
        h.octetTarget target,success,Probe.prior]
    · simp only [p,Probe.readable,hit,decide_false,Bool.false_eq_true,↓reduceIte]
      exact refused h failure (by simp [check,hit])
  · rename_i dst index val
    split at source <;> try contradiction
    rename_i value action
    obtain ⟨ptr,idx,w,rfl⟩ := source
    obtain ⟨v,readV,rest⟩ := Result.bind_ok ran
    obtain ⟨x,readX,tail⟩ := Result.bind_ok rest
    obtain ⟨y,readY,_⟩ := Result.bind_ok tail
    obtain ⟨d,found,editable,enc,backed⟩ := h.binding readV ptr
    let p : Probe := ⟨policy,m,v,x,y⟩
    have res := (p.store readV readX readY).symm.trans ran
    have expr := h.arg readX idx
    have rhs := h.arg readY w
    have reach : bounds = false → x.toNat < v.length := fun h => positioned h (width := 1) rfl readV readX
    have narrow : size = false → y ≤ 255 := fun h => fits h readY
    have check : C.Views.enabled (C.Views.lookup vars c) (ViewC.writeTest bounds size t.toOperands.room value) =
        some p.storable := by
      simpa only [p,Probe.storable,enc.external,and_true] using testedWrite (room enc found expr) rhs reach narrow
    cases res
    by_cases hit : p.storable
    · have ok : x.toNat < v.length := (of_decide_eq_true hit).1
      have edit := (p.edited (backed.live ok) hit).confined
      simp only [hit,↓reduceIte]
      refine ⟨_,?_,h.after edit,.write (confined ptr editable enc edit)⟩
      simp [Block.eval,C.Views.access,check,hit,integer expr,integer rhs,action,editable,
        enc.store (backed.live ok) ok,success,Probe.after,p]
    · simp only [Bool.eq_false_iff.mpr hit,Bool.false_eq_true,↓reduceIte]
      exact refused h failure (by simp [check,hit])
  · contradiction

theorem byteSteps (h : Storage vars.length m s c homes) [Named homes vars] (source : ViewC.byte vars test t op)
    (success : t.success = C.label yes) (failure : t.failure = some (C.label no))
    (ran : runOp policy s m op = .ok effect) :
    Follows (.byte test t) vars m c yes no effect homes :=
  testedByte h source success (fun _ => failure) (by simp) (by simp) ran

end ViveProofs.Renderer.Views
