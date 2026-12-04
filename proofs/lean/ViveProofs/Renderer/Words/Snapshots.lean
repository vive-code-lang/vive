-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ScalarC.Division
import ViveProofs.Renderer.Words.Formula

/-! Execution of immutable word snapshots, the zero check and the
    two unsigned C operations. -/
namespace ViveProofs.Renderer.Words.Division
open Vive.Core Native Reference
open Vive.C.Scalar
open Renderer.Workers
open ScalarC.Workers.Division
variable {get : Lookup} {addr : Address} {store temps : Store} {x y : Expr} {a b : UInt64}
variable {how : Check} {fail : String} {k : Continuation}

private theorem quotient_range (a b : UInt64) : CType.u64.Fits ((a.toNat : Int).tdiv b.toNat) := by
  rw [← Int.ofNat_tdiv, ← UInt64.toNat_div]
  exact word_range _

private theorem nonzero (nz : b ≠ 0) : (b.toNat : Int) ≠ 0 := by
  intro h
  apply nz
  apply UInt64.toNat_inj.mp
  change b.toNat = 0
  omega

theorem quotient (nz : b ≠ 0) :
    binary .div (number a) (number b) = some (number (a/b)) := by
  change (if CType.u64.convert b.toNat ≠ 0 ∧
    CType.u64.Fits ((CType.u64.convert a.toNat).tdiv (CType.u64.convert b.toNat)) then
      some (Number.mk .u64 ((CType.u64.convert a.toNat).tdiv (CType.u64.convert b.toNat))) else none) = _
  rw [word_cast,word_cast,if_pos ⟨nonzero nz,quotient_range a b⟩]
  simp only [number,UInt64.toNat_div,Int.ofNat_tdiv]

theorem remainder (nz : b ≠ 0) :
    binary .rem (number a) (number b) = some (number (a%b)) := by
  change (if CType.u64.convert b.toNat ≠ 0 ∧
    CType.u64.Fits ((CType.u64.convert a.toNat).tdiv (CType.u64.convert b.toNat)) then
      some (Number.mk .u64 ((CType.u64.convert a.toNat).tmod (CType.u64.convert b.toNat))) else none) = _
  rw [word_cast,word_cast,if_pos ⟨nonzero nz,quotient_range a b⟩]
  simp only [number,UInt64.toNat_mod,Int.ofNat_tmod]

private theorem zero_test (h : WordVal get y b) : Test get (.unary .logicalNot (.binary .ne y (.literal .int 0))) (b == 0) := by
  have ne : Test get (.binary .ne y (.literal .int 0)) (b != 0) := by
    unfold Test
    rw [eval_binary .ne h eval_zero]
    change some (truth (CType.u64.convert b.toNat != (0 : Int))) = _
    rw [word_cast]
    by_cases hb : b = 0
    · simp [hb]
    · simp [bne,beq_eq_false_iff_ne.mpr hb,beq_eq_false_iff_ne.mpr (nonzero hb)]
  unfold Test at ne ⊢
  rw [Expr.eval,ne]
  cases h : b == 0 <;> simp [bne,h,truth,unary]

theorem guards (denom : WordVal (s.lookup addr) y b) (tested : b = 0 → how = .test) :
    execute addr (guardZero how y fail) k s = if b = 0 then some ⟨fail,s.store⟩ else k s := by
  unfold guardZero
  split
  · simpa [execute_cons,execute_nil] using branch_exec (k := k) (no := fail) (zero_test denom)
  · rename_i h
    rw [if_neg (fun eq => h (tested eq))]
    rfl

private def capture (temps : Store) (i : Nat) (a : UInt64) := put temps i ⟨.u64,some a.toNat,false⟩

private def vacant := (State.enter [.u64,.u64] (fun _ => none)).locals

def captured (a b : UInt64) := capture (capture vacant 0 a) 1 b

private theorem init_const (cell : temps i = some ⟨.u64,none,true⟩)
    (e : WordVal ((State.mk store temps).lookup addr) x a) :
    (Action.initializeConst i x).exec addr k ⟨store,temps⟩ = k ⟨store,capture temps i a⟩ := by
  unfold WordVal Eval at e
  simp [Action.exec,cell,e,word_cast,capture]

abbrev Outer (addr : Address) (store : Store) (x : Expr) (a : UInt64) :=
  ∀ temps, WordVal ((State.mk store temps).lookup addr) x a

theorem snapshot (l : Outer addr store x a) (r : Outer addr store y b) :
    execute addr [.initializeConst 0 x,.initializeConst 1 y] k (State.enter [.u64,.u64] store) =
      k ⟨store,captured a b⟩ := by
  change (Action.initializeConst 0 x).exec addr ((Action.initializeConst 1 y).exec addr k) ⟨store,vacant⟩ = _
  rw [init_const (by rfl) (l vacant), init_const (by rfl) (r _)]
  rfl

theorem read_num : WordVal ((State.mk store (captured a b)).lookup addr) num a := rfl

theorem read_den : WordVal ((State.mk store (captured a b)).lookup addr) den b := rfl

def save (store : Store) (addr : Address) (dst : Option Variable) (a : UInt64) :=
  match dst with
  | some v => writeVar store addr v a.toNat
  | none => store

/-- The physical destination may be absent when its result is dead.
Every present destination names a writable uint64_t object. -/
def Room (addr : Address) (store : Store) (dst : Option Variable) :=
  ∀ v, dst = some v → v.ty = .u64 ∧ ∃ old, store (addr v.place) = some ⟨.u64,old,true⟩

theorem room (live : Aligned w addr store slots) (typed : IsWord (ScalarC.Workers.binding w i)) :
    Room addr store (ScalarC.Workers.binding w i) := by
  intro v hit
  have ty : v.ty = .u64 := by simpa [IsWord,hit] using typed
  exact ⟨ty,ty ▸ live.allocated hit⟩

theorem Room.after (first : Room addr store q) (next : Room addr store r) (n : UInt64) :
    Room addr (save store addr q n) r := by
  intro v hit
  obtain ⟨ty,was,cell⟩ := next v hit
  cases q with
  | none => exact ⟨ty,was,cell⟩
  | some u =>
    by_cases same : addr v.place = addr u.place
    · exact ⟨ty,some n.toNat,by simp [save,writeVar,put,same,(first u rfl).1]⟩
    · exact ⟨ty,was,by simp [save,writeVar,put,same,Ne.symm same,cell]⟩

/-- C assignment conversion at a writable destination, if the result is used. -/
def Stores (addr : Address) (store : Store) (dst : Option Variable) (full saved : UInt64) :=
  ∀ v, dst = some v → (∃ old, store (addr v.place) = some ⟨v.ty,old,true⟩) ∧ v.ty.convert full.toNat = saved.toNat

theorem Room.stores {x : UInt64} (h : Room addr store dst) : Stores addr store dst x x := by
  intro v hit
  obtain ⟨ty,cell⟩ := h v hit
  rw [ty]
  exact ⟨cell,word_cast x⟩

theorem Stores.after {x y : UInt64} (first : Stores addr store q a x) (next : Stores addr store r b y) :
    Stores addr (save store addr q x) r b y := by
  intro v hit
  obtain ⟨⟨old,cell⟩,cast_⟩ := next v hit
  refine ⟨?_,cast_⟩
  cases q with
  | none => exact ⟨old,cell⟩
  | some u =>
    by_cases same : addr v.place = addr u.place
    · obtain ⟨_,orig⟩ := (first u rfl).1
      rw [same,orig] at cell
      have ty : u.ty = v.ty := congrArg (fun o => o.ty) (Option.some.inj cell)
      exact ⟨some x.toNat,by simp [save,writeVar,put,same,ty]⟩
    · exact ⟨old,by simp [save,writeVar,put,same,Ne.symm same,cell]⟩

theorem store_cast (room_ : Stores addr store dst a saved)
    (eval : WordVal ((State.mk store temps).lookup addr) (.binary op num den) a) :
    execute addr (write dst op) k ⟨store,temps⟩ = k ⟨save store addr dst saved,temps⟩ := by
  cases dst with
  | none => rfl
  | some v =>
    obtain ⟨⟨_,cell⟩,cast_⟩ := room_ v rfl
    unfold WordVal Eval at eval
    simp [write,execute,executeWith,Action.exec,eval,State.write,State.lookup,cell,save,writeVar,cast_,guard]

theorem store_result_of (room_ : Room addr store dst)
    (eval : WordVal ((State.mk store temps).lookup addr) (.binary op num den) a) :
    execute addr (write dst op) k ⟨store,temps⟩ = k ⟨save store addr dst a,temps⟩ :=
  store_cast room_.stores eval

theorem store_result (live : Aligned w addr store slots) (typed : IsWord (ScalarC.Workers.binding w i))
    (eval : WordVal ((State.mk store temps).lookup addr) (.binary op num den) a) :
    execute addr (write (ScalarC.Workers.binding w i) op) k ⟨store,temps⟩ =
      k ⟨save store addr (ScalarC.Workers.binding w i) a,temps⟩ :=
  store_result_of (room live typed) eval

theorem aligned_save (live : Aligned w addr store slots) (sep : Distinct w addr)
    (typed : IsWord (ScalarC.Workers.binding w i)) (a : UInt64) :
    Aligned w addr (save store addr (ScalarC.Workers.binding w i) a) (slots.set! i (some (.word a))) := by
  cases var : ScalarC.Workers.binding w i with
  | none =>
    refine ⟨by intro j v hit; simpa using live.bound hit,?_⟩
    intro j v hit
    have diff : i ≠ j := by rintro rfl; rw [var] at hit; cases hit
    simpa [save,Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_ne diff] using live.object j v hit
  | some v =>
    have ty : v.ty = .u64 := by simpa [IsWord,var] using typed
    exact live.put sep var (ty.symm ▸ word_range a) (ty.symm ▸ payload_word a)

end ViveProofs.Renderer.Words.Division
