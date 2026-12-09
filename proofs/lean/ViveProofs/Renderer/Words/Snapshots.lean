-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ScalarC.Division
import ViveProofs.Renderer.Words.Formula
import ViveProofs.Renderer.Words.Narrow

/-! Execution of immutable word snapshots, the zero check and the
    two unsigned C operations. -/
namespace ViveProofs.Renderer.Words.Division
open Vive.Core Native Reference
open Vive.C.Scalar
open Renderer.Workers
open ScalarC.Workers.Division
variable {get : Lookup} {addr : Address} {store temps : Store} {x y : Expr} {a b : UInt64}
variable {how : Check} {fail : String} {k : Continuation}

open CType (wordWidth)
variable {small : Bool}

abbrev Limits (small : Bool) (a b : UInt64) :=
  (small → a.toNat < 2^32) ∧ (small → b.toNat < 2^32)

theorem limits (bound : Narrow.BoundedBy upper slots) (width : Precision upper small lhs rhs)
    (left : readArg slots lhs = .ok a) (right : readArg slots rhs = .ok b) : Limits small a b :=
  ⟨fun h => Narrow.below bound (width h).1 left, fun h => Narrow.below bound (width h).2 right⟩

private theorem nonzero (nz : b ≠ 0) : (b.toNat : Int) ≠ 0 := by
  intro h
  apply nz
  apply UInt64.toNat_inj.mp
  change b.toNat = 0
  omega

def sized (small : Bool) (n : UInt64) : Number := ⟨wordWidth small, n.toNat⟩

theorem snapshot_fit (n : UInt64) (bound : small → n.toNat < 2^32) :
    (wordWidth small).Fits n.toNat := by
  cases small with
  | false => exact word_range n
  | true => exact unsigned_fits .u32 rfl (bound rfl)

theorem results (left : small → a.toNat < 2^32) (right : small → b.toNat < 2^32) (nz : b ≠ 0) :
    binary .div (sized small a) (sized small b) = some (sized small (a/b)) ∧
    binary .rem (sized small a) (sized small b) = some (sized small (a%b)) := by
  have same : (wordWidth small).common (wordWidth small) = wordWidth small := by cases small <;> rfl
  have quotient : (wordWidth small).Fits ((a.toNat : Int).tdiv b.toNat) := by
    rw [← Int.ofNat_tdiv,← UInt64.toNat_div]
    apply snapshot_fit
    intro active
    rw [UInt64.toNat_div]
    exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (left active)
  simp only [binary,sized,same,convert_id (snapshot_fit a left),convert_id (snapshot_fit b right),
    if_pos (show (b.toNat : Int) ≠ 0 ∧ _ from ⟨nonzero nz,quotient⟩),UInt64.toNat_div,UInt64.toNat_mod,
    Int.ofNat_tdiv,Int.ofNat_tmod,and_self]

theorem quotient (nz : b ≠ 0) :
    binary .div (number a) (number b) = some (number (a/b)) :=
  (results (small:=false) (by simp) (by simp) nz).1

theorem remainder (nz : b ≠ 0) :
    binary .rem (number a) (number b) = some (number (a%b)) :=
  (results (small:=false) (by simp) (by simp) nz).2

abbrev Sized (small : Bool) (get : Lookup) (e : Expr) (n : UInt64) := Eval get e (wordWidth small) n.toNat

private theorem zero_test (h : Sized small get y b) (fits : small → b.toNat < 2^32) : Test get (.unary .logicalNot (.binary .ne y (.literal .int 0))) (b == 0) := by
  have ne : Test get (.binary .ne y (.literal .int 0)) (b != 0) := by
    unfold Test
    rw [eval_binary .ne h eval_zero]
    have same : (wordWidth small).common .int = wordWidth small := by cases small <;> rfl
    have zero : (wordWidth small).convert 0 = 0 := by cases small <;> rfl
    simp only [binary,same,zero,convert_id (snapshot_fit b fits)]
    by_cases hb : b = 0
    · simp [hb]
    · simp [bne,beq_eq_false_iff_ne.mpr hb,beq_eq_false_iff_ne.mpr (nonzero hb)]
  unfold Test at ne ⊢
  rw [Expr.eval,ne]
  cases h : b == 0 <;> simp [bne,h,truth,unary]

theorem guards (denom : Sized small (s.lookup addr) y b) (fit : small → b.toNat < 2^32) (tested : b = 0 → how = .test) :
    execute addr (guardZero how y fail) k s = if b = 0 then some ⟨fail,s.store⟩ else k s := by
  unfold guardZero
  split
  · simpa [execute_cons,execute_nil] using branch_exec (k := k) (no := fail) (zero_test denom fit)
  · rename_i h
    rw [if_neg (fun eq => h (tested eq))]
    rfl

private def capture (small : Bool) (temps : Store) (i : Nat) (a : UInt64) := put temps i ⟨wordWidth small,some a.toNat,false⟩

private def vacant (small : Bool) := (State.enter [wordWidth small,wordWidth small] (fun _ => none)).locals

def captured (small : Bool) (a b : UInt64) := capture small (capture small (vacant small) 0 a) 1 b

private theorem init_const (cell : temps i = some ⟨wordWidth small,none,true⟩) (bound : small → a.toNat < 2^32)
    (e : WordVal ((State.mk store temps).lookup addr) x a) :
    (Action.initializeConst i x).exec addr k ⟨store,temps⟩ = k ⟨store,capture small temps i a⟩ := by
  unfold WordVal Eval at e
  simp [Action.exec,cell,e,convert_id (snapshot_fit a bound),capture]

abbrev Outer (addr : Address) (store : Store) (x : Expr) (a : UInt64) :=
  ∀ temps, WordVal ((State.mk store temps).lookup addr) x a

theorem snapshot (left : small → a.toNat < 2^32) (right : small → b.toNat < 2^32) (l : Outer addr store x a) (r : Outer addr store y b) :
    execute addr [.initializeConst 0 x,.initializeConst 1 y] k (State.enter [wordWidth small,wordWidth small] store) =
      k ⟨store,captured small a b⟩ := by
  change (Action.initializeConst 0 x).exec addr ((Action.initializeConst 1 y).exec addr k) ⟨store,vacant small⟩ = _
  rw [init_const (by rfl) left (l _), init_const (by rfl) right (r _)]
  rfl

theorem read_num : Sized small ((State.mk store (captured small a b)).lookup addr) num a := rfl

theorem read_den : Sized small ((State.mk store (captured small a b)).lookup addr) den b := rfl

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
    (eval : Eval ((State.mk store temps).lookup addr) (.binary op num den) ty a.toNat) :
    execute addr (write dst op) k ⟨store,temps⟩ = k ⟨save store addr dst saved,temps⟩ := by
  cases dst with
  | none => rfl
  | some v =>
    obtain ⟨⟨_,cell⟩,cast_⟩ := room_ v rfl
    unfold Eval at eval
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
