-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Motion.Check
import ViveProofs.Renderer.Motion.Alternates
import ViveProofs.Renderer.Views.Operands

/-! Interpret the worker's wide objects and private cells as the
    integer store used by the scalar motion lemmas. Projection gives
    the same loaded values at ordinary places, including vacancies. -/
namespace ViveProofs.Renderer.Views.Motion
open Vive C.Views C.Views.Motion
open C.Scalar (Expr Place)
open C.Scalar.Motion (Need Memo)
variable {vars : Vars} {s t : Slots} {n d : Need}

abbrev addr := C.Views.Motion.address
abbrev scalar := Renderer.Motion.cell
abbrev get := C.Views.Motion.load

abbrev Facts (vars : Vars) (n : Need) (s : Slots) := Renderer.Motion.Facts n (addr vars) (store vars s)

theorem resident (slot : readWord s i = some value_) : store vars s i = some (scalar value_) := by
  simp [store,slot,integerCell,scalar,Renderer.Motion.cell]

theorem extract (slot : store vars s i = some (scalar value_)) : readWord s i = some value_ := by
  cases hit : readWord s i with
  | none =>
    unfold store at slot
    split at slot <;> simp [hit,scalar,Renderer.Motion.cell] at slot
  | some w =>
    rw [resident hit] at slot
    have h : w.toNat = value_.toNat := Int.ofNat.inj (by simpa [scalar,Renderer.Motion.cell] using slot)
    rw [UInt64.toNat_inj.mp h]

theorem present (src : readWord s i = some value_) : i < s.size := by
  by_cases ok : i < s.size
  · exact ok
  · simp [readWord,Array.getElem?_eq_none (Nat.le_of_not_gt ok)] at src

theorem agrees (same : s[i]? = t[i]?) : store vars s i = store vars t i := by
  simp only [store,readWord,same]

theorem assigned (bound : i < s.size) :
    store vars (s.set! i (some (.word v))) = C.Scalar.put (store vars s) i (scalar v) := by
  funext k
  unfold C.Scalar.put
  split
  · subst k
    exact resident (by simp [readWord,bound])
  · rename_i neq
    exact agrees (by simp [neq])

theorem position (known : ordinary vars p) : word? vars p = some (addr vars p) := by
  obtain ⟨i,hit⟩ := Option.isSome_iff_exists.mp known.1
  simp [addr,C.Views.Motion.address,known.2,hit,(wide hit).1]

theorem primary (known : ordinary vars p) : get vars s (.outer p) = lookup vars s (.outer p) := by
  have hp := position known
  have ⟨num,size⟩ := wide hp
  change store vars s (addr vars p) = _
  rw [store,if_pos (word_bound hp)]
  cases p with
  | field _ _ => simp [C.Views.number?] at num
  | name id =>
    cases hit : readWord s (addr vars (.name id)) <;> simp [lookup,num,size,hit]
  | deref base =>
    cases hit : readWord s (addr vars (.deref base)) <;> simp [lookup,num,size,hit]

theorem evaluation {e : Expr} (known : Primary vars e) :
    e.eval (get vars s) ops = e.eval (lookup vars s) ops := by
  apply Scoped.reads_value
  intro o h
  cases o with
  | temp => exact (known _ h).elim
  | outer p => exact primary (known _ h)

theorem origin (in_ : ordinary vars p) : addr vars p < vars.length := word_bound (position in_)

theorem spill (in_ : (ordinal p).isSome) : vars.length ≤ addr vars p := by
  obtain ⟨i,hit⟩ := Option.isSome_iff_exists.mp in_
  simp [addr,C.Views.Motion.address,hit]

theorem toWord_number (n : UInt64) : C.Views.toWord (Words.number n) = n := by
  simp [C.Views.toWord,Words.number,Workers.word_cast]

theorem keyed (known : physical vars p) : C.Views.number? vars p = some (addr vars p) := by
  obtain ⟨i,hit⟩ := Option.isSome_iff_exists.mp known.1
  simp [addr,C.Views.Motion.address,known.2,hit]

theorem localCell (known : physical vars p) : addr vars p < vars.length := number_bound (keyed known)

private theorem expanded (known : physical vars p) :
    (Expr.load (.outer p)).eval (get vars s) = (Expr.cast .u64 (.load (.outer p))).eval (lookup vars s) := by
  have num := keyed known
  have ptr : get vars s (.outer p) = (readWord s (addr vars p)).map (fun w => integerCell w) := by
    change store vars s (addr vars p) = _
    rw [store,if_pos (localCell known)]
  simp only [Expr.eval,ptr]
  cases p with
  | field => simp [C.Views.number?] at num
  | name id =>
    cases hit : readWord s (addr vars (.name id)) <;>
      simp [lookup,num,hit,integerCell,C.Scalar.converted,Workers.word_cast]
  | deref base =>
    cases hit : readWord s (addr vars (.deref base)) <;>
      simp [lookup,num,hit,integerCell,C.Scalar.converted,Workers.word_cast]

theorem spelling (ok : Spelling vars e v) : e.eval (get vars s) = v.eval (lookup vars s) := by
  induction ok with
  | plain h => exact evaluation h
  | widen h => exact expanded h
  | binary _ _ a b => simp [Expr.eval,a,b]

theorem reload (ok : Facts vars n s) (assigned_ : Reload n u e) (regular : Spelling vars e actual) :
    readWord s (addr vars u.key) = C.Views.value (lookup vars s) actual := by
  obtain ⟨m,hit,key,same⟩ := assigned_
  obtain ⟨v,found,got⟩ := (ok.saved m hit).value
  have want := Renderer.Motion.projected (want := some e) ok hit
  rw [same] at want
  change (e.eval (get vars s)).map C.Scalar.Number.val = _ at want
  rw [spelling regular,Renderer.Motion.value,got] at want
  obtain ⟨q,endpoint,match_⟩ := Option.map_eq_some'.mp want
  rw [←key,extract found]
  simp [C.Views.value,endpoint,C.Views.toWord,match_,Words.number,Workers.word_cast]

end ViveProofs.Renderer.Views.Motion
