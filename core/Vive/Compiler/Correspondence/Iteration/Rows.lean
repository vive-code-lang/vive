-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Iteration.State
import Vive.Compiler.Correspondence.Iteration.Lookup

/-! A table row obtains its endpoints by calling the same literal
    worker at consecutive keys. Each iteration calls a second worker
    with the current absolute index to obtain the authored binder. -/
namespace Vive.Compiler.Correspondence.Iteration
open Core.IR.Arg (onRegister)
open Core Reference Frame Frame.Order

def RowPoint.trace (r : Range) (row : Row) (s : Slots) (ok : Bool) (t : Slots) : RowPoint → List Mark
  | .lower =>
    match ok,readArg s r.first with
    | false,.ok key => [.rejected row key.toNat]
    | _,_ => []
  | .upper =>
    match ok,readArg s r.first,readArg t (.reg r.index),readArg t (.reg r.limit) with
    | true,.ok key,.ok i,.ok n => [.selected row key.toNat i.toNat n.toNat, .begin i.toNat n.toNat]
    | false,.ok key,_,_ => [.rejected row key.toNat]
    | _,_,_,_ => []
  | .fetch =>
    match ok,readArg s (.reg r.index),readArg t (.reg row.dst) with
    | true,.ok i,.ok w => [.received i.toNat (.table row.payload.words) w]
    | _,_,_ => []
  | _ => []

variable {r : Range}

theorem Range.rowAt_mem {row : Row} (h : r.rowAt pc = some (row,point)) : r.row = some row := by
  cases source : r.row <;> cases step : r.pointAt pc <;> simp_all [Range.rowAt]

private theorem stage (found : r.row = some row) (held : RowPhase.holds r row s cursor pending) :
    r.tracks (.row pending) s cursor := by
  intro other source
  cases Option.some.inj (source.symm.trans found)
  exact held

private theorem setOther (separate : arg ≠ .reg dst) (w : UInt64) :
    readArg (s.set! dst (some (.word w))) arg = readArg s arg := by
  cases arg with
  | lit _ => rfl
  | reg slot => exact read_limit (by intro eq; cases eq; contradiction) w

private theorem callOther (ran : Performs g d pol s (.call name [] [slot] []) sample ok t)
    (other : arg ≠ .reg slot) : readArg t arg = readArg s arg := by
  apply stableArg ran
  cases arg with
  | lit _ => rfl
  | reg i => simp_all [onRegister,Homes.stable,Core.Range.preservesSlot,Core.Range.writtenSlots]

private theorem indexSucc {values : Array UInt64} {key : UInt64} (fits : values.size < 2^64)
    (valid : values[key.toNat]? = some x) : (key+1).toNat = key.toNat+1 := by
  have lt : key.toNat < values.size := by
    by_cases no : key.toNat < values.size
    · exact no
    rw [Array.getElem?_eq_none (Nat.le_of_not_gt no)] at valid
    cases valid
  rw [UInt64.toNat_add]
  change (key.toNat + 1) % (2^64) = _
  exact Nat.mod_eq_of_lt (by omega)

theorem Valid.rowStep (valid : Valid r p width) (here : r.rowAt pc = some (row,point)) (enter : point.entered phase)
    (fits : s.size = width) (ran : Performs p.graph dec policy s (point.op r row p.context.named) sample ok t)
    (inv : r.tracks phase s cursor) :
    ∃ next, Chain cursor (point.trace r row s ok t) next ∧ r.tracks (point.after ok) t next := by
  have found := Range.rowAt_mem here
  obtain ⟨_,offsets,values,small,_,_,hi,dst,di,db,ai,ab,_,_,exclusive⟩ := valid.rows row (by simp [found])
  have idx := valid.reserved.1
  have ib := valid.reserved.2.1
  rw [←fits] at idx hi dst
  cases point <;> simp only [RowPoint.entered,beq_iff_eq] at enter <;>
    simp only [RowPoint.op] at ran <;> simp only [RowPoint.after] <;> try subst phase
  case start =>
    obtain ⟨key,read,rfl⟩ := set_index ran
    exact ⟨cursor,.nil,stage found ⟨key,(setOther ai key).trans read,read_index idx key⟩⟩
  case lower =>
    obtain ⟨key,read,slot⟩ := inv row found
    obtain ⟨exit_,out⟩ := row.offsets.call offsets slot idx ran
    have held := (callOther ran ai).trans read
    cases lo : row.offsets.words[key.toNat]? <;> simp only [lo,Option.isSome,Option.getD] at exit_ out <;>
      subst ok <;> simp only [RowPoint.trace,read,Bool.not_false,Bool.not_true,Bool.false_eq_true,↓reduceIte]
    · exact ⟨cursor,.cons (.rejected (by simp [Row.bounds,lo])) .nil,trivial⟩
    · exact ⟨cursor,.nil,stage found ⟨key,_,held,out,lo⟩⟩
  case successor =>
    obtain ⟨key,x,read,slot,lo⟩ := inv row found
    rw [next_index ran read]
    exact ⟨cursor,.nil,stage found ⟨key,x,(setOther ab _).trans read,(read_limit ib.symm _).trans slot,
      lo,read_index hi _⟩⟩
  case upper =>
    obtain ⟨key,x,read,slot,lo,bound⟩ := inv row found
    obtain ⟨exit_,out⟩ := row.offsets.call offsets bound hi ran
    simp only [indexSucc small lo] at exit_ out
    have left := (callOther ran (by simp [ib])).trans slot
    cases right : row.offsets.words[key.toNat+1]? <;>
      simp only [right,Option.isSome,Option.getD] at exit_ out <;> subst ok <;>
      simp only [RowPoint.trace,read,left,out,Bool.not_false,Bool.false_eq_true,↓reduceIte]
    · exact ⟨cursor,.cons (.rejected (by simp [Row.bounds,lo,right])) .nil,trivial⟩
    · refine ⟨_,.cons (.selected (by simp [Row.bounds,lo,right])) (.cons .begin .nil),?_⟩
      intro b got
      cases Except.ok.inj (out.symm.trans got)
      exact ⟨x,left,by simp [endAt,exclusive]⟩
  case copy =>
    obtain ⟨i,upper,left,right,lt,h⟩ := inv
    obtain ⟨index,read,rfl⟩ := set_index ran
    cases Except.ok.inj (left.symm.trans read)
    exact ⟨cursor,.nil,stage found ⟨i,upper,(read_limit di _).trans left,(read_limit db _).trans right,
      lt,h,read_index dst _⟩⟩
  case fetch =>
    obtain ⟨i,upper,left,right,lt,rfl,arg⟩ := inv row found
    obtain ⟨exit_,out⟩ := row.payload.call values arg dst ran
    have l := (callOther ran (by simp [di.symm])).trans left
    have u := (callOther ran (by simp [db.symm])).trans right
    cases at_ : row.payload.words[i.toNat]? <;> simp only [at_,Option.isSome,Option.getD] at exit_ out <;>
      subst ok <;> simp only [RowPoint.trace,left,out,Bool.false_eq_true,↓reduceIte]
    · exact ⟨_,.nil,trivial⟩
    · exact ⟨_,.cons (.received lt at_) .nil,i,upper,l,u,lt,rfl⟩

end Vive.Compiler.Correspondence.Iteration
