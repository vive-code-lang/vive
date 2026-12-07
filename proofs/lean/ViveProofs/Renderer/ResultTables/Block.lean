-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.ResultTables.Source
import Vive.Core.Native.ScalarC.Results
import ViveProofs.Renderer.Workers.Tables
import ViveProofs.Renderer.Words.Selection
import ViveProofs.Renderer.Groups.Execution

/-! The key becomes a bounded subscript. Decode the packed row from
    the same temporary across all the ordered writes to the frame. -/
namespace ViveProofs.Renderer.ResultTables
open Vive.Core Native Reference
open Vive.Core.ResultTables (Plan)
open Vive.C.Scalar
open Renderer.Workers
open ScalarC.Workers (binding outside)
open ScalarC.Results (row literal offset code writes adjust payload bounded fragment Sized)

variable {stored : Bool}
variable {w : Worker} {get : Lookup} {addr : Address} {store temps : Store} {x : Expr} {slots : Slots}
variable {p : Plan} {f : Vive.Core.ResultTables.Field} {v key base i : UInt64}

private abbrev held (temps : Store) (n : UInt64) := temps 0 = some ⟨.u64,some n.toNat,true⟩

private theorem current (has : held temps v) : WordVal ((State.mk store temps).lookup addr) row v := by
  simp [WordVal,Eval,row,Expr.eval,State.lookup,has]

private theorem capture (free : temps 0 = some ⟨.u64,old,true⟩) (val : Eval ((State.mk store temps).lookup addr) x ty v.toNat) :
    ∃ after, held after v ∧ ∀ k, (Action.assign (.temp 0) x).exec addr k ⟨store,temps⟩ = k ⟨store,after⟩ := by
  refine ⟨put temps 0 ⟨.u64,some v.toNat,true⟩,by rfl,fun k => ?_⟩
  unfold Eval at val
  simp [Action.exec,val,State.write,State.lookup,free,word_cast,guard]

private theorem lit (n : UInt64) : WordVal get (literal n) n := eval_literal (word_range n)

private theorem sub (src : WordVal get x key) (n : UInt64) :
    WordVal get (.binary .sub x (literal n)) (key-n) :=
  (eval_binary .sub src (lit n)).trans (Words.sub key n)

private theorem index (src : WordVal get x key) : WordVal get (offset x base) (key-base) := by
  unfold offset
  split
  · rename_i h
    simpa [eq_of_beq h] using src
  · exact sub src _

private theorem selected_index (size : p.data.words.size < 2^64) (src : WordVal get x key) :
    ∃ i : UInt64, i.toNat = p.position key ∧ WordVal get (ScalarC.Results.position x p) i := by
  let cap := UInt64.ofNat p.last
  have le : p.last < 2^64 := by unfold Plan.last; omega
  have count : cap.toNat = p.last := by simp [cap,UInt64.toNat_ofNat,Nat.mod_eq_of_lt le]
  have value := index (base:=p.base) src
  unfold Plan.position ScalarC.Results.position
  dsimp only
  cases p.total
  · exact ⟨_,rfl,value⟩
  · have val := Words.extreme_eval (op:=.lt) false (by decide) value (lit cap)
    refine ⟨_,?_,val⟩
    simp only [↓reduceIte,Bool.false_eq_true,IR.Cmp.eval,UInt64.lt_iff_toNat_lt,count]
    by_cases less : (key-p.base).toNat < p.last
    · simp [less, Nat.min_eq_left (Nat.le_of_lt less)]
    · simp [less, Nat.min_eq_right (Nat.le_of_not_gt less),count]

private theorem zero (has : WordVal get row v) : Test get (.binary .eq row (literal 0)) (v == 0) := by
  unfold Test
  rw [eval_binary .eq has (lit 0)]
  change some (truth (CType.u64.convert v.toNat == CType.u64.convert (UInt64.toNat 0))) = _
  rw [word_cast,word_cast]
  congr 2
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq,beq_iff_eq,←UInt64.toNat_inj]
  omega

private theorem value (has : WordVal get row v) : WordVal get (code f) (f.extract v) := by
  let n := UInt64.ofNat f.shift
  have shift : WordVal get (ScalarC.Workers.wordBinary .shr row (literal n)) (IR.Bin.shr.eval v n) :=
    (eval_binary .shr has (Words.eval_masked (lit n))).trans (Words.shr v n)
  have bits : WordVal get (if f.shift == 0 then row else ScalarC.Workers.wordBinary .shr row (literal n))
      (if f.shift == 0 then v else IR.Bin.shr.eval v n) := by
    split <;> assumption
  unfold code Vive.Core.ResultTables.Field.extract
  dsimp only
  by_cases all_ : f.mask == UInt64.ofNat (2^64-1)
  · simp only [all_,↓reduceIte]; exact bits
  · simp only [all_,Bool.false_eq_true,↓reduceIte]
    exact (eval_binary .band bits (lit f.mask)).trans (Words.band _ _)

private theorem publish (outputs : writes w fields = some body) (has : held temps v) (live : Aligned w addr store slots)
    (sep : Distinct w addr) :
    ∃ dest, execute addr body (exitTo label) ⟨store,temps⟩ = some ⟨label,dest⟩ ∧
      Aligned w addr dest (writeAll slots (fields.map fun c => (c.slot,c.extract v))) := by
  induction fields generalizing body slots store with
  | nil =>
    cases outputs
    exact ⟨store,rfl,live⟩
  | cons f more ih =>
    cases bound : binding w f.slot with
    | none => simp [writes,bound] at outputs
    | some dst =>
      by_cases word : dst.ty = .u64
      · cases rest : writes w more with
        | none => simp [guard,writes,bound,word,rest] at outputs
        | some tail =>
          simp [guard,writes,bound,word,rest] at outputs
          subst body
          have next : Aligned w addr (writeVar store addr dst (f.extract v).toNat) (writeAll slots [(f.slot,f.extract v)]) :=
            live.put sep bound (word.symm ▸ word_range (f.extract v)) (word.symm ▸ payload_word (f.extract v))
          obtain ⟨dest,done,stored⟩ := ih rest next
          refine ⟨dest,?_,stored⟩
          rw [execute_cons,live.assignWord bound word (value (current has))]
          exact done
      · simp [guard,writes,bound,word] at outputs; cases outputs

private theorem adjusted (bias : Bool) (outputs : writes w fields = some body) (has : held temps v)
    (live : Aligned w addr store slots) (sep : Distinct w addr) :
    ∃ dest, execute addr (adjust bias body) (exitTo label) ⟨store,temps⟩ = some ⟨label,dest⟩ ∧
      Aligned w addr dest (writeAll slots (fields.map fun c => (c.slot,c.extract (if bias then v-1 else v)))) := by
  cases bias with
  | false => exact publish outputs has live sep
  | true =>
    obtain ⟨after,ok,step⟩ := capture has (sub (current (store:=store) (addr:=addr) has) 1)
    obtain ⟨dest,go,done⟩ := publish (label:=label) outputs ok live sep
    refine ⟨dest,?_,done⟩
    simp only [adjust,↓reduceIte,execute_cons,step,go]

private theorem decoded (outputs : writes w p.fields = some body) (has : held temps v)
    (live : Aligned w addr store slots) (sep : Distinct w addr) :
    let goal := p.decode v
    ∃ dest, execute addr (payload p body) (exitTo (Vive.C.label p.hit)) ⟨store,temps⟩ =
      some ⟨Vive.C.label goal.1,dest⟩ ∧ Aligned w addr dest (writeAll slots goal.2) := by
  have body_ := adjusted (label:=Vive.C.label p.hit) p.bias outputs has live sep
  unfold payload Plan.decode
  dsimp only
  cases p.holes
  · exact body_
  · simp only [↓reduceIte,Bool.true_and,execute_cons]
    rw [branch_exec (zero (current has))]
    cases v == 0
    · exact body_
    · exact ⟨store,rfl,live⟩

private theorem limit (size : Sized p) (pos : i.toNat = p.position key) (ix : held temps i) :
    execute addr (bounded p body) k ⟨store,temps⟩ =
      execute addr (.branch (outside row p.data.words.size) (Vive.C.label p.miss) :: body) k ⟨store,temps⟩ := by
  unfold bounded
  split
  · rename_i h
    have enough : i.toNat < p.data.words.size := by
      rw [pos,Plan.position,if_pos h]
      unfold Plan.last
      have := size.1
      omega
    rw [execute_cons,branch_exec (outside_test (current ix) size.2)]
    simp [enough]
  · rfl

private theorem run (size : Sized p) (var : binding w p.slot = some src) (typed : src.ty = .u64)
    (outputs : writes w p.fields = some body) (read : readArg slots (.reg p.slot) = .ok key)
    (live : Aligned w addr store slots) (sep : Distinct w addr) :
    let goal := p.outcome key
    ∃ dest, (fragment p src body stored).exec addr store = some ⟨Vive.C.label goal.1,dest⟩ ∧
      Aligned w addr dest (writeAll slots goal.2) := by
  let init := State.enter [.u64] store
  have free : init.locals 0 = some ⟨.u64,none,true⟩ := rfl
  obtain ⟨i,same,expr⟩ := selected_index size.2 (live.load (locals:=init.locals) var typed read)
  obtain ⟨ix,ok,first⟩ := capture free expr
  have start (k) := first k
  change ∀ k, (Action.assign _ _).exec addr k (State.enter [.u64] store) = _ at start
  simp only [fragment,Fragment.exec_specified,execute_cons,start,Plan.outcome,Plan.value,← same]
  rw [limit size same ok,execute_cons,branch_exec (outside_test (current ok) size.2)]
  cases hit : p.data.words[i.toNat]? with
  | none =>
    have bad : ¬i.toNat < p.data.words.size := by simpa using hit
    simp only [bad,decide_false,Bool.not_false,↓reduceIte,Option.elim_none]
    exact ⟨store,rfl,live⟩
  | some n =>
    have enough := (Array.getElem?_eq_some_iff.mp hit).1
    obtain ⟨_,val⟩ := entry_value stored (current (addr:=addr) (store:=store) ok) hit
    obtain ⟨after,found,second⟩ := capture ok val
    simp only [enough,decide_true,Bool.not_true,Bool.false_eq_true,↓reduceIte,execute_cons,second,Option.elim_some]
    exact decoded outputs found live sep

theorem c_step (fetch : w.fetch (Vive.C.label pc) = some (.transfer (fragment p src body stored)))
    (size : Sized p) (var : binding w p.slot = some src) (typed : src.ty = .u64)
    (outputs : writes w p.fields = some body) (read : readArg slots (.reg p.slot) = .ok key)
    (live : Aligned w w.address store slots) (sep : Distinct w w.address) :
    let goal := p.outcome key
    ∃ dest, Program.step defs w ⟨Vive.C.label pc,store⟩ stack = .running w ⟨Vive.C.label goal.1,dest⟩ stack ∧
      Aligned w w.address dest (writeAll slots goal.2) := by
  obtain ⟨dest,go,done⟩ := run (stored:=stored) size var typed outputs read live sep
  exact ⟨dest,by simp only [Program.step,fetch,go],done⟩

end ViveProofs.Renderer.ResultTables
