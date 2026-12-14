-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Objects.Bulk.Ready
import Vive.C.Objects.Bulk.Execution
import Vive.Core.Native.ObjectC.Machine.Storage

namespace ViveProofs.Renderer.Objects.Bulk
open Vive Vive.C.Objects Vive.C.Objects.Bulk Machine
open Core.Native.ObjectC.Machine (convert_word word_cast)
open C.Scalar (Expr Place Number CType)
variable {p : Counter c g} {j : Job} {s : Slots} {i : UInt64}

theorem scalarRead {a : Place} (direct : ¬(a matches .field ..))
    (index_ : Machine.index vars a = some k) (kind_ : numeric vars a = some t)
    (value : s[k]? = some (some (.number i))) :
    (Bulk.load a).eval (lookup vars s) = some (C.Scalar.converted t i.toNat) := by
  have eq : lookup vars s (.outer a) = scalar vars s a := by
    cases a <;> first | rfl | contradiction
  simp [Bulk.load,Expr.eval,eq,scalar,kind_,Machine.get,index_,value,contents,C.Scalar.converted]

private theorem wordDomain (i : UInt64) : (0 ≤ (i.toNat : Int) && (i.toNat : Int) < 2^64) = true := by
  have := UInt64.toNat_lt i
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  omega

private theorem wordAccepted {e : Expr} {arg : Inputs Datum} {x : Number}
    (v : e.eval arg.vars = some x) (ok : (0 ≤ x.val && x.val < 2^64) = true) :
    arg.word e = some (Core.intWord x.val) := by
  simp only [Inputs.word,v,bind,Option.bind,pure,guard,ok,if_true]

private theorem wordRead (v : e.eval (lookup vars s) = some (Number.mk .u64 i.toNat)) :
    (env vars s base).word e = some i := by
  exact (wordAccepted (arg := env vars s base) (x := ⟨.u64,i.toNat⟩) v (wordDomain i)).trans (congrArg some (word_cast i))

theorem Progress.iRead (at_ : Progress p j s i) :
    (Bulk.load g.index).eval (lookup c.worker.vars s) = some ⟨.u64,i.toNat⟩ := by
  simpa [C.Scalar.converted,convert_word] using scalarRead p.indexDirect p.iHome p.iWord at_.cursor

private theorem limitRead (code : Limit vars e bound) (found : LimitAt s i bound) :
    e.eval (lookup vars s) = some ⟨.u64,i.toNat⟩ := by
  cases code with
  | literal v =>
    cases found
    have high : (i.toNat : Int) ≤ CType.u64.upper := by
      have := i.toNat_lt
      change (i.toNat : Int) ≤ 18446744073709551615
      omega
    simp [Expr.eval,high]
  | named direct home ty => simpa [C.Scalar.converted,convert_word] using scalarRead direct home ty found

theorem Progress.lRead (at_ : Progress p j s i) :
    g.limit.eval (lookup c.worker.vars s) = some ⟨.u64,j.stop.toNat⟩ :=
  limitRead p.limit at_.bound

private theorem limitStable (found : LimitAt s i bound) (home : a < s.size) (ne : bound ≠ .reg a) :
    LimitAt (s.set! a (some d)) i bound := by
  cases bound with
  | lit _ => exact found
  | reg b =>
    have diff : a ≠ b := Ne.symm (by simpa using ne)
    simpa [LimitAt,Array.set!_eq_setIfInBounds,Array.setIfInBounds,home,diff] using found

theorem Progress.index (at_ : Progress p j s i) (base) :
    (env c.worker.vars s base).word (Bulk.load g.index) = some i :=
  wordRead at_.iRead

theorem Progress.stop (at_ : Progress p j s i) (base) :
    (env c.worker.vars s base).word g.limit = some j.stop :=
  wordRead at_.lRead

theorem descriptorAt (home : Machine.index vars place = some k)
    (value : s[k]? = some (some (.descriptor v))) : descriptor vars s place = some v := by
  simp [descriptor,Machine.get,home,value]

theorem Progress.output (at_ : Progress p j s i) : descriptor c.worker.vars s g.dst = some j.dst :=
  descriptorAt p.dHome at_.dst

theorem Progress.live (at_ : Progress p j s i) : p.cursor < s.size := by
  exact (Array.getElem?_eq_some_iff.mp at_.cursor).1

theorem Progress.assign (at_ : Progress p j s i) (n : UInt64) :
    put c.worker.vars s g.index n.toNat = some (s.set! p.cursor (some (.number n))) := by
  simp [guard,put,p.iWord,Machine.set,p.iHome,at_.live,Machine.converted,convert_word,word_cast]

theorem Progress.changed (at_ : Progress p j s i) (x : Datum) (home : t < s.size)
    (distinct : t ≠ p.cursor ∧ p.bound ≠ .reg t ∧ t ≠ p.dst) :
    Progress p j (s.set! t (some x)) i := by
  obtain ⟨ti,tl,td⟩ := distinct
  have same := limitStable (d := x) at_.bound home tl
  constructor <;> simp [Array.set!_eq_setIfInBounds,Array.setIfInBounds,home,ti,tl,td,
    at_.temp,at_.cursor,at_.dst]
  simpa [Array.set!_eq_setIfInBounds,Array.setIfInBounds,home] using same

theorem Progress.read (at_ : Progress p j s i) (staged : p.Staged) (x : Datum) :
    Progress p j (s.set! p.temp (some x)) i := by
  obtain ⟨it,_,_,_,td⟩ := p.fresh
  exact at_.changed x at_.temp ⟨Ne.symm it,staged.2.1,td⟩

theorem Progress.next (at_ : Progress p j s i) (n : UInt64) :
    Progress p j (s.set! p.cursor (some (.number n))) n := by
  obtain ⟨_,il,_,id_,_⟩ := p.fresh
  have same := limitStable (d := .number n) at_.bound at_.live il
  constructor <;> simp [Array.set!_eq_setIfInBounds,Array.setIfInBounds,at_.live,il,id_,
    at_.temp,at_.dst]
  simpa [Array.set!_eq_setIfInBounds,Array.setIfInBounds,at_.live] using same

theorem Progress.branch (at_ : Progress p j s i) :
    (g.branch p.start).eval c.worker.vars s m base =
      some (.running ⟨if i < j.stop then p.start else g.finish,s,m⟩) := by
  have ty : CType.common .u64 .u64 = .u64 := rfl
  simp only [Gate.branch,Block.eval,test,Expr.eval,at_.iRead,at_.lRead,bind,Option.bind,
    C.Scalar.binary,ty,convert_word,Option.map,pure]
  simp [C.Scalar.truth,UInt64.lt_iff_toNat_lt]

theorem Progress.advance (at_ : Progress p j s i) (less : i < j.stop) :
    (Block.assign g.index (.binary .add (Bulk.load g.index) (.literal .u64 1)) p.back).eval c.worker.vars s m base =
      some (.running ⟨p.back,s.set! p.cursor (some (.number (i+1))),m⟩) := by
  have ty : CType.common .u64 .u64 = .u64 := rfl
  have lit : (Expr.literal .u64 1).eval (lookup c.worker.vars s) = some ⟨.u64,1⟩ := rfl
  have one : CType.u64.convert 1 = 1 := rfl
  have add : C.Scalar.arithmetic .u64 ((i.toNat : Int)+1) = some ⟨.u64,(i+1).toNat⟩ := by
    have := UInt64.toNat_lt j.stop
    have eq : (i.toNat : Int)+1 = (i+1).toNat := by
      rw [UInt64.toNat_add]
      have := UInt64.lt_iff_toNat_lt.mp less
      rw [show UInt64.toNat 1 = 1 by rfl]
      omega
    rw [eq]
    simp only [Bool.false_eq_true,false_and,↓reduceIte,show CType.u64.signed = false by rfl,
      C.Scalar.arithmetic,C.Scalar.converted,convert_word]
  rw [Block.eval,Expr.eval]
  simp only [at_.iRead,lit,bind,Option.bind,
    C.Scalar.binary,ty,convert_word,one,add,at_.assign,pure]

theorem Progress.job (at_ : Progress p j s j.first) (src : s[p.src]? = some (some (.descriptor j.src)))
    (width : j.width = g.width) : g.job c.worker.vars s base = some j := by
  have hit := at_.index base
  unfold Bulk.load at hit
  simp [Gate.job,hit,at_.stop,descriptorAt p.sHome src,at_.output,←width]

theorem Progress.fillJob (pos : Progress p j s j.first) (same : j.src = j.dst)
    (width : j.width = g.width) : g.fillJob c.worker.vars s base = some j := by
  have idx := pos.index base
  unfold Bulk.load at idx
  simp only [Gate.fillJob,pos.output,idx,pos.stop base,bind,Option.bind,pure,←width]
  cases j
  simp_all

end ViveProofs.Renderer.Objects.Bulk
