-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ScalarC.Low
import Vive.Core.WordDemandBounds
import ViveProofs.Renderer.Words.Step

/-! A private word may be represented by its low 32 bits. Project
    the Reference slots before relating them to physical objects.
    Projection retains the presence and shape of every value. -/
namespace ViveProofs.Renderer.Low
open Vive.Core Reference Native
open WordDemand (Mask narrow project projectCell operand stored)
open Vive.C.Scalar
open Renderer.Workers (Aligned Present Payload WordVal word_cast)
open ScalarC.Low (Word ty homes)
open ScalarC.Workers (binding layout)
variable {mask : Mask} {s : Slots} {w : Worker} {addr : Address} {store : Store}
variable {i : Nat} {x : Arg} {e : Expr} {a : UInt64} {v : Variable}

theorem convert (mask : Mask) (i : Nat) (x : UInt64) :
    (ty mask i).convert x.toNat = (WordDemand.stored mask i x).toNat := by
  cases h : narrow mask i <;> simp [ty,WordDemand.stored,h,Words.LowBits.convert,word_cast]

theorem fits (mask : Mask) (i : Nat) (x : UInt64) : (ty mask i).Fits (WordDemand.stored mask i x).toNat := by
  rw [←convert]
  exact convert_range ..

theorem payload (t : CType) (x : UInt64) : Payload t (.word x) x.toNat := by
  simp [Payload,Workers.raw,intWord_nat]

theorem present (has : Present s i) : Present (project mask s) i := by
  obtain ⟨v,seen⟩ := has
  simp only [Present,project,Array.getElem?_mapIdx,seen,Option.map_some]
  cases v <;> exact ⟨_,rfl⟩

private theorem reads_iff : readArg s (.reg i) = .ok a ↔ s[i]? = some (some (.word a)) := by
  constructor
  · intro read
    obtain ⟨v,hit,done⟩ := Result.bind_ok read
    cases v <;> try contradiction
    cases done
    exact Workers.live_cell hit
  · intro hit
    simp [readArg,liveAt,hit,bind,Except.bind,pure,Except.pure]

theorem original (got : readArg (project mask s) x = .ok a) :
    ∃ n, readArg s x = .ok n ∧ a = operand mask x n := by
  cases x with
  | lit k => exact ⟨k,rfl,(Except.ok.inj got).symm⟩
  | reg i =>
    rw [reads_iff,project,Array.getElem?_mapIdx] at got
    obtain ⟨v,hit,eq⟩ := Option.map_eq_some'.mp got
    cases v with
    | none => contradiction
    | some y =>
      cases y <;> simp only [projectCell,Option.some.injEq] at eq <;> try contradiction
      exact ⟨_,reads_iff.mpr hit,(Value.word.inj eq).symm⟩

theorem smaller (mask : Mask) (x : Arg) (n : UInt64) : (operand mask x n).toNat ≤ n.toNat := by
  cases x with
  | lit => exact Nat.le_refl _
  | reg i =>
    cases h : narrow mask i
    · simp [operand,WordDemand.stored,h]
    · simpa [operand,WordDemand.stored,h] using Nat.mod_le n.toNat (2^32)

theorem bounded (visit : Vive.Analysis.Visit (RawStep q policy) start pc s) (plan : StoredWord.Plan q) :
    Words.Narrow.Bounded plan pc (project mask s) := by
  intro x cap val hit read
  obtain ⟨n,got,rfl⟩ := original read
  exact Nat.le_trans (smaller mask x n) (plan.upper_on_visit visit hit got)

private theorem unsigned (fit : (ty mask i).Fits n) : CType.u64.Fits n := by
  cases h : narrow mask i
  · simpa [ty,h] using fit
  · rw [ty,h,if_pos rfl] at fit
    change 0 ≤ n ∧ n ≤ 4294967295 at fit
    change 0 ≤ n ∧ n ≤ 18446744073709551615
    omega

private theorem word_cell (live : Aligned w addr store s) (slot : binding w i = some v)
    (kind : v.ty = ty mask i) (has : Present s i) :
    ∃ n, readArg s (.reg i) = .ok n ∧ store (addr v.place) = some ⟨v.ty,some n.toNat,true⟩ := by
  obtain ⟨_,got⟩ := has
  obtain ⟨n,found,fit,_,encoded⟩ := live.read slot got
  have nonbyte : v.ty ≠ .fixed IntDomain.octet.rep := by rw [kind,ty]; split <;> decide
  refine ⟨intWord n,reads_iff.mpr (by rwa [encoded nonbyte] at got),?_⟩
  rwa [Workers.decoded n (unsigned (kind ▸ fit))]

theorem readable (live : Aligned w addr store (project mask s)) (valid : Word mask w x)
    (needed : ∀ i, x = .reg i → i < s.size → Present s i) : ∃ n, readArg s x = .ok n := by
  cases x with
  | lit => exact ⟨_,rfl⟩
  | reg i =>
    obtain ⟨_,slot,kind⟩ := Option.map_eq_some'.mp valid
    have index : i < s.size := by simpa [project] using live.bound slot
    obtain ⟨_,got,_⟩ := word_cell live slot kind (present (needed _ rfl index))
    obtain ⟨n,read,_⟩ := original got
    exact ⟨n,read⟩

private theorem load (live : Aligned w addr store s) (slot : binding w i = some v)
    (kind : v.ty = ty mask i) (read : readArg s (.reg i) = .ok a) :
    Eval ((State.mk store temps).lookup addr) (.load (.outer v.place)) (ty mask i) a.toNat := by
  obtain ⟨_,same,cell⟩ := word_cell live slot kind (Workers.read_present read)
  cases Except.ok.inj (same.symm.trans read)
  simp [Eval,Expr.eval,State.lookup,cell,kind]

theorem raw (live : Aligned w addr store s) (valid : Word mask w x)
    (found : (layout w).arg x = some e) (read : readArg s x = .ok a) :
    Words.Narrow.Amount ((State.mk store temps).lookup addr) e a := by
  cases x with
  | lit k =>
    cases read
    cases Option.some.inj found
    exact ⟨.u64,eval_literal (word_range _)⟩
  | reg i =>
    obtain ⟨_,slot,kind⟩ := Option.map_eq_some'.mp valid
    simp [ScalarC.Homes.arg,layout,slot] at found
    subst e
    exact ⟨_,load live slot kind read⟩

theorem wide (live : Aligned w addr store s) (valid : Word mask w x)
    (found : (homes mask w).arg x = some e) (read : readArg s x = .ok a) :
    WordVal ((State.mk store temps).lookup addr) e a := by
  cases x with
  | lit k =>
    cases read
    cases Option.some.inj found
    exact eval_literal (word_range _)
  | reg i =>
    obtain ⟨_,slot,kind⟩ := Option.map_eq_some'.mp valid
    simp [ScalarC.Homes.arg,homes,layout,slot] at found
    have val := load (temps := temps) live slot kind read
    subst e
    by_cases low : narrow mask i = true
    · rw [if_pos low]
      unfold WordVal Eval
      rw [Expr.eval,val]
      simp [converted,word_cast]
    · simpa [ty,low] using val

end ViveProofs.Renderer.Low
