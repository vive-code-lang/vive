-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Floating.Flow.Objects
import ViveProofs.Renderer.Low.Expression

/-! The representation of a word in a private projected slot follows
    its declared C width. All parameters retain their ordinary carriers. -/
namespace ViveProofs.Renderer.Floating.Flow
open Vive.Core Native Reference
open WordDemand (Mask narrow project stored)
open Native.FloatingC.Flow (Places homes locations)
open Native.FloatingC.Flow.Projection (mask wide Plan)
open Vive.C.Scalar (Variable Address Store CType Number)
open Renderer.Workers (WordVal)

variable {q : CheckedProc} {vs : Places} {w : Vive.C.Floating.Worker} {addr : Address} {s : Slots} {store : Store} {i : Nat}

theorem fixed (h : i < q.decl.args.length) : narrow (mask q vs) i = false := by
  simp [mask,narrow,WordDemand.localMask,Array.getElem?_append_left,h]

theorem small (h : narrow (mask q vs) i) (hit : vs i = some v) : v.ty = .u32 := by
  by_cases inside : i < q.decl.args.length
  · rw [fixed inside] at h; contradiction
  simp only [mask,narrow,WordDemand.localMask,Array.getElem?_append,Array.size_replicate,inside,if_false,
    Array.getElem?_mapIdx] at h
  cases l : q.decl.locals.toArray[i-q.decl.args.length]? <;> simp [l] at h
  have bound := (Array.getElem?_eq_some_iff.mp l).1
  have hi : i < q.decl.slots.length := by simp [Proc.slots] at *; omega
  simpa [show q.decl.args.length + (i-q.decl.args.length) = i by omega,hi,hit] using h.2

def encoded (m : Mask) (i : Nat) : Reference.Value → Option Number
  | .word x => some ⟨ScalarC.Low.ty m i,(stored m i x).toNat⟩
  | v => representation v

theorem encoded_full (h : narrow m i = false) : encoded m i v = representation v := by
  unfold encoded
  split <;> first | rfl | simp [representation,ScalarC.Low.ty,stored,h]

def Cells (q : CheckedProc) (vs : Places) (addr : Address) (store : Store) (s : Slots) :=
  ∀ i v, vs i = some v → ∃ bits, store (addr v.place) = some ⟨v.ty,bits,true⟩ ∧
    ∀ x n, s[i]? = some (some x) → encoded (mask q vs) i x = some n → v.ty = n.ty ∧ bits = some n.val

theorem ExactSpace.cells (h : ExactSpace vs addr store s) : Cells q vs addr store s := by
  intro i v hit
  obtain ⟨z,at_,all⟩ := h i v hit
  refine ⟨z,at_,?_⟩
  intro x n has eq
  cases low : narrow (mask q vs) i
  · rw [encoded_full low] at eq
    exact all x n has eq
  unfold encoded at eq
  split at eq
  · have ty := (all _ _ has rfl).1
    rw [small low hit] at ty
    change CType.u32 = CType.u64 at ty
    contradiction
  exact all x n has eq

theorem Cells.parameter (h : Cells q (locations q w) w.address store s)
    (idx : Indexed w) (sig : FloatingC.Flow.Signature q w) (hit : w.params[i]? = some v) :
    Carries v.ty s[i]? (store i) := by
  have exists_ := FloatingC.Flow.parameter sig hit
  have range := (List.getElem?_eq_some_iff.mp hit).1
  obtain ⟨bits,cell,all⟩ := h _ _ exists_
  rw [(position idx exists_).2.1 range] at cell
  refine ⟨bits,cell,?_⟩
  intro x n at_ enc
  exact all x n at_ (by rw [encoded_full (fixed ((arity sig) ▸ range))]; exact enc)

theorem Cells.put (h : Cells q vs addr store s) (apart : Separate (homes vs) addr i) (hit : vs i = some x)
    (type_ : x.ty = ScalarC.Low.ty (mask q vs) i) (n : UInt64) :
    Cells q vs addr (Renderer.Workers.writeVar store addr x (stored (mask q vs) i n).toNat) (s.set! i (some (.word n))) := by
  intro j v at_
  by_cases eq : i = j
  · subst j
    cases Option.some.inj (hit.symm.trans at_)
    refine ⟨some (stored (mask q vs) i n).toNat,by simp [Renderer.Workers.writeVar,Vive.C.Scalar.put],?_⟩
    intro b num hval eq
    have hi := (Array.getElem?_eq_some_iff.mp hval).1
    simp only [Array.set!_eq_setIfInBounds,Array.size_setIfInBounds] at hi
    simp [Array.set!_eq_setIfInBounds,hi] at hval
    cases hval
    cases eq
    exact ⟨type_,rfl⟩
  have diff := apart _ _ _ (home hit) (home at_) eq
  simpa [Renderer.Workers.writeVar,Vive.C.Scalar.put,diff,Ne.symm diff,Array.set!_eq_setIfInBounds,
    Array.getElem?_setIfInBounds_ne eq] using h j v at_

structure Active (q : CheckedProc) (w : Vive.C.Floating.Worker) (pcs : List Nat) (pc : Nat) (s : Slots) (store : Store) : Prop where
  original : ¬Plan q w pcs → Space (locations q w) w.address store s
  low : Plan q w pcs → (∃ start, Vive.Analysis.Visit (RawStep q {}) start pc s) ∧ Cells q (locations q w) w.address store s

theorem Active.start (full : ExactSpace (locations q w) w.address store s) : Active q w pcs 0 s store :=
  ⟨fun _ i v hit => (full i v hit).local_,fun _ => ⟨⟨s,.entry⟩,full.cells⟩⟩

theorem Active.pure (no : ¬Plan q w pcs) (full : Space (locations q w) w.address store s) : Active q w pcs pc s store :=
  ⟨fun _ => full,fun h => (no h).elim⟩

theorem Active.packed {start : Slots} (ok : Plan q w pcs) (visit : Vive.Analysis.Visit (RawStep q {}) start pc s)
    (repr : Cells q (locations q w) w.address store s) : Active q w pcs pc s store :=
  ⟨fun no => (no ok).elim,fun _ => ⟨⟨start,visit⟩,repr⟩⟩

theorem Active.parameter (h : Active q w pcs pc s store)
    (idx : Indexed w) (sig : FloatingC.Flow.Signature q w) (hit : w.params[i]? = some v) :
    Carries v.ty s[i]? (store i) := by
  by_cases low : Plan q w pcs
  · exact (h.low low).2.parameter idx sig hit
  exact (h.original low).parameter idx sig hit

theorem caller {pc : Nat} (at_ : q.code[pc]? = some (.step (.call n ts args ws) y z)) : ¬Plan q w pcs := by
  intro ok
  obtain ⟨hi,eq⟩ := Array.getElem?_eq_some_iff.mp at_
  have yes : ScalarC.Workers.hasCalls q := Array.any_eq_true.mpr ⟨pc,hi,by rw [eq]⟩
  rw [ok.closed] at yes
  contradiction

end ViveProofs.Renderer.Floating.Flow
