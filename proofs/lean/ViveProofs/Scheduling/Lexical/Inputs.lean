-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Lexical.Certificate

namespace ViveProofs.Scheduling.Lexical
open Vive.Core Reference

open Vive.Compiler.Correspondence.Lexical (resultWidth ABI Borrow)
open Vive.Compiler.Correspondence.Lexical.Borrowed (Actual Actuals Carrier aligned inputTypes callArgs Formals)
open FrameOccupancy.Composition (Shaped layout Inputs)

private def fitsCell (records : List Record) (ty : Ty) (v : Value) :=
  Shaped records (layout records ty) v ∧ (ty.isByteView → ∃ b, v = .byteView b)

private theorem transported {a : Actual} (ok : Carrier.read ty = a.carrier) : fitsCell records ty a.encode := by
  cases a with
  | word =>
    cases ty <;> cases ok
    exact ⟨.word,by simp [Ty.isByteView]⟩
  | view b =>
    cases b <;> cases ty <;> cases ok
    · exact ⟨.span,by simp [Ty.isByteView]⟩
    all_goals exact ⟨.bytes,fun _ => ⟨_,rfl⟩⟩

private def supplied (records : List Record) (s : Slot) (v : Option Value) :=
  v.isSome = s.live ∧ (s.live → ∃ x, v = some x ∧ fitsCell records s.ty x)

private def carried (slots : List Slot) := ((slots.filter (·.live)).map (·.ty)).map Carrier.read

private theorem cells {i : Nat} (ss : List Slot) (xs : Actuals) (k : Nat)
    (live : ss.map (·.live) = List.replicate xs.length true ++ List.replicate k false)
    (types : carried ss = xs.map Actual.carrier) (at_ : ss[i]? = some slot) :
    ∃ v, (xs.map (some ∘ Actual.encode) ++ List.replicate k none)[i]? = some v ∧ supplied records slot v := by
  induction ss generalizing xs k i with
  | nil => simp at at_
  | cons head tail ih =>
    cases xs with
    | nil =>
      cases k with
      | zero => cases live
      | succ k =>
        have first : head.live = false := (List.cons.inj live).1
        cases i with
        | zero => cases at_; exact ⟨none,rfl,by simp [supplied,first]⟩
        | succ i =>
          have rest : carried tail = [] := by simpa [carried,first] using types
          exact ih [] k (List.cons.inj live).2 rest at_
    | cons x xs =>
      have first : head.live = true := (List.cons.inj live).1
      have more : Carrier.read head.ty :: carried tail = x.carrier :: xs.map Actual.carrier := by
        simpa [carried,first] using types
      cases i with
      | zero =>
        cases at_
        exact ⟨some x.encode,rfl,first.symm,fun _ => ⟨_,rfl,transported (List.cons.inj more).1⟩⟩
      | succ i => exact ih xs k (List.cons.inj live).2 (List.cons.inj more).2 at_

private theorem supplied_inputs {xs : Actuals} (types : aligned q xs) (abi : ABI q xs.length k) :
    Inputs records q.decl (callArgs xs k) := by
  have take (i : Nat) s (hit : q.decl.args[i]? = some s) :
      ∃ v, (callArgs xs k)[i]? = some v ∧ supplied records s v := by
    rw [callArgs,List.getElem?_toArray]
    exact cells _ _ _ abi types hit
  refine ⟨by simp [callArgs,abi.arity],?_,?_,?_⟩
  · intro i s hit
    obtain ⟨v,read,h,_⟩ := take i s hit
    rw [read]; exact h
  · intro i s hit live bytes
    obtain ⟨v,read,_,h⟩ := take i s hit
    obtain ⟨x,rfl,_,kind⟩ := h live
    obtain ⟨b,rfl⟩ := kind bytes
    exact ⟨b,by simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,read]⟩
  · intro i s hit live
    obtain ⟨v,read,_,h⟩ := take i s hit
    obtain ⟨x,rfl,fits,_⟩ := h live
    exact ⟨x,by simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,read],fits⟩

namespace Certificate
variable (c : Certificate src p name target denials)

theorem typed (ok : aligned c.proc xs) : Inputs p.records c.proc.decl (arguments c.proc xs) := by
  let m := c.lexical.entry
  obtain ⟨⟨_,_⟩,args⟩ := Option.isSome_iff_exists.mp (m.valid.carriers.aligned.mpr ok)
  have size := (Formals.given args).count
  have abi : ABI c.proc xs.length (resultWidth c.proc) := by
    rw [size,show resultWidth c.proc = _ from m.valid.abi.width]
    exact m.valid.abi
  exact supplied_inputs ok abi

/-- Extra memory assumptions of the interference proof. For
    read-only workers this predicate is identically true. -/
def memory (xs : Actuals) (m : Memory) := c.parallel.plan.input c.proc (arguments c.proc xs) m

theorem accepts (ok : aligned c.proc xs) (m : c.memory xs mem) : c.input xs mem := by
  unfold input ViveProofs.Concurrency.Interference.Certificate.input
  rw [c.same]
  exact ⟨c.typed ok,m⟩

open ViveProofs.Concurrency
open Interleaving

private def independent : Interference.Plan p names → Bool
  | .partitioned .. => false
  | _ => true

def unrestricted := independent c.parallel.plan

theorem any_memory (ok : c.unrestricted) :
    c.memory xs mem := by
  unfold unrestricted at ok
  unfold Certificate.memory
  cases eq : c.parallel.plan <;> simp [eq,independent,Interference.Plan.input] at *

theorem separate (apart : Hosted.ExclusiveArgs p.records c.proc (arguments c.proc xs))
    (filled : Interference.Occupied mem) : c.memory xs mem := by
  unfold memory
  cases c.parallel.plan <;> first | trivial | exact ⟨apart,filled⟩

end Certificate

end ViveProofs.Scheduling.Lexical
