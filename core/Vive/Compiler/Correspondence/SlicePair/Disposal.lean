-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.SlicePair.Model
import Vive.Compiler.Correspondence.ResidentEdit.Refusal

/-! On a failed grant the wrapper still holds the ordinary inputs.
    The handler's physical refusal mask identifies the live slots to
    release, in reverse order. A returned input stays in its slot. -/
namespace Vive.Compiler.Correspondence.SlicePair
open Core Reference Library
open PublicInvocation (publicStop published)

/-- State positions are relative to the ordinary suffix. -/
def discarded (q : CheckedProc) (n : Nat) : List Nat :=
  let ordinary := (q.decl.args.drop (q.decl.args.length - n)).toArray
  (List.range n).reverse.filter fun i => ordinary[i]?.any (fun s => s.live && !q.decl.liveOnExit false s)

theorem discarded_inside (h : i ∈ discarded q n) : i < n :=
  List.mem_range.mp (List.mem_reverse.mp (List.mem_filter.mp h).1)

def clearState (xs : Fields) (i : Nat) : Fields := fun j => if i = j then none else xs j

inductive Disposal : List Nat → Fields → Memory → Fields → Memory → Prop where
  | done : Disposal [] xs m xs m
  | drop (live : xs i = some v) (more : Disposal is (clearState xs i) (release v m) ys after) :
      Disposal (i::is) xs m ys after

theorem Disposal.fields (h : Disposal ds xs m ys after) (j : Nat) :
    ys j = if j ∈ ds then none else xs j := by
  induction h with
  | done => simp
  | drop _ _ ih =>
    rw [ih]
    simp only [clearState,List.mem_cons]
    split <;> simp_all [eq_comm]

private theorem stateAt (x : Input) (k : Kind) (hit : i < n) :
    (frame v (x.header k) xs n)[k.width+i]? = some (xs i) := by
  have len : k.width = (x.header k).length + 1 := by cases k <;> rfl
  rw [len,show (x.header k).length+1+i = ((x.header k).length+i)+1 by omega]
  simp [frame,List.getElem?_append,hit,Nat.add_sub_cancel_left]

private theorem cleared (x : Input) (k : Kind) :
    (frame v (x.header k) xs n).set! (k.width+i) none = frame v (x.header k) (clearState xs i) n := by
  have len : k.width = (x.header k).length + 1 := by cases k <;> rfl
  apply Array.toList_inj.mp
  simp only [Array.set!_eq_setIfInBounds,Array.toList_setIfInBounds,frame,List.toList_toArray]
  rw [List.set_append_right _ _ (by simp [len])]
  simp only [List.length_cons,List.length_map,←len,Nat.add_sub_cancel_left]
  congr 1
  apply List.ext_getElem
  · simp
  intro j a b
  by_cases h : i = j <;> simp [h,clearState]

variable {k : Kind} {x : Input} {q : CheckedProc} {oracle : Provider.Oracle σ}

private theorem vacant (site : q.code[pc]? = some (.step (.drop i) y b))
    (at_ : s[i]? = some none) (run : Provider.Execution p policy oracle ⟨q,pc,s⟩ [] mem host out m final) : False := by
  have stuck (r g) : ¬ Provider.Step p policy oracle ⟨q,pc,s⟩ [] mem host r g := by
    intro step
    cases step with
    | ordinary ran => simp [Machine.advance,site,runOp,liveAt,at_,bind,Except.bind,throw] at ran
    | foreign call => cases call with | dispatch ins _ _ _ _ => cases site.symm.trans ins
  cases run with
  | stop last => exact stuck _ _ last
  | next first _ => exact stuck _ _ first

def Miss (x : Input) (k : Kind) (n : Nat) (ds : List Nat) (host : σ) (out : Machine.Stop) (m : Memory) (final : σ) :=
  ∃ ys, Disposal ds x.state x.mem ys m ∧ out = .returned false (frame (some x.owner) (x.header k) ys n) ∧ final = host

theorem Miss.preserving : Miss x k n [] host out m final ↔
    out = .returned false (x.args k n) ∧ m = x.mem ∧ final = host := by
  constructor
  · rintro ⟨_,done,ret,h⟩; cases done; exact ⟨ret,rfl,h⟩
  · rintro ⟨ret,rfl,h⟩; exact ⟨_,.done,ret,h⟩

private theorem width (x : Input) (k : Kind) :
    (frame (some x.owner) (x.header k) xs n).size = k.width+n :=
  Input.arity {x with state := xs} k

theorem refused (done : ResidentEdit.Refuse q pc ids) (binding : ids = ds.map (k.width + ·))
    (inside : ∀ i ∈ ds, i < n) (pref : Prefix (frame (some x.owner) (x.header k) xs n) s) :
    (∃ r, Provider.Execution p x.policy oracle ⟨q,pc,s⟩ [] mem host r m final ∧ publicStop (k.width+n) r = out) ↔
      ∃ ys, Disposal ds xs mem ys m ∧ out = .returned false (frame (some x.owner) (x.header k) ys n) ∧ final = host := by
  induction done generalizing ds xs mem s with
  | done site =>
    have nil := List.map_eq_nil_iff.mp binding.symm
    subst ds
    have one (r) := Provider.Execution.ordinary_iff (result:=r) (oracle:=oracle) (h:=host) (mem:=m) (k:=final)
      (Library.ret (n:=0) (p:=p) (policy:=x.policy) (s:=s) (mem:=mem) site)
    simp only [one,←width (xs:=xs) x k]
    constructor
    · rintro ⟨_,⟨rfl,rfl,h⟩,rfl⟩; exact ⟨xs,.done,published pref,h⟩
    · rintro ⟨_,closed,rfl,h⟩; cases closed; exact ⟨_,⟨rfl,rfl,h⟩,published pref⟩
  | @jump pc dst _ site _ ih =>
    have hop : Machine.advance p x.policy ⟨q,pc,s⟩ [] mem = .ok (.next ⟨q,dst,s⟩ [] mem) := by
      simp [Machine.advance,site,pure,Except.pure]
    simp only [Provider.Execution.after hop]
    exact ih binding inside pref
  | @drop pc yes _ i no site _ ih =>
    cases ds with
    | nil => contradiction
    | cons j rest =>
      obtain ⟨rfl,tail_⟩ := List.cons.inj binding
      have fit := inside j (by simp)
      have at_ := (pref.get (k.width+j) (by rw [width];omega)).trans (stateAt x k fit)
      cases hold : xs j with
      | none =>
        rw [hold] at at_
        constructor
        · rintro ⟨_,ran,_⟩; exact (vacant site at_ ran).elim
        · rintro ⟨_,finished,_,_⟩; cases finished with | drop live _ => cases hold.symm.trans live
      | some v =>
        have step : runOp x.policy s mem (.drop (k.width+j)) = .ok ⟨true,s.set! (k.width+j) none,release v mem⟩ := by
          simp [runOp,liveAt,at_,hold,bind,Except.bind,pure,Except.pure]
        have cleared_ := pref.set (k.width+j) none
        rw [cleared x k] at cleared_
        have next := ih (mem:=release v mem) tail_ (fun i h => inside i (List.mem_cons_of_mem j h)) cleared_
        simp only [Provider.Execution.after (Library.advance_step site step),↓reduceIte]
        refine next.trans ?_
        constructor
        · rintro ⟨_,done,out,final⟩; exact ⟨_,.drop hold done,out,final⟩
        · rintro ⟨_,done,out,final⟩
          cases done with | drop live more => cases Option.some.inj (hold.symm.trans live);exact ⟨_,more,out,final⟩

end Vive.Compiler.Correspondence.SlicePair
