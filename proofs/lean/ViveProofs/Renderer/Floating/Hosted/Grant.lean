-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Floating.Hosted.Records
import ViveProofs.Renderer.Floating.Hosted.Environment
import ViveProofs.Renderer.Hosted.Contract

/-!
# Shape and by-value guarantees for the optimizer

Every completed numerical response agrees with the procedure’s
types, input modes, result modes, and by-value retention claims.
The same properties hold for an external word response from a
supplying environment. This discharges the optimizer's obligations
for the combined source oracle.
-/

namespace ViveProofs.Renderer.Floating.Hosted

open Vive.Core Reference Native
open Reference.FrameOccupancy.Composition (Fact layout occupied plain Outputs sharedLoan)
open Reference.Ambient (typeOf)
open Native.FloatingC.Ambient (FrameShape)
open Native.FloatingC.Hosted (signature? Declared NumericShape)
open Vive.Compiler.Optimization (Assumptions)
open Vive.IEEE.Ambient (Supplied Port)
open Ambient.Leaves (Fit packet frame_parameters frame_slot frame_size frame_length)

private theorem numeric_fact {slot : Slot} (t : Port) (kind : slot.ty = typeOf t) :
    occupied rs d slot i root = Fact.data (layout rs slot.ty) := by
  have ok : plain rs (layout rs slot.ty) := by rw [kind]; cases t <;> rfl
  unfold occupied
  cases root <;> simp [ok]
  all_goals cases t <;> simp [sharedLoan,kind,typeOf,Ty.isByteView,layout,Fact.store]

theorem row_grant (sig : FrameShape d ins outs) (args : Supplied ins xs) (fit : Fit outs ys) :
    Assumptions.byValue.grant p d (packet ins outs xs none) ys.isSome (packet ins outs xs ys) := by
  have ready := frame_parameters (rs := p.records) sig args fit
  have size : (packet ins outs xs ys).size = d.args.length := (frame_size args fit).trans (frame_length sig).symm
  constructor
  · intro _
    apply Outputs.ofFormals (by simpa using sig.1) size
    intro i a pos
    obtain ⟨t,_,role⟩ := frame_slot sig pos
    have post := ready i a pos
    unfold FrameOccupancy.Composition.result
    by_cases has : d.liveOnExit ys.isSome a
    · rw [if_pos has,numeric_fact t role.kind]
      exact post.get has
    · rw [if_neg has]
      have absent := post.1.trans (Bool.eq_false_iff.mpr has)
      cases eq : (packet ins outs xs ys)[i]! <;> first | rfl | simp [eq] at absent
  · intro i claim
    have req := (Bool.and_eq_true_iff.mp claim).2
    cases hit : d.args[i]? with
    | none => simp [hit] at req
    | some slot =>
      simp [hit,Bool.and_assoc] at req
      obtain ⟨_,_,role⟩ := frame_slot sig hit
      have lo : i < ins.length := of_decide_eq_true (role.entry.symm.trans (by simp_all))
      have n := frame_size args (show Fit outs none from fun _ bad => by contradiction)
      have hi : i < (packet ins outs xs none).size := by simp only [n,List.length_append]; omega
      rw [Ambient.Leaves.retained args lo,getElem?_pos (packet ins outs xs none) i hi,getElem!_pos (packet ins outs xs none) i hi]

theorem supplies_values (known : Native.FloatingC.Hosted.Source p) (env : Environment p σ) :
    Provider.Supplies p env.serve (Assumptions.byValue.grant p) := by
  intro name q leaf found native args m st out final reply
  cases leaf <;> try contradiction
  case external sym =>
    exact Renderer.Hosted.supplies_values (known.word_registry env.includes) env.supplied name q _ found native args m st out final reply
  case ambient op =>
    have hit : p.procs.find? (·.decl.name == name) = some q := by
      unfold Machine.findProc at found
      split at found
      · rename_i h
        cases found
        simpa using h
      · contradiction
    have sh := known _ (List.mem_of_find?_eq_some hit)
    obtain ⟨ins,outs,_,_,profile,valid,fit,rfl,rfl⟩ := serves_rows reply
    simp only [Declared,NumericShape,native,profile] at sh
    exact row_grant (sh _ List.mem_cons_self) valid fit

end ViveProofs.Renderer.Floating.Hosted

