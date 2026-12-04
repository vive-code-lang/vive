-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Ambient.Region.Holds

/-!
# Execution of one ordinary reduction rule

Each instruction consumes the slots named by its checked facts.
A window supplies the unwrapped byte index, access bound and
representation size. Scalar drops release no resources; thus
these steps preserve the entire input memory.
-/

namespace ViveProofs.Arithmetic.Ambient.Region

open Vive Core Reference
open Vive.Core.Reference.Ambient.Region
open IEEE.Ambient (bits wordBits)
variable {d : Plan} {ctx : Point d} {s : Slots}

private theorem representation (p : IEEE.Precision) (x : UInt64) : BitVec.ofNat p.width x.toNat = bits p x := by
  apply BitVec.eq_of_toNat_eq
  simp [bits]

private theorem carrier (x : IEEE.Raw p) : UInt64.ofNat x.toNat = wordBits x := by
  apply UInt64.toNat_inj.mp
  simp [wordBits]

private theorem seed (ok : d.seedFits ctx.x) (sources : Holds ctx s d.seed.req) :
    scalarResult s d.seedOp = .ok (some (.fp d.p (ctx.x.seed d.p d.seed))) := by
  unfold Plan.seedFits at ok
  unfold Plan.seedOp
  cases atSeed : d.seed with
  | scalar i =>
    rw [atSeed] at sources
    have hit := one sources
    simp only [Atom.eval] at hit
    simp [Input.seed,scalarResult,live hit,bind,Except.bind,pure,Except.pure]
  | bits a =>
    rw [atSeed] at sources ok
    have get := operand sources
    simp only [scalarResult,get,bind,Except.bind,ok,↓reduceIte,pure,Except.pure,Input.seed,representation]

theorem instruction (r : Rule) (ok : r.ready ctx) (sources : Holds ctx s (r.needs d)) :
    runOp policy s ctx.x.mem (r.op d) =
      .ok ⟨true,s.set! (r.write d).1 ((r.write d).2.eval ctx),ctx.x.mem⟩ := by
  cases r with
  | seed =>
    have read := seed ok.1 sources
    rw [← ok.2] at read
    simp [Rule.op,Rule.write,runOp,read,Atom.eval,bind,Except.bind,pure,Except.pure]
  | init =>
    have read := operand sources
    rw [← ok] at read
    simp [Rule.op,Rule.write,runOp,read,Atom.eval,bind,Except.bind,pure,Except.pure]
  | alias dst src counter =>
    cases counter <;>
      have hit := one sources <;>
      simp [Atom.eval] at hit <;>
      simp [Rule.op,Rule.write,runOp,word hit,Atom.eval,bind,Except.bind,pure,Except.pure]
  | offset stream =>
    have hit := one sources
    simp only [Atom.eval] at hit
    have read := word hit
    simp only [Rule.op,Rule.write,runOp,read,Atom.eval,bind,Except.bind,pure,Except.pure]
    rfl
  | load stream =>
    have v := sources (stream.view,.view stream.view) (.head _)
    have off := sources (stream.offset,.offset stream.layout) (.tail _ (.head _))
    simp only [Atom.eval] at v off
    have fact : (ctx.i * stream.layout.bytes.toUInt64).toNat = ctx.i.toNat * stream.layout.bytes := by
      rw [UInt64.toNat_mul,show stream.layout.bytes.toUInt64.toNat = stream.layout.bytes from Nat.mod_eq_of_lt ok.1,Nat.mod_eq_of_lt ok.2.1]
    have bound := ok.2.2.1
    simp only [Rule.op,Rule.write,runOp,byteView v,word off,fact,Atom.eval,Lane.word,bind,Except.bind,
      pure,Except.pure,if_neg (Nat.not_lt.mpr bound)]
  | decode stream =>
    have hit := one sources
    simp only [Atom.eval] at hit
    have bound := ok.2.2.2
    simp only [Rule.op,Rule.write,runOp,scalarResult,word hit,Atom.eval,bind,Except.bind,pure,Except.pure,bound,↓reduceIte,representation]
  | transfer =>
    have hit := one sources
    simp only [Atom.eval] at hit
    simp [Rule.op,Rule.write,runOp,scalarResult,live hit,Atom.eval,bind,Except.bind,pure,Except.pure]
  | drop stream | clear =>
    have hit := one sources
    simp only [Atom.eval] at hit
    simp [Rule.op,Rule.write,runOp,release,live hit,Atom.eval,bind,Except.bind,pure,Except.pure]
  | increment =>
    have hit := one sources
    simp only [Atom.eval] at hit
    simp only [Rule.op,Rule.write,runOp,word hit,Atom.eval,bind,Except.bind,pure,Except.pure]
    rfl
  | publish =>
    have hit := one sources
    simp only [Atom.eval] at hit
    cases h : d.typed <;>
      simp [Rule.op,Rule.write,h,Plan.outputs,runOp,scalarResult,live hit,typed hit,Atom.eval,bind,Except.bind,pure,Except.pure]
    rw [carrier]

end ViveProofs.Arithmetic.Ambient.Region
