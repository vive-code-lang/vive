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

private theorem positioned (s : Lane) (x : Vive.Core.Reference.Ambient.Region.Input) (i : UInt64) :
    (s.address x i).toNat = s.point x i.toNat := by
  simp only [Lane.point,Lane.address]
  cases s.path <;> simp

private theorem location (s : Lane) (ctx : Point d) :
    s.location.eval ctx = some (.word (s.address ctx.x ctx.i)) := by
  unfold Lane.location Lane.address
  cases s.path <;> rfl

theorem scale_fits (r : Rule) (form : r.scale? d = some (i,w))
    (ready : r.ready ctx) (sources : Holds ctx s (r.needs d)) :
    ∃ x, readArg s (.reg i) = .ok x ∧ x.toNat * w.toNat < 2^64 := by
  cases r <;> simp [Rule.scale?] at form
  case rowOffset =>
    obtain ⟨rfl,rfl⟩ := form
    exact ⟨ctx.x.row,word (one sources),ready⟩
  case offset stream =>
    obtain ⟨rfl,rfl⟩ := form
    have hit := one sources
    rw [location] at hit
    refine ⟨_,word hit,?_⟩
    rw [positioned,show stream.layout.bytes.toUInt64.toNat = stream.layout.bytes from Nat.mod_eq_of_lt ready.1]
    exact ready.2.1

theorem instruction (r : Rule) (mem : Memory) (area : r.accesses → mem = ctx.x.mem) (ok : r.ready ctx) (sources : Holds ctx s (r.needs d)) :
    runOp policy s mem (r.op d) =
      .ok ⟨true,s.set! (r.write d).1 ((r.write d).2.eval ctx),mem⟩ := by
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
  | beginRow =>
    change ctx.x.row = 0 at ok
    simp [Rule.op,Rule.write,runOp,Atom.eval,ok,readArg,bind,Except.bind,pure,Except.pure]
  | aliasRow | advanceRow | rowOffset =>
    have hit := one sources
    simp only [Atom.eval] at hit
    simp [Rule.op,Rule.write,runOp,word hit,Atom.eval,bind,Except.bind,pure,Except.pure] <;> rfl
  | takeBits | resultBits =>
    have hit := one sources
    simp only [Atom.eval] at hit
    simp [Rule.op,Rule.write,runOp,scalarResult,typed hit,Atom.eval,carrier,bind,Except.bind,pure,Except.pure]
  | base g =>
    have row := sources (g.row,.row) (.head _)
    have width := sources (g.cols,.word g.cols) (.tail _ (.head _))
    simp only [Atom.eval] at row width
    simp only [Rule.op,Rule.write,runOp,word row,word width,Atom.eval,bind,Except.bind,pure,Except.pure]
    rfl
  | position g =>
    have base := sources (g.base,.base g) (.head _)
    have col := sources (d.counter,.index) (.tail _ (.head _))
    simp only [Atom.eval] at base col
    simp only [Rule.op,Rule.write,runOp,word base,word col,Atom.eval,bind,Except.bind,pure,Except.pure]
    rfl
  | translate t =>
    have root := sources (t.origin,.word t.origin) (.head _)
    have ix := sources (d.counter,.index) (.tail _ (.head _))
    simp only [Atom.eval] at root ix
    cases h : t.minus <;>
      simp [Rule.op,Rule.write,runOp,word root,word ix,Atom.eval,IEEE.Ambient.Reduction.Translation.eval,h,
        IR.Bin.eval,bind,Except.bind,pure,Except.pure]
  | offset stream =>
    have hit := one sources
    rw [location] at hit
    have read := word hit
    simp only [Rule.op,Rule.write,runOp,read,Atom.eval,bind,Except.bind,pure,Except.pure]
    rfl
  | headWord slot stream =>
    have v := one sources
    have desc := byteView v
    have room := ok.2
    have idx := ok.1
    have zero : readArg s (.lit 0) = .ok 0 := rfl
    simp [Rule.op,Rule.write,runOp,desc,area rfl,room,zero,Lane.word,idx,Atom.eval,bind,Except.bind,pure,Except.pure]
  | headValue slot stream =>
    have hit := one sources
    simp only [Atom.eval] at hit
    simp [Rule.op,Rule.write,runOp,scalarResult,word hit,ok.1,ok.2,representation,Atom.eval,bind,Except.bind,pure,Except.pure]
  | load stream =>
    rw [area rfl]
    have v := sources (stream.view,.view stream.view) (.head _)
    have off := sources (stream.offset,.offset stream) (.tail _ (.head _))
    simp only [Atom.eval] at v off
    have fact : (stream.address ctx.x ctx.i * stream.layout.bytes.toUInt64).toNat = stream.point ctx.x ctx.i.toNat * stream.layout.bytes := by
      rw [UInt64.toNat_mul,positioned,show stream.layout.bytes.toUInt64.toNat = stream.layout.bytes from Nat.mod_eq_of_lt ok.1,Nat.mod_eq_of_lt ok.2.1]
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
  | drop stream | clear | clearSum | dropHead =>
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
