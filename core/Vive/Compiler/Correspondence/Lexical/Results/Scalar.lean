-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Results.Context
import Vive.Compiler.Correspondence.Lexical.Scalar

/-! Infer the ordinary result of a lexical expression when its storage
    check or callee declares a shape. Every prefix that publishes a
    propagated error already satisfies the enclosing result shape. -/
namespace Vive.Compiler.Correspondence.Lexical
namespace Results
open Core (Result)

structure Expression (r : Replies) (result : Shape) (ctx : Context) (s : Scalar) where
  range : Range
  run : ∀ vars, Ready ctx vars → Sound r result range.accepts (s.value vars)

private theorem joined {a b : Range} (later : a.accepts x) (child : b.accepts y) :
    (Range.launched (a.merge b)).accepts (Task.joined x y) := by
  rcases x with _|(_|_) <;> cases y <;> try trivial
  simp only [Task.joined]
  split
  · rename_i ok
    cases ok
    exact Range.appended later child
  · exact Or.inl rfl

private theorem Sound.queue {result : Shape} {a b : Range} (r : Sound replies result a.accepts (later ()))
    (c : Sound replies result b.accepts (child ())) :
    Sound replies result (Range.launched (a.merge b)).accepts (Task.queue g name later child) := by
  apply Sound.ask
  intro v _
  split
  · exact r.bind (fun _ x => c.bind (fun _ y => .done (joined x y)))
  · exact .done (Or.inl rfl)

mutual

def expression (r : Replies) (result : Shape) (ctx : Context) : (s : Scalar) → Result (Expression r result ctx s)
  | .lit w => .ok ⟨.shape (.atom (.fixed w)),fun _ _ => .done (Shape.atom_iff.mpr (Domain.fixed_iff.mpr rfl))⟩
  | .var k => .ok ⟨ctx.kind k,fun _ ready => .done (ready.lookup k)⟩
  | .refuse => .ok ⟨.empty,fun _ _ => .done trivial⟩
  | .restrict d e => do
    let p ← expression r result ctx e
    return ⟨.shape d,fun vars ready => (p.run vars ready).thenSome fun x _ => Sound.restrict d x⟩
  | .binary _ left right _
  | .compare _ left right _
  | .wordOp _ left right => do
    let a ← expression r result ctx left
    let b ← expression r result ctx right
    return ⟨.any,fun vars ready => (a.run vars ready).asWord.thenSome fun _ _ => (b.run vars ready).asWord.thenSome fun _ _ => Sound.any⟩
  | .choose test yes no => do
    let c ← expression r result ctx test
    let y ← expression r result ctx yes
    let n ← expression r result ctx no
    return ⟨y.range.join n.range,fun vars ready => (c.run vars ready).asWord.thenSome fun _ _ => by
      split
      · exact (y.run vars ready).join_left
      · exact (n.run vars ready).join_right⟩
  | .isolated args body => do
    let a ← expression r result ctx args
    let b ← expression r result [(.actuals,a.range)] body
    return ⟨b.range,fun vars ready => (a.run vars ready).thenSome fun _ h => b.run _ (.cons h .nil)⟩
  | .recover key e yes no => do
    let arg ← expression r result ctx e
    let y ← expression r result ((key,arg.range)::ctx) yes
    let n ← expression r result ctx no
    return ⟨y.range.join n.range,fun vars ready => (arg.run vars ready).bind fun v h => by
      cases v
      · exact (n.run vars ready).join_right
      · exact (y.run _ (.cons h ready)).join_left⟩
  | .queued _ _ later child => do
    let a ← expression r result ctx later
    let c ← expression r result ctx child
    return ⟨.launched (a.range.merge c.range),fun vars ready => (a.run vars ready).queue (c.run vars ready)⟩
  | .invoke key xs => do
    let args ← operands r result ctx xs
    return ⟨r key,fun vars ready => (args.run vars ready).thenSome fun _ _ => .ask (fun _ ok => .done ok)⟩
  | .form _ xs => do
    let args ← operands r result ctx xs
    return ⟨.any,fun vars ready => (args.run vars ready).thenSome fun _ _ => Sound.any⟩
  | .tuple xs => operands r result ctx xs
  | .variant _ _ xs => do
    let args ← operands r result ctx xs
    return ⟨.any,fun vars ready => (args.run vars ready).thenSome fun _ _ => Sound.any⟩
  | .propagate contract e => do
    let p ← expression r result ctx e
    if ok : p.range.within contract.input ∧ contract.output = result then
      return ⟨.shape contract.source,fun vars ready => (p.run vars ready).thenSome fun _ h => Sound.propagate (Range.contains h ok.1) ok.2⟩
    if launch : p.range = .launched p.range.payload ∧ result.contains (contract.repack 1 0 [0]) then
      return ⟨Range.unpacked p.range.payload contract.source,fun vars ready => (p.run vars ready).thenSome fun xs h =>
        Sound.launch (t := contract) (Eq.mp (congrArg (fun r : Range => r.fits xs) launch.1) h) launch.2⟩
    throw "unproved error propagation domain"
  | .project p base => do
    let arg ← expression r result ctx base
    return ⟨arg.range.project p,fun vars ready => (arg.run vars ready).thenSome fun _ ok => .done (Range.field ok p)⟩
  | .update _ base rhs => do
    let a ← expression r result ctx base
    let b ← expression r result ctx rhs
    return ⟨.any,fun vars ready => (a.run vars ready).thenSome fun _ _ => (b.run vars ready).thenSome fun _ _ => Sound.any⟩
  | .withVar key e body => do
    let arg ← expression r result ctx e
    let b ← expression r result ((key,arg.range)::ctx) body
    return ⟨b.range,fun vars ready => (arg.run vars ready).thenSome fun _ h => b.run _ (.cons h ready)⟩

def operands (r : Replies) (result : Shape) (ctx : Context) : (xs : List Scalar) → Result (Expression r result ctx (.tuple xs))
  | [] => .ok ⟨.shape Shape.unit,fun _ _ => .done (Shape.unit_iff.mpr rfl)⟩
  | x::xs => do
    let a ← expression r result ctx x
    let b ← operands r result ctx xs
    return ⟨a.range.product b.range,fun vars ready => (a.run vars ready).thenSome fun _ y =>
      (b.run vars ready).thenSome fun _ z => .done (Range.pair y z)⟩

end

end Results

end Vive.Compiler.Correspondence.Lexical
