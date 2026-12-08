-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Storage.Paths
import Vive.Core.IR.Operands
import Vive.Core.IR.ObjectQueries
import Vive.Core.Requirements.Structural

/-! Elide a private array's repeated initializer when every observed
    element has already been assigned. -/
namespace Vive.Core.Initialization.Prefix

open Loops.Storage

private def success? (paths : Paths) (pc : Nat) : Option Nat := do
  guard (pc != 0)
  let [(source,.success)] := paths.incoming[pc]! | none
  return source

/-- A unit increment extends the initialized prefix if it follows the
    successful store of its next element. Other entries to the increment
    or to the intervening discard break this implication. -/
private def appended? (p : CheckedProc) (paths : Paths) (root count pc : Nat) : Option Nat := do
  let discard ← success? paths pc
  let .step (.clear item) .. := p.code[discard]! | none
  let store ← success? paths discard
  let .step (.exchange dst (.reg index) value) .. := p.code[store]! | none
  guard (dst == root && index == count && value == item && item != count)
  return store

/-- At each reader, prove that the elements below its count are initialized.
    A zero starts an empty prefix and a new fill invalidates the old one.
    Readers with common reaching writes share the backward traversal. -/
private def initialized (p : CheckedProc) (paths : Paths) (root : Nat) (reads : List (Nat × Nat)) : Bool :=
  paths.proveAll reads (fun _ => false) fun _ count (at_,edge) => Id.run do
    let prior := Evidence.prior at_ count
    let .step op .. := p.code[at_]! | return prior
    if edge == .success then
      match op with
      | .object (.fill dst ..) | .clear dst =>
        if dst == root then return .unknown
      | .set dst (.lit 0) => if dst == count then return .established
      | .bin .add dst (.reg source) (.lit 1) =>
        if dst == count && source == count then
          if let some store := appended? p paths root count at_ then return .prior store count
      | _ => pure ()
    let changed := op.foldOperands false (fun found role i => found || (i == count && role != .read))
      (fun found _ => found)
    return if changed then .unknown else prior

private def guardAt? (p : CheckedProc) (paths : Paths) (pc : Nat) (index : Arg) : Option (Nat × Nat) := do
  let test ← success? paths pc
  let .step (.cmp .lt i (.reg count)) .. := p.code[test]! | none
  guard (i == index)
  return (test,count)

private def selected? (p : CheckedProc) (paths : Thunk Paths) (privateSlot : Nat → Bool)
    (root : Nat) (uses : List Nat) : Option (List Nat) := do
  let mut selected := []
  let mut reads := []
  for pc in uses do
    match p.code[pc]! with
    | .step (.object (.fill dst ..)) .. =>
      guard (dst == root)
      selected := pc :: selected
    | .step (.exchange dst (.reg _) item) yes _ =>
      let .step (.clear dead) .. := p.code[yes]! | none
      guard (dst == root && dead == item && privateSlot item)
      selected := pc :: selected
    | .step (.borrowCell _ source i) .. =>
      let (test,count) ← guardAt? p paths.get pc i
      guard (source == root && privateSlot count)
      reads := (test,count) :: reads
    | .step (.len ..) .. | .step (.clear _) .. => pure ()
    | _ => none
  unless reads.isEmpty do guard (initialized p paths.get root reads)
  return selected

/-- Emit the fill and store decisions together. A removed fill requires
    one-way stores, since reading the displaced value may read beyond
    the initialized prefix. The layout check rules out padding and opaque values. -/
def sites (p : CheckedProc) (records : List Record) : Std.HashSet Nat := Id.run do
  let mut roots : Std.HashSet Nat := {}
  for ins in p.code do
    match ins with
    | .step (.object (.fill dst ..)) .. => roots := roots.insert dst
    | .step (.bank _) .. | .step (.protocol _) .. | .step .choice .. | .step .joinStart .. => return {}
    | _ => pure ()
  if roots.isEmpty then return {}
  let slots := p.decl.slots.toArray
  let mut homes : Std.HashSet Nat := {}
  for (s,i) in p.decl.slots.zipIdx do
    if let some (parent,_) := s.placeHome then homes := (homes.insert i).insert parent
  let nargs := p.decl.args.length
  let privateSlot := fun i => i ≥ nargs && !homes.contains i
  roots := roots.filter fun i => privateSlot i && slots[i]!.canForget &&
    (ObjectShape.byteLayoutOf records slots[i]!.ty).toOption.any Prod.snd
  if roots.isEmpty then return {}
  let mut uses := Array.replicate slots.size []
  for h : pc in [:p.code.size] do
    let .step op .. := p.code[pc] | continue
    let add := fun (xs : Array (List Nat)) i => if roots.contains i then xs.modify i (pc :: ·) else xs
    uses := op.foldOperands uses (fun xs _ i => add xs i) fun xs arg =>
      match arg with | .reg i => add xs i | .lit _ => xs
  let paths := Thunk.mk fun _ => Paths.index p #[]
  let mut result : Std.HashSet Nat := {}
  for root in roots do
    if let some selected := selected? p paths privateSlot root uses[root]! then
      for pc in selected do result := result.insert pc
  return result

end Vive.Core.Initialization.Prefix
