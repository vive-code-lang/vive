-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Guard
import Vive.Core.Reference.FrameOccupancy.Transition.Values
import Vive.Core.Reference.FrameOccupancy.Ready.StorageInputs
import Vive.Core.Typing.Objects

/-! Frame transfers for host values and their object representations. -/
namespace Vive.Core.Reference.FrameOccupancy.Composition
open Ownership

def received (rs : List Record) (row : Facts) (d : Nat) (ty : Ty) (refusal : Bool) :=
  let result := Fact.store (layout rs ty)
  if disposable rs row[d]! && disposable rs result then
    some (Edges.mk (row.set! d result) (if refusal then some row else none))
  else none

def host (rs : List Record) (row : Facts) : Op → Option Edges
  | .host (.field d i _ _ j) => do
    let some (.reference t) := row[i]!.kind | none
    let .product ts := layout rs t | none
    let ty ← ts[j]?
    received rs row d ty false
  | .host (.get d i _) => do
    let some (.slice t) := row[i]!.kind | none
    received rs row d t true
  | .host (.shareBytes d _) => received rs row d .bytes false
  | .host (.table d _ rows) =>
    if ∀ i ∈ rows, row[i]!.kind = some .bytes then received rs row d (.slice .bytes) false else none
  | .host (.textEq ..) => some ⟨row,some row⟩
  | _ => none

/-- Match the concrete decoder layout to the complete nested value type.
    An offset must exist for every product field. -/
def representation (rs : List Record) (obj : ObjectShape) (expected : Layout) : Bool :=
  match obj,expected with
  | .scalar t,k => layout rs t == k
  | .array n e,.product ts => n == ts.length && ts.all (fun t => representation rs e (layout rs t))
  | .product _ fs,.product ts =>
    fs.length == ts.length && fs.length ≤ obj.layout.offsets.length &&
      (fs.attach.zip ts).all (fun (f,t) => representation rs f.val (layout rs t))
  | _,_ => false
termination_by sizeOf obj
decreasing_by
  · simp; omega
  · have := List.sizeOf_lt_of_mem f.property
    simp; omega

def wholeSource (rs : List Record) (e : Ty) (k : Layout) : Bool :=
  match k with
  | .reference t => StorageRead.window.accepts true (layout rs t) && elements e (layout rs t)
  | _ => StorageRead.window.accepts false k && elements e k

def objects (rs : List Record) (a : Facts) (typed : Nat → Layout) : Op → Option Edges
  | .object (.reborrow dst src) =>
    match typed dst with
    | .slice t =>
      if disposable rs a[dst]! ∧ a[src]!.kind.any (wholeSource rs t) then
        some {yes := a.set! dst (a[src]!.borrow (.slice t))}
      else none
    | _ =>
      if disposable rs a[dst]! ∧ disposable rs a[src]! ∧ (a[src]!.kind = some .bytes ∨ a[src]!.kind = some .span) then
        some {yes := a.set! dst a[src]!}
      else none
  | .object (.lend dst ..) =>
    if disposable rs a[dst]! then some {yes := a.set! dst .bytes} else none
  | .object (.restore dst _ n t edit) =>
    let target := layout rs (n.sourceType t)
    let shape := n.element t
    if !edit then some {yes := a}
    else if a[dst]!.fits target ∧ shape.describes rs t ∧ shape.plain then some {yes := a.set! dst (Fact.store target)}
    else none
  | .object (.beginPrefix dst n) => do
    let .arrayPrefix _ t := typed dst | none
    if disposable rs a[dst]! then return { yes := a.set! dst (.data (.arrayPrefix n t)) }
    none
  | .object (.openPrefix dst src n) => do
    let .arrayPrefix _ t := typed dst | none
    if src ≠ dst ∧ disposable rs a[dst]! ∧ a[src]!.fits (layout rs (.array n t)) then
      return { yes := (a.set! src .vacant).set! dst (.data (.arrayPrefix n t)) }
    none
  | .object (.closePrefix dst src n) => do
    let some (.arrayPrefix size t) := a[src]!.kind | none
    if src ≠ dst ∧ disposable rs a[dst]! ∧ size = n then
      return ⟨(a.set! src .vacant).set! dst (.data (layout rs (.array n t))),some a⟩
    none
  | .object (.pushPrefix home item n) => do
    let .data (.arrayPrefix size t) := a[home]! | none
    if home ≠ item ∧ a[item]!.fits (layout rs t) ∧ size = n then return ⟨a.set! item .vacant,some a⟩
    none
  | .object (.popPrefix home item) => do
    let .data (.arrayPrefix _ t) := a[home]! | none
    if home ≠ item ∧ disposable rs a[item]! then return ⟨a.set! item (Fact.store (layout rs t)),some a⟩
    none
  | .object (.fill dst src n) => do
    let .product ts := typed dst | none
    if disposable rs a[dst]! ∧ disposable rs a[src]! ∧ n = ts.length ∧
        ∀ t ∈ ts, a[src]!.fits (layout rs t) then return {yes := a.set! dst (.data (.product ts))}
    none
  | .object (.view dst ..) | .object (.project dst ..) =>
    if disposable rs a[dst]! then some ⟨a.set! dst .bytes,some a⟩ else none
  | .object (.read dst _ _ shape) =>
    let target := typed dst
    if disposable rs a[dst]! ∧ disposable rs (Fact.store target) ∧ representation rs shape target then
      some ⟨a.set! dst (Fact.store target),some a⟩
    else none
  | .object (.write ..) => some ⟨a,some a⟩
  | _ => none

end Vive.Core.Reference.FrameOccupancy.Composition
