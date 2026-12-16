-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Guard

/-! Frame transfers for buffers, indexed storage and compaction cursors. -/
namespace Vive.Core.Reference.FrameOccupancy.Composition
open Ownership

def storage (rs : List Record) (a : Facts) (typed : Nat → Layout) : Op → Option Edges
  | .init dst _ => do
    let .buffer t := typed dst | none
    return ⟨a.set! dst (.data (.buffer t)),some a⟩
  | .sinit dst _ => do
    let .indexed t := typed dst | none
    return ⟨a.set! dst (.data (.indexed t)),some a⟩
  | .sput table _ item => do
    let .data (.indexed t) := a[table]! | none
    if a[item]!.fits (layout rs t) then
      return ⟨(a.set! item .vacant).set! table a[table]!,some a⟩
    none
  | .stake table _ item => do
    let .data (.indexed t) := a[table]! | none
    return ⟨a.set! item (Fact.store (layout rs t)),some a⟩
  | .put buf item => do
    let .data (.buffer t) := a[buf]! | none
    if a[item]!.fits (layout rs t) then
      return ⟨(a.set! item .vacant).set! buf a[buf]!,some a⟩
    none
  | .take buf item => do
    let .data (.buffer t) := a[buf]! | none
    return ⟨a.set! item (Fact.store (layout rs t)),some a⟩
  | _ => none

def sparse (rs : List Record) (a : Facts) : Op → Option Edges
  | .smove src _ dst _ => do
    let .data (.indexed _) := a[src]! | none
    if a[src]! = a[dst]! then return ⟨a,some a⟩
    none
  | .exchangeField table _ field item => do
    let .data (.indexed t) := a[table]! | none
    let .product members := layout rs t | none
    let ty ← members[field]?
    if a[item]!.fits (layout rs ty) then
      return ⟨a.set! item (Fact.store (layout rs ty)),some a⟩
    none
  | .smoveWithin table .. | .srotate table .. => do
    let .data (.indexed _) := a[table]! | none
    return ⟨a,some a⟩
  | _ => none

def growth (a : Facts) : Op → Option Edges
  | .reserve i _ =>
    if a[i]! matches .data .owner | .data (.buffer _) | .data (.indexed _) then some ⟨a,some a⟩ else none
  | _ => none

def dense (rs : List Record) (a : Facts) (typed : Nat → Layout) : Op → Option Edges
  | .cellStorage dst src narrow => do
    let target ← match narrow, a[src]!.kind with
      | true, some (.buffer t) => some (Layout.cell t)
      | false, some (.cell t) => some (Layout.buffer t)
      | _, _ => none
    if src ≠ dst ∧ disposable rs a[dst]! then
      return ⟨(a.set! src .vacant).set! dst (.data target), if narrow then some a else none⟩
    none
  | .cellNew dst src => do
    let .cell t := typed dst | none
    if src ≠ dst ∧ disposable rs a[dst]! ∧ a[src]!.fits (layout rs t) then
      return ⟨(a.set! src .vacant).set! dst (.data (.cell t)),some a⟩
    none
  | .cellTake src dst => do
    let .data (.cell t) := a[src]! | none
    if src ≠ dst ∧ disposable rs a[dst]! then
      return { yes := (a.set! src .vacant).set! dst (Fact.store (layout rs t)) }
    none
  | .shrinkTo buf _ | .swap buf .. | .reverseRange buf .. => do
    let .data (.buffer _) := a[buf]! | none
    return ⟨a,some a⟩
  | .exchange buf _ item =>
    let k := typed item
    if buf ≠ item ∧ a[item]!.fits k then
      let valid := match a[buf]! with
        | .data (.product ts) => ts.all (fun t => layout rs t == k)
        | .data (.arrayPrefix _ t) | .data (.buffer t) => layout rs t == k
        | _ => false
      if valid then some ⟨a.set! item (Fact.store k),some a⟩ else none
    else none
  | _ => none

inductive CopySource where
  | within
  | slice (slot : Nat)
  | seed (slot : Nat)

def CopySource.input? (src : CopySource) (t : Ty) : Option (Nat × Ty) :=
  match src with
  | .within => none
  | .slice i => some (i,.slice t)
  | .seed i => some (i,t)

def copyable (rs : List Record) (row : Facts) (buf : Nat) (src : CopySource) : Bool :=
  match row[buf]! with
  | .data (.buffer t) =>
    disposable rs (Fact.store (layout rs t)) && (src.input? t).all fun (i,ty) => decide (row[i]!.fits (layout rs ty))
  | _ => false

def copyTarget : Op → Option (Nat × CopySource)
  | .copyWithin buf .. | .extendWithin buf .. => some (buf,.within)
  | .appendSlice buf src | .copyFromSlice buf _ _ src => some (buf,.slice src)
  | .fillRange buf _ _ seed => some (buf,.seed seed)
  | _ => none

def copies (rs : List Record) (row : Facts) (op : Op) : Option Edges := do
  let (buf,src) ← copyTarget op
  if copyable rs row buf src then some ⟨row,some row⟩ else none

def compact (rs : List Record) (row : Facts) : Op → Option Edges
  | .compactOpen d i start => do
    let .data (.buffer t) := row[i]! | none
    if i ≠ d ∧ disposable rs row[d]! then
      return ⟨(row.set! i .vacant).set! d (.data (.cursor t)), if start = .lit 0 then none else some row⟩
    none
  | .compactClose d i => do
    let .data (.cursor t) := row[i]! | none
    if i ≠ d ∧ disposable rs row[d]! then
      return ⟨(row.set! i .vacant).set! d (.data (.buffer t)),some row⟩
    none
  | .compactNext i d | .compactNextBack i d => do
    let .data (.cursor t) := row[i]! | none
    if i ≠ d ∧ disposable rs row[d]! then return ⟨row.set! d (Fact.store (layout rs t)),some row⟩
    none
  | .compactKeep i d => do
    let .data (.cursor t) := row[i]! | none
    if i ≠ d ∧ row[d]!.fits (layout rs t) then return ⟨row.set! d .vacant,some row⟩
    none
  | .compactLast d i => do
    let some t := row[i]!.cursor? | none
    if disposable rs row[d]! then return ⟨row.set! d (row[i]!.borrow (.reference t)),some row⟩
    none
  | _ => none

end Vive.Core.Reference.FrameOccupancy.Composition
