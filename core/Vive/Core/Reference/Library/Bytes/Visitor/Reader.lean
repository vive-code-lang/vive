-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Bytes.Visitor.Cases

/-! Check both visitor styles through the real load and store callees
    and the Surface transport of their result words. -/
namespace Vive.Core.Reference.Library.Bytes.Visitor
open Adapter Access

private def ceiling (k : Kind) (s : Path) : Label Local → Option UInt64
  | .prior => some 255
  | .value => some (if s.write then 255 else 319)
  | .local_ .key | .local_ .stop => if k = .serial then some 63 else none
  | .local_ .delta => some 63
  | .local_ .plus => some 318
  | _ => none

private theorem bounded (d : Input k s) (h : ceiling k s a = some n) : (env k s d).scalar a ≤ n := by
  cases a with
  | index | extent => contradiction
  | prior => cases h; exact byte_fits _
  | value =>
    change some (if s.write then 255 else 319) = some n at h
    cases h
    by_cases write : s.write
    · rw [if_pos write]
      have accepted := ((focus k s).storable d).trans write
      exact (of_decide_eq_true accepted).2.1
    · rw [if_neg write]
      exact UInt64.le_iff_toNat_le.mpr d.val.increment.2
  | local_ a =>
    cases a with
    | delta => cases h; exact d.val.delta_bound
    | plus => cases h; exact UInt64.le_iff_toNat_le.mpr d.val.sum.2
    | key | stop =>
      simp only [ceiling] at h
      split at h
      · rename_i serial
        cases h
        first | exact (d.val.domain serial).1 | exact (d.val.domain serial).2
      · contradiction

private def compare? (k : Kind) (s : Path) (op : IR.Cmp) (a b : Number (Label Local)) :
    Option (Comparison (env k s) op a b) := match op,a,b with
  | .eq,.ref (.local_ .key),.ref (.local_ .stop) =>
    some ⟨s.same,fun x => congrArg Path.same x.property⟩
  | .le,.ref a,.lit limit =>
    match h : ceiling k s a with
    | none => none
    | some n => if order : n ≤ limit then
        some ⟨true,fun x => decide_eq_true (UInt64.le_trans (bounded x h) order)⟩
      else none
  | _,_,_ => none

private def calculate? (k : Kind) (s : Path) (op : IR.Bin) (a b : Number (Label Local)) :
    Option (Calculation (env k s) op a b) := match op,a,b with
  | .band,.ref (.local_ .key),.lit n =>
    if h : k = .bridge ∧ n = 15 then some ⟨.ref (.local_ .delta),fun _ => by obtain ⟨rfl,rfl⟩ := h; rfl⟩ else none
  | .add,.ref .prior,.ref (.local_ .key) =>
    if h : k = .serial then some ⟨.ref (.local_ .plus),fun _ => by cases h; rfl⟩ else none
  | .add,.ref .prior,.ref (.local_ .delta) => some ⟨.ref (.local_ .plus),fun _ => rfl⟩
  | .add,.ref (.local_ .plus),.lit n =>
    if h : n = 1 then some ⟨.ref .value,fun _ => by cases h; rfl⟩ else none
  | _,_,_ => none

private def paths (k : Kind) (p : Checked) : Cases (@Request.call k) Path (Label Local) Unit p where
  all := Path.all
  covers := Path.covers
  classify := Request.path
  world := env k
  pattern := pattern k
  meaning := meaning
  reader s := { primitive := (focus k s).effect, compare := compare? k s, calculate := calculate? k s }

def certify? (k : Kind) (p : Checked) (q : CheckedProc) : Option (Certificate p q k) := (paths k p).certify? q

end Vive.Core.Reference.Library.Bytes.Visitor
