-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.HostTable
import Vive.Core.Reference.FrameOccupancy.Dense
import Vive.Core.Reference.FrameOccupancy.Projection

namespace Vive.Core.Reference.FrameOccupancy.Composition
open Ownership

private def received (rs : List Record) (row : Facts) (d : Nat) (ty : Ty) (refusal : Bool) :=
  let result := Fact.store (layout rs ty)
  if disposable rs row[d]! && disposable rs result then
    some (Edges.mk (row.set! d result) (if refusal then some row else none))
  else none

@[simp] theorem received_some : (received rs row d ty refusal).isSome =
    (disposable rs row[d]! && disposable rs (Fact.store (layout rs ty))) := by
  unfold received
  dsimp only
  split <;> simp_all

private theorem write (seen : Matches rs args row s) (checked : received rs row d ty refusal = some e)
    (value : Shaped rs (layout rs ty) v) : Handled rs args s m ⟨true,s.set! d (some v),m⟩ e := by
  simp only [received] at checked
  split at checked <;> cases checked
  rename_i good
  obtain ⟨old,new⟩ := Bool.and_eq_true_iff.mp good
  have item := Fact.stored (args := args) value
  exact ⟨seen.put d item,fun _ => preserved fun key =>
    key.replace ((omitted key (seen.slot d) old).trans (omitted key item new).symm)⟩

theorem Shaped.table [Resources] {rows : List Nat} (read : rows.mapM (liveAt s) = .ok vs)
    (typed : ∀ i ∈ rows, ∀ v, liveAt s i = .ok v → Shaped rs .bytes v) :
    Shaped rs (.slice .bytes) (HostTable.descriptor vs) := by
  refine .slice ?_ (by simp)
  intro v hit
  obtain ⟨i,mem,at_⟩ := Result.mapM_produced read (by simpa using hit)
  exact typed i mem v at_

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

theorem shared_image (made : sharedOctets value = .ok image) :
    ∃ data : ByteArray, image = ⟨.immutable data.data,0,data.size⟩ := by
  unfold sharedOctets at made
  split at made <;> try contradiction
  all_goals
    simp only [pure_bind] at made
    obtain ⟨data,_,result⟩ := Result.bind_ok made
    exact ⟨data,(Except.ok.inj result).symm⟩

theorem shared_issued (raw : runOp policy s m (.host (.shareBytes d src)) = .ok out) :
    ∃ value image, liveAt s src = .ok value ∧ sharedOctets value = .ok image ∧
      out = ⟨true,s.set! d (some (.byteView image)),m⟩ := by
  obtain ⟨_,read,done⟩ := Result.bind_ok raw
  obtain ⟨value,live,read⟩ := Result.bind_ok read
  obtain ⟨image,made,published⟩ := Result.bind_ok read
  cases published; cases done
  exact ⟨value,image,live,made,rfl⟩

theorem host_sound (seen : Matches rs args a s)
    (raw : runOp policy s m op = .ok out) (checked : host rs a op = some e) :
    Handled rs args s m out e := by
  cases op <;> try contradiction
  case host action =>
    obtain ⟨_,read,done⟩ := Result.bind_ok raw
    cases action with
    | shareBytes d src =>
      obtain ⟨_,_,_,made,rfl⟩ := shared_issued raw
      obtain ⟨_,rfl⟩ := shared_image made
      exact write seen checked (.bytes True.intro)
    | table d home rows =>
      simp only [host] at checked
      split at checked <;> try contradiction
      rename_i items
      obtain ⟨_,cells,rfl⟩ := HostTable.issued raw
      exact write seen checked (Shaped.table cells (fun i hit _ held => seen.value (.inr (items i hit)) held))
    | textEq l r =>
      cases checked
      obtain ⟨u,_,next⟩ := Result.bind_ok read
      obtain ⟨v,_,eq⟩ := Result.bind_ok next
      cases eq; cases done
      refine ⟨?_,fun _ => unchanged _ _⟩
      change (if u == v then Matches rs args a s else ∃ f, some a = some f ∧ Matches rs args f s)
      split
      · exact seen
      · exact ⟨_,rfl,seen⟩
    | field d i name field j =>
      simp only [host] at checked
      split at checked <;> try contradiction
      rename_i t ty
      split at checked <;> try contradiction
      rename_i ts shape
      obtain ⟨_,idx,ok⟩ := Option.bind_eq_some.mp checked
      obtain ⟨_,held,access⟩ := Result.bind_ok read
      cases seen.value (.inr ty) held with
      | reference target =>
        rw [shape] at target
        cases target with
        | product width items =>
          dsimp only at access
          split at access <;> try contradiction
          rename_i v place
          cases access; cases done
          exact write seen ok (Shaped.field (.product width items) idx place)
    | get d i atIndex =>
      simp only [host] at checked
      split at checked <;> try contradiction
      rename_i t ty
      obtain ⟨_,held,access⟩ := Result.bind_ok read
      cases seen.value (.inr ty) held with
      | @slice cells _ lo hi items bounds =>
        obtain ⟨n,_,step⟩ := Result.bind_ok access
        dsimp only at step
        split at step
        · cases step; cases done
          simp only [received] at checked
          split at checked <;> cases checked
          exact .no seen
        · cases step; cases done
          apply write seen checked
          have inside : lo+n.toNat < cells.size := by omega
          rw [getElem!_pos cells (lo+n.toNat) inside]
          exact items _ (Array.getElem_mem inside)

end Vive.Core.Reference.FrameOccupancy.Composition
