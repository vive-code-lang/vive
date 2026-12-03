-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Sparse
import Vive.Core.Reference.FrameOccupancy.Allocation

namespace Vive.Core.Reference.FrameOccupancy.Composition
open Ownership

variable {resources : Resources}

/-- A transfer proves the abstract successor and accounts for the complete
    physical value at every overwritten position. -/
structure Handled [Resources] (rs : List Record) (args s : Slots) (m : Memory) (out : Effect) (e : Edges) : Prop where
  next : e.observed rs args out
  cost : Asset.capacity.frame s ≤ m.held → Ownership.Step s m out

theorem Handled.no (seen : Matches rs args a s) :
    Handled rs args s m ⟨false,s,m⟩ ⟨yes,some a⟩ := ⟨⟨_,rfl,seen⟩,fun _ => unchanged _ _⟩

def dense (rs : List Record) (a : Facts) (typed : Nat → Layout) : Op → Option Edges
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
        | .data (.buffer t) => layout rs t == k
        | _ => false
      if valid then some ⟨a.set! item (Fact.store k),some a⟩ else none
    else none
  | _ => none

theorem cell_consumed (seen : Matches rs args a s) (kind : a[src]! = .data (.cell t))
    (ne : src ≠ dst) (free : Room s dst) (raw : runOp policy s m (.cellTake src dst) = .ok out) :
    Handled rs args s m out { yes := (a.set! src .vacant).set! dst (Fact.store (layout rs t)) } := by
  obtain ⟨_,read,done⟩ := Result.bind_ok raw
  obtain ⟨_,found,contents⟩ := Result.bind_ok read
  cases seen.value (shape := .cell t) (.inr (by rw [kind];rfl)) found with
  | @cell _ v item =>
    cases contents
    cases done
    change Handled rs args s m ⟨true,(s.set! src none).set! dst (some v),_⟩ _
    refine ⟨(seen.put src (f := .vacant) rfl).put dst (Fact.stored item),fun enough => ?_⟩
    have source := source_slot found
    have resize (key : Asset) : key.frame ((s.set! src none).set! dst (some v)) + key.quota 1 = key.frame s := by
      have one := key.set s (inFrame source) none
      have two := key.set (s.set! src none) (i := dst) (by simpa [Array.set!_eq_setIfInBounds] using free.1) (some v)
      have same : (s.set! src none)[dst]! = s[dst]! := by simp [CallInventory.value_eq_join,Array.set!_eq_setIfInBounds,ne]
      simp only [source,same,free.2 key,Asset.some,Asset.none,Asset.buffer] at one two
      simp only [show #[v].toList = [v] from rfl,weight.cons,weight.nil,Nat.add_zero] at one
      omega
    refine ⟨Nat.le_refl _, fun key => ?_⟩
    have cost := resize key
    cases key <;> simp [Asset.held,Asset.released,Asset.quota] at cost ⊢ <;> omega

theorem dense_sound (seen : Matches rs args a s)
    (raw : runOp policy s m op = .ok out) (check : dense rs a typed op = some e) :
    Handled rs args s m out e := by
  cases op <;> try contradiction
  case cellNew dst src =>
    simp only [dense] at check
    split at check <;> try contradiction
    split at check <;> cases check
    rename_i fit
    obtain ⟨ne,clean,item⟩ := fit
    cases issue : Reference.request policy m 1 with
    | mk ok m' =>
      cases ok <;> simp only [runOp,issue,Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte,pure_bind] at raw
      · cases raw; exact ⟨⟨_,rfl,seen⟩,fun _ => refused issue⟩
      obtain ⟨v,read,done⟩ := Result.bind_ok raw
      cases done
      refine ⟨(seen.put src (f := .vacant) rfl).put dst (Fact.stored (.cell (seen.value item read))),fun _ => funded issue ?_⟩
      intro key
      have source := source_slot read
      have one := key.set s (inFrame source) none
      have two := key.set (s.set! src none) (i := dst) (by simpa [Array.set!_eq_setIfInBounds] using within seen clean)
        (some (.buffer 1 #[v]))
      have same : (s.set! src none)[dst]! = s[dst]! := by simp [CallInventory.value_eq_join,Array.set!_eq_setIfInBounds,ne]
      simp only [source,same,omitted key (seen.slot dst) clean,Asset.some,Asset.none,Asset.buffer] at one two
      simp only [show #[v].toList = [v] from rfl,weight.cons,weight.nil,Nat.add_zero] at two
      omega
  case cellTake src dst =>
    simp only [dense] at check
    split at check <;> try contradiction
    rename_i t kind
    split at check <;> cases check
    rename_i fit
    obtain ⟨ne,clean⟩ := fit
    exact cell_consumed seen kind ne (room seen clean) raw
  case shrinkTo buf floor =>
    simp only [dense] at check
    split at check <;> cases check
    rename_i ty kind
    obtain ⟨⟨old,xs⟩,read,next⟩ := Result.bind_ok raw
    obtain ⟨_,found,contents⟩ := Result.bind_ok read
    cases seen.value (shape := .buffer ty) (.inr (by rw [kind];rfl)) found with
    | buffer items =>
      cases contents
      obtain ⟨n,_,done⟩ := Result.bind_ok next
      dsimp only at done
      split at done
      · cases done; exact ⟨seen,fun _ => unchanged _ _⟩
      let target := max xs.size n.toNat
      cases issue : Reference.request policy m (max xs.size n.toNat) with
      | mk ok fresh =>
        cases ok <;> simp only [issue,Bool.not_false,Bool.not_true,Bool.false_eq_true,↓reduceIte,pure_bind] at done <;> cases done
        · exact ⟨⟨_,rfl,seen⟩,fun _ => refused issue⟩
        refine ⟨seen.update kind (.buffer items),fun enough => ?_⟩
        have held := source_slot found
        have cap := Asset.capacity.bounded (inFrame held)
        simp only [held,Asset.some,Asset.buffer,Asset.quota,if_true] at cap
        obtain ⟨owners,charged,ids,handles⟩ := requested issue
        refine ⟨by simp [owners],fun key => ?_⟩
        have resized := key.set s (inFrame held) (some (.buffer target xs))
        simp only [held,Asset.some,Asset.buffer] at resized
        cases key <;> simp [target,Asset.quota,Asset.released,Asset.held,owners,charged,ids,handles] at resized ⊢ <;> omega
  case swap buf _ _ | reverseRange buf _ _ =>
    simp only [dense] at check
    split at check <;> cases check
    rename_i ty kind
    obtain ⟨⟨cap,xs⟩,read,next⟩ := Result.bind_ok raw
    obtain ⟨_,found,contents⟩ := Result.bind_ok read
    cases seen.value (shape := .buffer ty) (.inr (by rw [kind];rfl)) found with
    | buffer items =>
      cases contents
      obtain ⟨_,_,next⟩ := Result.bind_ok next
      obtain ⟨_,_,done⟩ := Result.bind_ok next
      try dsimp only at done
      split at done
      · rename_i moved transition
        cases done
        have perm : moved.toList.Perm xs.toList := by
          first | exact IndexedBuffer.swap_perm transition | exact IndexedBuffer.reverseRange_perm transition
        refine ⟨seen.update kind (.buffer (fun v hit => items v (by simpa using perm.mem_iff.mp (by simpa using hit)))),?_⟩
        exact fun _ => preserved fun key => key.replace (by simp [source_slot found,weight.perm _ perm])
      · cases done; exact .no seen
  case exchange buf idx item =>
    simp only [dense] at check
    split at check <;> try contradiction
    rename_i fit
    split at check <;> try contradiction
    all_goals
      rename_i shape hit
      split at check <;> cases check
      rename_i compatible
      obtain ⟨v,read,next⟩ := Result.bind_ok raw
    · cases seen.value (shape := .product shape) (.inr (by rw [hit];rfl)) read with
      | @product _ vs width items =>
        obtain ⟨i,_,done⟩ := Result.bind_ok next
        dsimp only at done
        split at done
        · rename_i old oldAt
          obtain ⟨v,held,done⟩ := Result.bind_ok done
          cases done
          have idx : i.toNat < vs.length := (List.getElem?_eq_some_iff.mp oldAt).1
          have inTypes : i.toNat < shape.length := by omega
          have same := beq_iff_eq.mp (List.all_eq_true.mp compatible _ (List.getElem_mem inTypes))
          obtain ⟨oldType,record⟩ := replaceField (.product width items) (getElem?_pos shape i.toNat inTypes)
            (same.symm ▸ seen.value fit.2 held)
          rw [same,getElem!_pos vs i.toNat idx,(List.getElem?_eq_some_iff.mp oldAt).2] at oldType
          refine ⟨(seen.update hit record).put item (Fact.stored oldType),fun _ => preserved fun a => ?_⟩
          exact a.pair (inFrame (source_slot read)) (inFrame (source_slot held)) fit.1 (by
            have move := weight.replace a.value oldAt v
            simp only [source_slot read,source_slot held,Asset.some,Asset.record]
            omega)
        · cases done; exact .no seen
    · cases seen.value (shape := .buffer shape) (.inr (by rw [hit];rfl)) read with
      | @buffer xs _ cap items =>
        obtain ⟨_,_,next⟩ := Result.bind_ok next
        obtain ⟨pair,store,more⟩ := Result.bind_ok next
        simp only [readBuffer,read,bind,Except.bind,pure,Except.pure] at store
        cases store
        obtain ⟨i,_,next⟩ := Result.bind_ok more
        obtain ⟨v,held,done⟩ := Result.bind_ok next
        split at done
        · rename_i updated old moved
          cases done
          have perm := IndexedBuffer.exchange_perm moved
          have all (x : Value) (src : x ∈ old :: updated.toList) : Shaped rs (layout rs shape) x := by
            rcases List.mem_cons.mp (perm.mem_iff.mp src) with rfl | old
            · rw [beq_iff_eq.mp compatible]; exact seen.value fit.2 held
            · exact items _ (Array.mem_toList.mp old)
          have outType := (beq_iff_eq.mp compatible) ▸ all _ (.head _)
          refine ⟨(seen.update hit (.buffer (fun x h => all _ (.tail _ (Array.mem_toList.mpr h))))).put item
            (Fact.stored outType),fun _ => preserved fun a => ?_⟩
          exact a.pair (inFrame (source_slot read)) (inFrame (source_slot held)) fit.1 (by
            have transfer := weight.perm a.value perm
            simp only [weight.cons,source_slot read,source_slot held,Asset.some,Asset.buffer] at transfer ⊢
            omega)
        · cases done; exact .no seen

end Vive.Core.Reference.FrameOccupancy.Composition
