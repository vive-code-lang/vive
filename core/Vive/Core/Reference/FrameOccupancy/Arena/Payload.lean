-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Arena.Frame

namespace Vive.Core.Reference.Ownership.Arena
open Destination
open FrameOccupancy.Composition (source_slot Matches)

structure Payload where
  id : Nat
  index : Nat
  value : Value

def Payload.stored (x : Payload) (m : Memory) :=
  ∃ cells, m.arenas[x.id]? = some cells ∧ cells[x.index]? = some (.filled x.value)

def Payload.deposit (x : Payload) (s : Slots) (view ticket item : Nat) :=
  liveAt s view = .ok (.reference (.opaque "destinations" x.id)) ∧
    publication s (.fill view ticket item) = some (x.index,x.value)

/-- Recovery delivers the full array and count to the declared output.
    The payload remains at its original index. -/
def Payload.collected (x : Payload) (s : Slots) (m : Memory) (dst pool : Nat) (out : Effect) :=
  liveAt s pool = .ok (.opaque "destinations" x.id) ∧ out.mem.arenas[x.id]? = none ∧ out.ok ∧
    ∃ cells, m.arenas[x.id]? = some cells ∧
      out.slots[dst]? = some (some (.indexed (cells.countP occupied) (finish cells))) ∧
      (finish cells)[x.index]? = some (some x.value)

theorem Payload.keep {x : Payload} (hit : x.stored m) (same : Unchanged m n) : x.stored n := by
  simpa only [stored,same.1] using hit

private theorem Ticket.held {id : Nat} (h : Ticket s view ticket id xs) (key : ticketIndex s ticket = some i) :
    xs[i]? = some .reserved := by
  obtain ⟨w,value,bit⟩ := h.index
  rw [CallInventory.value_eq_join] at value
  simp only [ticketIndex,value,Option.some.injEq] at key
  exact key ▸ bit

private theorem written {xs ys : Cells} (change : Change xs before ys after posted)
    (held : ∀ i, before = some i → xs[i]? = some .reserved) (deposit : posted = some (index,v)) :
    ys[index]? = some (.filled v) := by
  cases change <;> try contradiction
  case settle value =>
    cases value
    · contradiction
    cases deposit
    have bound := (Array.getElem?_eq_some_iff.mp (held _ rfl)).1
    simp [settle,bound]

theorem Payload.published {x : Payload} (fill : x.deposit s view ticket item)
    (access : Access tags t s m (.fill view ticket item))
    (ran : runOp policy s m (.destination (.fill view ticket item)) = .ok out) : x.stored out.mem := by
  cases access with | fill arena grant =>
    cases grant.parent.symm.trans fill.1
    obtain ⟨xs,present,changed,_⟩ := projects .fill fill.1 arena.arena ran
    exact ⟨xs,present,written changed (fun _ h => grant.held h) fill.2⟩

private theorem untouched {xs ys : Cells} {j : Nat}
    (change : Change xs before ys after posted) (held : ∀ i, before = some i → xs[i]? = some .reserved)
    (present : xs[j]? = some (.filled v)) : ys[j]? = some (.filled v) := by
  cases change with
  | refused => exact present
  | @issue i _ claim =>
    have before := (Destination.reserved claim).1
    have apart : i ≠ j := by intro same; subst i; simp [present] at before
    unfold claim? at claim
    split at claim <;> try contradiction
    cases Option.some.inj claim
    rw [Array.getElem?_setIfInBounds_ne apart,present]
  | @settle i _ =>
    have before := held i rfl
    have apart : i ≠ j := by intro same; subst i; simp [present] at before
    rw [settle_other apart,present]

private theorem Payload.change {x : Payload} {id : Nat} (h : x.stored m) (site : Site s view ticket op)
    (parent : liveAt s view = .ok (.reference (.opaque "destinations" id))) (pool : m.arenas[id]? = some xs)
    (held : ∀ i, ticketIndex s ticket = some i → xs[i]? = some .reserved)
    (raw : runOp policy s m (.destination op) = .ok out) : x.stored out.mem := by
  obtain ⟨cells,read,item⟩ := h
  obtain ⟨ys,after,changed,_,other⟩ := projects site parent pool raw
  by_cases eq : id = x.id
  · subst id
    cases Option.some.inj (pool.symm.trans read)
    exact ⟨ys,after,untouched changed held item⟩
  · exact ⟨cells,(other _ eq).trans read,item⟩

theorem Payload.transfer {x : Payload} (prior : x.stored m) (world : Valid rs tags m)
    (access : Access tags t s m op) (seen : Matches rs args row s) (proof : Signature rs d row t op)
    (raw : runOp policy s m (.destination op) = .ok out) :
    x.stored out.mem ∨ ∃ dst pool, op = .finish dst pool ∧ x.collected s m dst pool out := by
  cases access
  case claim view parent =>
    have room {j : Nat} (free : row[j]! = .vacant) : s[j]? = some none := by
      have held := seen.slot j
      rw [free] at held
      have size : j < s.size := within seen (by rw [free]; rfl)
      change s[j]! = none at held
      rw [getElem!_pos s j size] at held
      rw [getElem?_pos s j size,held]
    have spare := room proof.2
    exact .inl (Payload.change prior (.claim spare) parent view.arena (by simp [ticketIndex,spare]) raw)
  case fill view grant => exact .inl (Payload.change prior .fill grant.parent view.arena (fun _ h => grant.held h) raw)
  case cancel view grant => exact .inl (Payload.change prior .cancel grant.parent view.arena (fun _ h => grant.held h) raw)
  case prepare =>
    obtain ⟨n,_,done⟩ := Result.bind_ok raw
    cases h : Reference.request policy m n.toNat with
    | mk ok other =>
      have unchanged := unchanged_request h
      cases ok <;> simp only [h,Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte,
        bind,Except.bind,pure,Except.pure,Except.ok.injEq] at done <;> subst out
      · exact .inl (Payload.keep prior unchanged)
      · obtain ⟨xs,pool,hit⟩ := prior
        have age := (world _ _ pool).1
        refine .inl ⟨xs,?_,hit⟩
        simp [Std.HashMap.getElem?_insert,unchanged.1,unchanged.2,Nat.ne_of_gt age,pool]
  case finish id pool root _ =>
    obtain ⟨xs,read,cell⟩ := prior
    obtain ⟨_,arena,done⟩ := Result.bind_ok raw
    obtain ⟨_,got,result⟩ := Result.bind_ok arena
    rw [root] at got
    cases got; cases result
    simp only [pool.read,finish_count,pure,Except.pure,Except.ok.injEq] at done
    subst out
    by_cases eq : id = x.id
    · subst id
      cases Option.some.inj (pool.arena.symm.trans read)
      have room {i : Nat} (free : row[i]! = .vacant) : i < s.size := within seen (by rw [free]; rfl)
      have bound := room proof.1
      exact .inr ⟨_,_,rfl,root,Std.HashMap.getElem?_erase_self,rfl,_,pool.arena,
        by simp [bound],by simp [finish,cell]⟩
    · exact .inl ⟨xs,by simp [Std.HashMap.getElem?_erase,eq,read],cell⟩

end Vive.Core.Reference.Ownership.Arena
