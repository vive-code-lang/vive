import Colang.Call

/-!
Checked basic blocks for a caller that owns initialized word arrays. The
source environment contains capacities, with no allocation identities. The
independent execution holds concrete resource owners and a word heap. Calls
consume no ownership and emit no dynamic validation. A release followed by
a use is rejected, even if the old backing address is still mapped.
-/
namespace Colang.Client
open Resource
open Memory (Layout)

abbrev Context := Slots Nat

inductive Code where
  | ret
  | resource (op : Op) (next : Code)
  | loop (a : Call.Args r s) (body : Kernel.Lane r s) (next : Code)

def checkTo (post : Context → Bool) (ctx : Context) : Code → Bool
  | .ret => post ctx
  | .resource op next => (checkOp op ctx).any (checkTo post · next)
  | .loop a _ next => Call.admits a (fun i => ctx[i]?.join) && checkTo post ctx next

def check := checkTo (·.all Option.isNone)

/-- The raw caller does not consult the source checker. The C loops implement
    the same erased word expressions; C compilation is a separate boundary. -/
def run (m : Machine) (h : Kernel.Heap) : Code → Option (Machine × Kernel.Heap)
  | .ret => some (m, h)
  | .resource op next => do run (← m.exec op) h next
  | .loop a body next =>
    run m (Kernel.run body.lower (Call.frame m a) h a.dst.len) next

def project (f : α → β) (slots : Slots α) : Slots β := slots.map (Option.map f)

@[simp] private theorem get_project (f : α → β) (slots : Slots α) (i : Nat) :
    (project f slots)[i]? = slots[i]?.map (Option.map f) := by simp [project]

private theorem mapOp (f : α → β) (s : Slots α) (op : Op) :
    checkOp op (project f s) = (checkOp op s).map (project f) := by
  cases op with
  | use i =>
    cases h : s[i]? with
    | none => simp [checkOp, h]
    | some v => cases v <;> simp [checkOp, h]
  | finish i =>
    cases h : s[i]? with
    | none => simp [checkOp, h]
    | some v => cases v <;> simp [checkOp, h, project]
  | move i j =>
    have c : (project f s).set i none = project f (s.set i none) := by simp [project]
    cases hi : s[i]? with
    | none => simp [checkOp, hi]
    | some v =>
      cases v with
      | none => simp [checkOp, hi]
      | some v =>
        cases hj : (s.set i none)[j]? with
        | none => simp [checkOp, hi, hj, c]
        | some u =>
          cases u <;> simp [checkOp, hi, c, hj] <;> simp [project]

private theorem rawOp {op : Op} {m : Machine} {t : Slots Owner}
    (h : checkOp op m.slots = some t) :
    ∃ m', m.exec op = some m' ∧ m'.slots = t ∧ m'.nextId = m.nextId := by
  cases op with
  | use i | finish i =>
    cases hi : m.slots[i]? with
    | none => simp [checkOp, hi] at h
    | some v =>
      cases v with
      | none => simp [checkOp, hi] at h
      | some x => simp_all [checkOp, Machine.exec]
  | move i j =>
    cases hi : m.slots[i]? with
    | none => simp [checkOp, hi] at h
    | some v =>
      cases v with
      | none => simp [checkOp, hi] at h
      | some x =>
        cases hj : (m.slots.set i none)[j]? with
        | none => simp [checkOp, hi, hj] at h
        | some u => cases u <;> simp_all [checkOp, Machine.exec]

def capacity (sizes : Layout) (o : Owner) := sizes[o.id]?.getD 0

def describe (m : Machine) (sizes : Layout) : Context := project (capacity sizes) m.slots

private theorem lengths_describe (m : Machine) (sizes : Layout) (good : Accounted m)
    (backing : m.nextId ≤ sizes.size) :
    (fun i => (describe m sizes)[i]?.join) = Call.lengths m sizes := by
  funext i
  cases h : m.slots[i]? with
  | none => simp [describe, Call.lengths, Call.owner, h]
  | some v =>
    cases v with
    | none => simp [describe, Call.lengths, Call.owner, h]
    | some x =>
      have hx : x.id < sizes.size := Nat.lt_of_lt_of_le (slot_id_lt good h) backing
      simp [describe, Call.lengths, Call.owner, h, capacity, hx]

/-- A certificate about every dynamic instruction. Calls have live, compatible
    actual heap spans and separate source/erased results. -/
inductive SafeRun (sizes : Layout) : Code → Machine → Kernel.Heap → Machine → Kernel.Heap → Prop where
  | ret : Accounted m → SafeRun sizes .ret m h m h
  | resource : m.exec op = some m' → Accounted m' → SafeRun sizes next m' h endM endH →
      SafeRun sizes (.resource op next) m h endM endH
  | loop (a : Call.Args r s) (body : Kernel.Lane r s) :
      Kernel.CheckedCall r (Call.frame m a) sizes →
      (∀ i < a.dst.len, h' (((Call.frame m a).ptr 0).addr i) = Kernel.result body (Call.frame m a) h i) →
      h' = Kernel.run body.lower (Call.frame m a) h a.dst.len →
      SafeRun sizes next m h' endM endH →
      SafeRun sizes (.loop a body next) m h endM endH

theorem safeRun_exec (safe : SafeRun sizes c m h endM endH) : run m h c = some (endM, endH) := by
  induction safe <;> simp_all [run]

theorem checkTo_sound (c : Code) (m : Machine) (h : Kernel.Heap) (sizes : Layout)
    (post : Context → Bool)
    (good : Accounted m) (backing : m.nextId ≤ sizes.size)
    (ok : checkTo post (describe m sizes) c = true) :
    ∃ endM endH, SafeRun sizes c m h endM endH ∧ Accounted endM ∧ endM.nextId = m.nextId ∧
      post (describe endM sizes) = true := by
  induction c generalizing m h with
  | ret =>
    exact ⟨m, h, .ret good, good, rfl, ok⟩
  | resource op next ih =>
    change (checkOp op (project (capacity sizes) m.slots)).any (checkTo post · next) = true at ok
    rw [mapOp] at ok
    cases hex : checkOp op m.slots with
    | none => simp [hex] at ok
    | some t =>
      have typed : checkOp op (shape m.slots) = some (project Owner.policy t) := by
        simpa [hex, shape, project] using mapOp Owner.policy m.slots op
      obtain ⟨m', step, hslots, counter⟩ := rawOp hex
      obtain ⟨u, hu, _, hg⟩ := checkOp_sound op m _ typed good
      rw [step] at hu
      cases hu
      have hok : checkTo post (describe m' sizes) next = true := by
        simpa [hex, describe, hslots] using ok
      obtain ⟨endM, endH, safe, conserved, ids, done⟩ := ih m' h hg (counter ▸ backing) hok
      exact ⟨_, _, .resource step hg safe, conserved, ids.trans counter, done⟩
  | loop a body next ih =>
    simp only [checkTo, Bool.and_eq_true, lengths_describe m sizes good backing] at ok
    let h' := Kernel.run body.lower (Call.frame m a) h a.dst.len
    obtain ⟨endM, endH, safe, conserved, ids, done⟩ := ih m h' good backing ok.2
    exact ⟨_, _, .loop a body (Call.admits_safe good a sizes ok.1)
      (Call.admitted_run good a sizes ok.1 body h) rfl safe, conserved, ids, done⟩

theorem closed_receipts {m : Machine} {sizes : Layout} (good : Accounted m)
    (done : (describe m sizes).all Option.isNone = true) :
    (m.receipts.map Receipt.id).Perm (List.range m.nextId) := by
  have empty : ∀ s ∈ m.slots, s = none := by
    simpa [describe, project, Function.comp_def] using done
  have vanished : m.slots.filterMap (fun o => o.map Owner.id) = [] := by
    simpa [List.filterMap_eq_nil_iff] using empty
  change ((m.slots.filterMap (fun o => o.map Owner.id)) ++ m.receipts.map Receipt.id).Perm _ at good
  simpa [vanished] using good

/-- A closing block returns with a receipt for every incoming or previously
    closed owner, in whatever order the program chose to finish them. -/
theorem check_sound (c : Code) (m : Machine) (h : Kernel.Heap) (sizes : Layout)
    (good : Accounted m) (backing : m.nextId ≤ sizes.size)
    (ok : check (describe m sizes) c = true) :
    ∃ endM endH, SafeRun sizes c m h endM endH ∧
      (endM.receipts.map Receipt.id).Perm (List.range m.nextId) := by
  obtain ⟨endM, endH, safe, conserved, ids, done⟩ :=
    checkTo_sound c m h sizes _ good backing ok
  exact ⟨_, _, safe, ids ▸ closed_receipts conserved done⟩

namespace Example

/-- Caller receives two distinct owners, moves the destination into local 1,
    calls through that local, then explicitly finishes both resources. -/
def axpy (n : Nat) (factor : UInt32) : Code :=
  let a : Call.Args 1 1 := ⟨⟨1, 0, n⟩, fun _ => ⟨2, 0, n⟩, fun _ => factor⟩
  .resource (.move 0 1) (.loop a Kernel.axpy
    (.resource (.finish 1) (.resource (.finish 2) .ret)))

private def entry : Machine := ((({} : Machine).enter (some .auto)).enter none).enter (some .auto)

theorem axpy_accepted (n : Nat) (factor : UInt32) :
    check [some n, none, some n] (axpy n factor) = true := by
  simp [axpy, check, checkTo, checkOp, Call.admits, Call.Window.fits, Call.Window.span, Memory.Span.disjoint]

-- Final receipts and actual in-place words from an independently simulated move + call.
example :
    (run entry (fun addr => UInt32.ofNat (10 * addr.1 + addr.2)) (axpy 4 3)).map
      (fun (m, h) => (m.receipts.map Receipt.id, h (1, 2), h (0, 2))) =
        some ([0, 1], 18, 2) := rfl

-- Losing the source name on move is significant even when the raw bytes still exist.
example : check [some 4, none] (.resource (.move 0 1)
    (.loop (⟨⟨0, 0, 4⟩, Fin.elim0, fun _ => 2⟩ : Call.Args 0 2)
      Kernel.affine (.resource (.finish 1) .ret))) = false := rfl

-- A basic block cannot claim two overlapping windows in one slot for an AXPY call.
example : check [some 4] (.loop (⟨⟨0, 1, 3⟩, fun _ => ⟨0, 0, 3⟩, fun _ => 1⟩ : Call.Args 1 1)
    Kernel.axpy (.resource (.finish 0) .ret)) = false := rfl

end Example

end Colang.Client
