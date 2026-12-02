-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Hosted
import Vive.Core.Reference.FrameOccupancy.Backing

namespace Vive.Core.Reference.Interleaving.Hosted
open Scheduler (Activation Task World)

def editable (d : Proc) (i : Nat) := d.slots[i]?.any (·.ty == .mutbytes)

def retires (f : CheckedProc) := f.code.toList.filterMap fun
  | .step (.returnOctets i ..) .. => some i
  | _ => none

private def protectedSlots (q : CheckedProc) :=
  (List.range q.decl.slots.length).filter (editable q.decl) ++ retires q

def Delegates (parent : Proc) (child : CheckedProc) (xs : List Nat) :=
  ∀ pos ∈ xs.zipIdx, editable child.decl pos.2 = true → editable parent pos.1 = true

instance (d f xs) : Decidable (Delegates d f xs) := by unfold Delegates; infer_instance

/-- A store needs a mutable descriptor. Publishing an exclusive
    subwindow or passing one on cannot upgrade a read-only source. -/
def grants (p : Checked) (q : CheckedProc) : Op → Bool
  | .object _ => false
  | .byteStore dst .. => editable q.decl dst
  | .call name _ xs _ => (p.findProc? name).any (fun child => decide (Delegates q.decl child xs))
  | .openWindow w => !editable q.decl w.dst || editable q.decl w.source
  | .lendOctets dst src => !editable q.decl dst || q.decl.slots[src]?.any (·.ty == .buf .octet)
  | .returnOctets src dst edit => !edit || (editable q.decl src && q.decl.slots[dst]?.any (·.ty == .buf .octet))
  | _ => true

/-- Only issuing a fresh octet loan can create a descriptor that this
    frame may retire. A forwarded view has to come back unchanged. -/
def accepts (p : Checked) (d : Proc) (temporary : List Nat) (i : Nat) : Instr → Bool
  | .step (.lendOctets ..) .. | .step (.endLoans ..) .. => true
  | .step (.openWindow w) .. => w.dst != i || !temporary.contains i
  | ins => Schedule.preserves p d i ins

def rights (p : Checked) (q : CheckedProc) :=
  let temporary := retires q
  let tracked := protectedSlots q
  temporary.all (q.decl.args.length ≤ ·) &&
    tracked.all (fun i => i < q.decl.args.length || q.decl.slots[i]?.any (·.byteSource.isNone)) &&
    q.code.all (fun ins => (match ins with | .step op .. => grants p q op | _ => true) &&
      tracked.all fun i => accepts p q.decl temporary i ins)

/-- This extra certificate is independent of the frame and resource
    balance checks. It covers all callers, including parallel operands. -/
def permissions (p : Checked) (names : List String) :=
  views p names && names.all fun name => (p.findProc? name).any (rights p)

theorem has_rights (ok : permissions p names) (member : Registered p names q) : rights p q := by
  obtain ⟨name,whereAt,seen⟩ := member
  simpa only [seen,Option.any_some] using List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 name whereAt

def tracked (q : CheckedProc) (i : Nat) := editable q.decl i || (retires q).contains i

theorem listed (h : tracked q i) : i ∈ protectedSlots q := by
  rcases Bool.or_eq_true_iff.mp h with edit|later
  · have bound : i < q.decl.slots.length := by
      by_cases h : i < q.decl.slots.length
      · exact h
      · simp [editable,List.getElem?_eq_none (Nat.le_of_not_gt h)] at edit
    exact List.mem_append.mpr (.inl (List.mem_filter.mpr ⟨List.mem_range.mpr bound,edit⟩))
  · exact List.mem_append.mpr (.inr (List.contains_iff_mem.mp later))

theorem allowed {pc : Nat} (ok : rights p q) (site : q.code[pc]? = some (.step op y n)) :
    grants p q op = true ∧ ∀ i, tracked q i → accepts p q.decl (retires q) i (.step op y n) := by
  obtain ⟨bound,eq⟩ := Array.getElem?_eq_some_iff.mp site
  have proof := Array.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 pc bound
  rw [eq] at proof
  obtain ⟨grant,all⟩ := Bool.and_eq_true_iff.mp proof
  exact ⟨grant,fun _ h => List.all_eq_true.mp all _ (listed h)⟩

/-- Follow one original backing region. Other byte regions can be
    allocated and retired by nested workers while this one stays valid. -/
structure Watch where
  view : ByteView
  writable : Nat → Prop

def Watch.permits (k : Watch) (v : ByteView) := ∀ pos, covers v k.view.region pos → k.writable pos

def Watch.keeps (k : Watch) (q : CheckedProc) (s : Slots) := ∀ (j : Nat) v, s[j]! = some (.byteView v) →
  (editable q.decl j → k.permits v) ∧ (j ∈ retires q → v.region ≠ k.view.region)

def Watch.guards (k : Watch) (m n : Memory) :=
  valid n k.view ∧ ∀ pos, ¬k.writable pos → n.regions[k.view.region]!.data[pos]? = m.regions[k.view.region]!.data[pos]?

theorem Watch.refl {k : Watch} (h : valid m k.view) : k.guards m m := ⟨h,fun _ _ => rfl⟩

theorem Watch.trans {k : Watch} (first : k.guards m n) (later : k.guards n v) : k.guards m v :=
  ⟨later.1,fun pos h => (later.2 pos h).trans (first.2 pos h)⟩

def SameSlots (q : CheckedProc) (input out : Slots) := ∀ (i : Nat), Schedule.descriptor q i → out[i]? = input[i]?

theorem SameSlots.refl : SameSlots q s s := fun _ _ => rfl
theorem SameSlots.trans (before : SameSlots q s t) (after : SameSlots q t u) : SameSlots q s u :=
  fun i h => (after i h).trans (before i h)

def Stable (q : CheckedProc) (input out : Slots) :=
  ∀ (i : Nat), tracked q i || Schedule.descriptor q i → out[i]? = input[i]?

theorem Stable.descriptors (same : Stable q s t) : SameSlots q s t :=
  fun i h => same i (by simp [h])

theorem Stable.keeps {k : Watch} (same : Stable q s t) (before : k.keeps q s) : k.keeps q t := by
  intro j v seen
  by_cases important : tracked q j
  · have receipt := same j (by simp [important])
    rw [CallInventory.value_eq_join,receipt,← CallInventory.value_eq_join] at seen
    exact before j v seen
  · simp [tracked,List.contains_iff_mem] at important
    simp [important.1,important.2]

def offers (q : CheckedProc) (s : Slots) (r pos : Nat) :=
  ∃ (i : Nat) (v : ByteView), editable q.decl i ∧ s[i]! = some (.byteView v) ∧ covers v r pos

theorem Watch.entry {k : Watch} (ok : rights p q) (len : input.size = q.decl.args.length)
    (allowed : ∀ pos, offers q input k.view.region pos → k.writable pos) :
    k.keeps q (entrySlots q input) := by
  intro i v actual
  obtain ⟨all,_⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨late,initial⟩ := Bool.and_eq_true_iff.mp all
  by_cases formal : i < input.size
  · rw [CallInventory.value_eq_join,entrySlots,Array.getElem?_append_left formal,← CallInventory.value_eq_join] at actual
    refine ⟨fun grant pos inside => allowed pos ⟨i,v,grant,actual,inside⟩,fun retired => ?_⟩
    have low := of_decide_eq_true (List.all_eq_true.mp late i retired)
    omega
  by_cases tracked : tracked q i
  · have known := List.all_eq_true.mp initial i (listed tracked)
    have outside : ¬i < q.decl.args.length := by omega
    simp only [decide_eq_false outside,Bool.false_or,Proc.slots,List.getElem?_append,if_neg outside] at known
    rw [CallInventory.value_eq_join] at actual
    simp only [entrySlots,Array.getElem?_append,if_neg formal,Array.getElem?_map,List.getElem?_toArray] at actual
    rw [len] at actual
    cases slot : q.decl.locals[i-q.decl.args.length]? <;> simp [slot] at actual known
    rename_i localSlot
    change (localSlot.byteSource.bind (initialView input)).map Value.byteView = _ at actual
    simp [known] at actual
  · simp only [Hosted.tracked,Bool.or_eq_true,List.contains_iff_mem,not_or] at tracked
    exact ⟨fun h => (tracked.1 h).elim,fun h => (tracked.2 h).elim⟩

theorem Watch.delegated {k : Watch} (before : k.keeps parent slots)
    (via : Delegates parent.decl child xs) (prepared : prepareCall slots xs ws = .ok (some (actual,parents))) :
    ∀ pos, offers child actual k.view.region pos → k.writable pos := by
  rintro pos ⟨i,v,editable,read,address⟩
  rw [CallInventory.value_eq_join] at read
  have found := occupiedCells.full read
  have room : i < xs.length := (prepare_size prepared) ▸ (Array.getElem?_eq_some_iff.mp found).1
  have param := getElem?_pos xs i room
  obtain ⟨outer,value,region,lo,hi⟩ := prepare_byte_view prepared param found
  exact (before _ _ value).1 (via (xs[i],i) (List.mem_zipIdx_iff_getElem?.mpr param) editable) pos
    (by unfold covers at *; omega)

theorem callRights {pc : Nat} (ok : permissions p names) (here : Registered p names f)
    (site : f.code[pc]? = some (.step (.call name ts xs ws) y n))
    (target : Machine.findProc p name = .ok child) :
    Delegates f.decl child xs ∧ ∀ pair ∈ xs.zipIdx,
      tracked f pair.1 || Schedule.descriptor f pair.1 → Schedule.descriptor child pair.2 := by
  obtain ⟨grant,keeps⟩ := allowed (has_rights ok here) site
  constructor
  · simpa only [grants,found target,Option.any_some,decide_eq_true_eq] using grant
  rintro ⟨i,j⟩ pair need
  have known : Schedule.preserves p f.decl i (.step (.call name ts xs ws) y n) := by
    rcases Bool.or_eq_true_iff.mp need with state|formal
    · exact keeps i state
    · exact site_kept (Bool.and_eq_true_iff.mp ok).1 here formal site
  have forwards := List.all_eq_true.mp known (i,j) pair
  simpa [Checked.findProc?_eq,procedure target] using forwards

theorem stableCall {pc : Nat} (ok : permissions p names) (here : Registered p names f)
    (site : f.code[pc]? = some (.step (.call name ts xs ws) y n)) (target : Machine.findProc p name = .ok child)
    (prepared : prepareCall s xs ws = .ok (some (actual,parents))) (same : SameSlots child actual out) :
    Stable f s (restoreArgs (moveArgs s xs) xs (restoreParents parents out)) := by
  intro i known
  apply rebind prepared
  intro j paired
  have held := (callRights ok here site target).2 (i,j) paired known
  have seen := same j held
  have bound := (List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp paired)).1
  have inside : j < actual.size := by rwa [prepare_size prepared]
  rw [getElem?_pos actual j inside] at seen
  exact ⟨(Array.getElem?_eq_some_iff.mp seen).1,by simp [CallInventory.value_eq_join,seen,inside]⟩

def access (c : Certificate source p name) : Except Failure (PLift (permissions p c.frame.names)) := do
  if ok : permissions p c.frame.names then return ⟨ok⟩
  for name in c.frame.names do
    let some q := p.findProc? name | throw ⟨name,none,"missing body"⟩
    if views p [name] && rights p q then continue
    let temporary := retires q
    let held := protectedSlots q
    for pc in [:q.code.size] do
      let ins := q.code[pc]!
      if let .step op .. := ins then
        if !grants p q op then
          let why := match op with
            | .call child .. => s!"callee '{child}' would acquire mutable bytes from an unproved origin"
            | .object .. => "typed object effects are outside the byte-region proof"
            | _ => "byte operation lacks a mutable view or an owning octet buffer"
          throw ⟨name,some pc,why⟩
      if !Schedule.stable p q ins then throw ⟨name,some pc,"incoming descriptor is not preserved"⟩
      if let some i := held.find? (fun i => !accepts p q.decl temporary i ins) then
        throw ⟨name,some pc,s!"unknown origin for byte view '{q.decl.slots[i]!.name}'"⟩
    throw ⟨name,none,"a byte local has an unproved origin or a provider changes a view"⟩
  throw ⟨name,none,"missing byte permissions"⟩

end Vive.Core.Reference.Interleaving.Hosted
