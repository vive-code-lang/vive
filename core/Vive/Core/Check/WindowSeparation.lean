-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.CallAccess

namespace Vive.Core.WindowSeparation

/-- A set of nonempty byte windows has two ways to end before the next
    start. Every end must fit a literal start, or every member must be the
    zero-based prefix ending at the same symbolic start. -/
private structure Ends where
  literal : Option Nat
  symbol : Option Nat

private def Ends.ofWindow : Option CallWindow → Ends
  | none => ⟨none,none⟩
  | some w => match w.start,w.count with
    | .lit i,.lit n => ⟨some (i.toNat+n.toNat),none⟩
    | .lit i,.reg k => ⟨none,if i == 0 then some k else none⟩
    | _,_ => ⟨none,none⟩

private def Ends.join (x y : Ends) : Ends :=
  ⟨x.literal.bind (fun l => y.literal.map (max l)), if x.symbol == y.symbol then x.symbol else none⟩

private def Ends.before (x : Ends) : Option CallWindow → Bool
  | none => false
  | some w => match w.start with
    | .lit k => x.literal.any (· ≤ k.toNat)
    | .reg k => x.symbol == some k

private theorem Ends.join_before {x y : Ends} (ok : (x.join y).before window = true) :
    x.before window = true ∧ y.before window = true := by
  cases window with
  | none => cases ok
  | some w =>
    cases h : w.start with
    | lit k =>
      cases l : x.literal <;> cases r : y.literal <;> simp_all [join,before,h] <;> omega
    | reg k =>
      by_cases same : x.symbol = y.symbol <;> simp_all [join,before,h]

private theorem Ends.sound {a b : Option CallWindow} (ok : (ofWindow a).before b = true) :
    windowsApart a b = true := by
  cases a with
  | none => cases b with
    | none => cases ok
    | some b => cases k : b.start <;> simp [ofWindow,before,k] at ok
  | some a =>
    cases b with
    | none => cases ok
    | some b =>
      cases i : a.start <;> cases n : a.count <;> cases j : b.start <;>
        simp_all [ofWindow,before,windowsApart,windowBefore] <;> split at * <;> simp_all

private def emptyWindow (w : Option CallWindow) := w.any (fun p => p.count == .lit 0)

private abbrev WindowEnds := Option Ends

private def addEnd (xs : WindowEnds) (w : Option CallWindow) : WindowEnds :=
  if emptyWindow w then xs else
    let v := Ends.ofWindow w
    some (xs.elim v (·.join v))

private def fits (xs : WindowEnds) (w : Option CallWindow) := emptyWindow w || xs.all (·.before w)

private theorem add_fits {x : WindowEnds} {a b : Option CallWindow}
    (accepted : fits (addEnd x a) b = true) :
    fits x b = true ∧ windowsApart a b = true := by
  have empty_left {l r : Option CallWindow} (h : emptyWindow l) : windowsApart l r = true := by
    cases l <;> cases r <;> simp_all [emptyWindow, windowsApart]
  have empty_right {l r : Option CallWindow} (h : emptyWindow r) : windowsApart l r = true := by
    cases l <;> cases r <;> simp_all [emptyWindow, windowsApart]
  by_cases e : emptyWindow b
  · exact ⟨by simp [fits,e],empty_right e⟩
  by_cases f : emptyWindow a
  · exact ⟨by simpa [addEnd,f] using accepted,empty_left f⟩
  cases x with
  | none =>
    exact ⟨by simp [fits], Ends.sound (by simpa [fits,addEnd,e,f] using accepted)⟩
  | some x =>
    obtain ⟨left,right⟩ := Ends.join_before (show (x.join (Ends.ofWindow a)).before b = true by
      simpa [fits,addEnd,e,f] using accepted)
    exact ⟨by simp [fits,left], Ends.sound right⟩

private inductive WindowGroup where
  | empty | scalars | unique
  | views (all exclusive : WindowEnds)

private def WindowGroup.accept : WindowGroup → WindowActual → Bool
  | .empty,_ => true
  | .scalars,a => a.formal.isScalar
  | .unique,_ => false
  | .views all exclusive,a =>
    a.formal.isByteView && fits (if a.formal.byteCarrier == .bytes then exclusive else all) a.window

private def WindowGroup.add : WindowGroup → WindowActual → WindowGroup
  | .empty,a =>
    if a.formal.isScalar then .scalars else if a.formal.isByteView then
      .views (addEnd none a.window) (if a.formal.byteCarrier == .bytes then none else addEnd none a.window)
    else .unique
  | .views all exclusive,a =>
    .views (addEnd all a.window) (if a.formal.byteCarrier == .bytes then exclusive else addEnd exclusive a.window)
  | other,_ => other

private theorem WindowGroup.accept_add {g : WindowGroup} {a b : WindowActual}
    (old : g.accept a = true) (ok : (g.add a).accept b = true) :
    g.accept b = true ∧ a.compatible b = true := by
  cases g with
  | empty =>
    by_cases scalar : a.formal.isScalar
    · simp [add,accept,scalar] at ok
      simp [accept,WindowActual.compatible,scalar,ok]
    by_cases byte : a.formal.isByteView
    · have allowed : b.formal.isByteView && fits (if b.formal.byteCarrier == .bytes then
          (if a.formal.byteCarrier == .bytes then none else addEnd none a.window) else addEnd none a.window) b.window := by
        simpa [add,accept,scalar,byte] using ok
      obtain ⟨bView,proof⟩ := Bool.and_eq_true_iff.mp allowed
      refine ⟨rfl,?_⟩
      by_cases ra : a.formal.byteCarrier = .bytes <;> by_cases rb : b.formal.byteCarrier = .bytes
      · simp [WindowActual.compatible,ra,rb,byte,bView]
      all_goals
        have apart := (add_fits (x := none) (a := a.window) (b := b.window)
          (by simpa [ra,rb] using proof)).2
        simp [WindowActual.compatible,byte,bView,apart]
    · simp [add,accept,scalar,byte] at ok
  | scalars => simp_all [accept,add,WindowActual.compatible]
  | unique => cases old
  | views all exclusive =>
    by_cases ra : a.formal.byteCarrier = .bytes <;> by_cases rb : b.formal.byteCarrier = .bytes <;>
      simp only [add,accept,beq_iff_eq,ra,rb,ite_true,ite_false,Bool.and_eq_true] at old ok ⊢ <;>
      simp only [WindowActual.compatible,ra,rb,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] <;>
      first | exact ⟨ok,Or.inr ⟨old.1,ok.1,Or.inl ⟨ra,rb⟩⟩⟩ | grind [add_fits]

private abbrev WindowIndex := Std.HashMap Nat WindowGroup
private def sweepConflict (p : WindowIndex) : List WindowActual → Option WindowActual
  | [] => none
  | a :: rest =>
    let group := p.getD a.slot .empty
    if group.accept a then sweepConflict (p.insert a.slot (group.add a)) rest else some a

private theorem sweepConflict_sound {p : WindowIndex} {xs : List WindowActual}
    (ok : sweepConflict p xs = none) :
    xs.Pairwise (fun a b => a.compatible b = true) ∧
    ∀ b ∈ xs, (p.getD b.slot .empty).accept b = true := by
  induction xs generalizing p with
  | nil => simp
  | cons a rest ih =>
    have accepted : (p.getD a.slot .empty).accept a = true := by
      by_cases h : (p.getD a.slot .empty).accept a = true
      · exact h
      · simp [sweepConflict,h] at ok
    have tail : sweepConflict (p.insert a.slot ((p.getD a.slot .empty).add a)) rest = none := by
      simpa [sweepConflict,accepted] using ok
    obtain ⟨pairs,previous⟩ := ih tail
    have step {b} (member : b ∈ rest) :
        (p.getD b.slot .empty).accept b = true ∧ a.compatible b = true := by
      have earlier := previous b member
      by_cases same : a.slot = b.slot
      · simp only [same,Std.HashMap.getD_insert_self] at accepted earlier
        exact WindowGroup.accept_add accepted earlier
      · exact ⟨by simpa [Std.HashMap.getD_insert,same,Ne.symm same] using earlier,
          by simp [WindowActual.compatible,same]⟩
    exact ⟨List.pairwise_cons.mpr ⟨fun b m => (step m).2,pairs⟩,fun b m =>
      (List.mem_cons.mp m).elim (fun eq => eq ▸ accepted) (fun mem => (step mem).1)⟩

private def startOrder (a : WindowActual) : Nat × Nat := match a.window with
  | some w => match w.start with | .lit i => (0,i.toNat) | .reg i => (1,i)
  | none => (2,0)

def conflict (xs : List WindowActual) :=
  sweepConflict {} (xs.mergeSort fun a b => compare (startOrder a) (startOrder b) != .gt)

private theorem compatible_symmetric {a b : WindowActual} (h : a.compatible b = true) :
    b.compatible a = true := by
  cases aw : a.window <;> cases bw : b.window <;>
    simp only [WindowActual.compatible,aw,bw,windowsApart,Bool.or_eq_true,Bool.and_eq_true,
      bne_iff_ne,beq_iff_eq,decide_eq_true_eq] at *
    <;> grind

theorem separated {xs : List WindowActual} (ok : conflict xs = none) :
    xs.Pairwise (fun a b => a.compatible b = true) :=
  (List.mergeSort_perm xs _).pairwise (sweepConflict_sound ok).1 (fun h => compatible_symmetric h)

private structure Boundaries where
  size : Nat := 0
  starts : Std.HashMap Nat Nat := {}
  ends : Std.HashMap Nat Nat := {}
  symbolicStarts : Std.HashMap Nat Nat := {}
  prefixes : Std.HashMap Nat Nat := {}

private def lowerBound (keys : Array Nat) (n : Nat) (upper := false) : Nat := Id.run do
  let mut lo := 0
  let mut hi := keys.size
  while lo < hi do
    let mid := (lo+hi)/2
    let k := keys[mid]!
    if k < n || (upper && k == n) then lo := mid+1 else hi := mid
  return lo

/-- Prefix sums on the compressed, nonnegative literal byte coordinates. -/
private def bump (tree : Std.HashMap Nat Nat) (at_ stop : Nat) : Std.HashMap Nat Nat := Id.run do
  let mut tree := tree
  let mut i := at_+1
  while i ≤ stop do
    tree := tree.alter i fun c => some (c.getD 0 + 1)
    i := i + (i - (i &&& (i-1)))
  return tree

private def total (tree : Std.HashMap Nat Nat) (stop : Nat) : Nat := Id.run do
  let mut i := stop
  let mut count := 0
  while i != 0 do
    count := count + tree.getD i 0
    i := i &&& (i-1)
  return count

private def Boundaries.insert (b : Boundaries) (keys : Array Nat) (a : WindowActual) : Boundaries := Id.run do
  if emptyWindow a.window then return b
  let mut b := {b with size := b.size+1}
  let some w := a.window | return b
  match w.start with
  | .lit k =>
    b := {b with starts := bump b.starts (lowerBound keys k.toNat) keys.size}
    match w.count with
    | .lit n => b := {b with ends := bump b.ends (lowerBound keys (k.toNat+n.toNat)) keys.size}
    | .reg v => if k == 0 then
        b := {b with prefixes := b.prefixes.alter v fun c => some (c.getD 0+1)}
  | .reg k => b := {b with symbolicStarts := b.symbolicStarts.alter k fun c => some (c.getD 0+1)}
  return b

private def Boundaries.disjoint (b : Boundaries) (keys : Array Nat) (a : WindowActual) : Nat := Id.run do
  if emptyWindow a.window then return b.size
  let some w := a.window | return 0
  match w.start with
  | .reg k => return b.prefixes.getD k 0
  | .lit start =>
    let before := total b.ends (lowerBound keys start.toNat true)
    match w.count with
    | .lit count => return before + total b.starts keys.size - total b.starts (lowerBound keys (start.toNat+count.toNat))
    | .reg k => return before + (if start == 0 then b.symbolicStarts.getD k 0 else 0)

private structure Suffix where
  size : Nat := 0
  scalars : Nat := 0
  views : Nat := 0
  all : Boundaries := {}
  exclusive : Boundaries := {}

private def Suffix.conflicts (s : Suffix) (a : WindowActual) (keys : Array Nat) :=
  if a.formal.isScalar then s.size != s.scalars
  else if a.formal.isByteView then
    let others := if a.formal.byteCarrier == .bytes then s.exclusive else s.all
    s.size != s.views || others.disjoint keys a != others.size
  else s.size != 0

private def Suffix.insert (s : Suffix) (a : WindowActual) (keys : Array Nat) : Suffix :=
  let s := {s with size := s.size+1}
  if a.formal.isScalar then {s with scalars := s.scalars+1}
  else if a.formal.isByteView then {s with
    views := s.views+1
    all := s.all.insert keys a
    exclusive := if a.formal.byteCarrier == .bytes then s.exclusive else s.exclusive.insert keys a}
  else s

/-- The original diagnostic singles out the first conflicting pair in
    source order. Count its ordered witnesses in the suffix, then inspect
    only that one source row to recover its first later operand. -/
def firstConflict (xs : List WindowActual) : Option (WindowActual × WindowActual) := Id.run do
  let keys := (xs.foldl (fun (keys : Std.HashSet Nat) a => match a.window with
    | some w => match w.start,w.count with
      | .lit k,.lit n => (keys.insert k.toNat).insert (k.toNat+n.toNat)
      | .lit k,_ => keys.insert k.toNat
      | _,_ => keys
    | none => keys) {}).toList.toArray.qsort (· < ·)
  let mut homes : Std.HashMap Nat Suffix := {}
  let mut first := none
  let mut tail := []
  for a in xs.reverse do
    let suffix := homes.getD a.slot {}
    if suffix.conflicts a keys then first := some (a,tail)
    homes := homes.insert a.slot (suffix.insert a keys)
    tail := a :: tail
  return first.bind fun (a,rest) => (rest.find? fun b => !a.compatible b).map (a,·)

end Vive.Core.WindowSeparation
