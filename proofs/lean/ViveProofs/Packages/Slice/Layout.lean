-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Plans

/-! VC-017/019. Replay the placement table of a complete link while
    selecting only the symbols whose native recipes a client requests. -/
namespace ViveProofs.Packages.Slice
open Vive.Core Vive.Compiler.Package

variable {l : Placement} {p : Checked} {es : List Export} {trusted : List String} {s : Selection}
  {summaries : Layout.Summaries} {objects : Layout.Links} {archive : Layout.Names} {closed : Bool}

def keep (names : List String) (n : String) := (Std.HashSet.ofList names).contains n

def trim (l : Placement) (names : List String) :=
  {l with entries := l.entries.filter (keep names), mask := some (Std.HashSet.ofList names)}

private theorem full_entries (h : Layout.Derived l p es trusted summaries objects archive closed none) :
    l.entries = Layout.initial l.workers l.convention es objects closed none := by
  rw [h.entries,h.mask]
  apply List.filter_eq_self.mpr
  exact fun _ _ => rfl

private theorem convention (base : Convention.prepare w flags standalone nodes objects none headers = .ok c)
    (banks : s.bankRoots = c.bankRoots) : Convention.prepare w flags standalone nodes objects (some s) headers = .ok c := by
  have h := BankRoots.prepared base
  change Except.ok (Convention.mk flags standalone s.bankRoots (.ofList s.bankRoots) headers) = _
  rw [banks,←h.flags,←h.host,←h.table,←BankRoots.headers_eq base]

theorem boundaries (h : Layout.Derived l p es trusted summaries objects archive closed none) :
    l.entries.filter l.workers.byName.contains = l.entries := by
  apply List.filter_eq_self.mpr
  intro n mem
  obtain ⟨⟨q,found,_⟩,_⟩ := h.selected.mp mem
  simp [Std.HashMap.contains_eq_isSome_getElem?,found]

def copySet (l : Placement) (boundaries : Std.HashSet String) :=
  Thunk.mk fun _ => boundaries.filter fun n => (l.prices.getD n none).isSome && !l.convention.banked n

def remask (l : Placement) (s : Selection) :=
  let bs := s.boundaries.filter l.workers.byName.contains
  let boundaries := Std.HashSet.ofList bs
  {l with boundaries, localCopies := copySet l boundaries
          entries := bs.filter (keep s.selected), mask := some (Std.HashSet.ofList s.selected)}

def Equivalent (xs ys : List α) := ∀ n, n ∈ xs ↔ n ∈ ys

theorem active (h : Layout.Derived l p es trusted summaries objects archive closed none) (order : Equivalent xs l.entries) :
    xs.filter l.workers.byName.contains = xs := by
  have all := List.filter_eq_self.mp (boundaries h)
  exact List.filter_eq_self.mpr fun n hit => all _ ((order _).mp hit)

theorem place (base : Placement.prepare p es trusted summaries objects archive closed none separate shareRows = .ok l)
    (roots : s.roots = es.map (·.name)) (banks : s.bankRoots = l.convention.bankRoots)
    (single : s.singleUses = l.singleUses.names) :
    Placement.prepare p es trusted summaries objects archive closed (some s) separate shareRows = .ok (remask l s) := by
  obtain ⟨w,original,more⟩ := Result.bind_ok base
  obtain ⟨_,ok,more⟩ := Result.bind_ok more
  obtain ⟨_,faults,more⟩ := Result.bind_ok more
  obtain ⟨_,grants,more⟩ := Result.bind_ok more
  obtain ⟨_,concurrent,more⟩ := Result.bind_ok more
  obtain ⟨_,isolated,more⟩ := Result.bind_ok more
  obtain ⟨c,prev,more⟩ := Result.bind_ok more
  obtain ⟨_,writes,done⟩ := Result.bind_ok more
  have first : Workers.prepare p (rootsFor (some s) es) trusted archive = .ok w := by
    change Workers.prepare p s.roots _ _ = _
    rw [roots]; exact original
  have hosts := Layout.change_mask original ok (Selection.mask (some s))
  cases done
  have same := convention prev banks
  unfold Placement.prepare
  simp only [first,bind,Except.bind,hosts,faults,grants,concurrent,isolated,same,writes,single]
  rfl

theorem prepare (base : Placement.prepare p es trusted summaries objects archive closed none separate shareRows = .ok l)
    (roots : s.roots = es.map (·.name)) (banks : s.bankRoots = l.convention.bankRoots)
    (single : s.singleUses = l.singleUses.names) (order : s.boundaries = l.entries) :
    Placement.prepare p es trusted summaries objects archive closed (some s) separate shareRows = .ok (trim l s.selected) := by
  have h := Layout.derived base
  have sep : l.boundaries = .ofList l.entries := by rw [full_entries h]; exact h.boundaries
  have local_ : copySet l l.boundaries = l.localCopies := Thunk.ext h.localCopies.symm
  simp only [place base roots banks single,remask,order,boundaries h,←sep,local_]
  rfl

theorem worker (l : Placement) : buildWorker (trim l names) o = buildWorker l o := rfl

theorem host (l : Placement) : buildHost (trim l names) o = buildHost l o := rfl

theorem hosts (l : Placement) (all : l.mask = none) :
    (trim l names).hosts es = (l.hosts es).filter (fun e => keep names e.symbol) := by
  unfold Placement.hosts
  simp [trim,all,keep,wanted,List.filter_filter,Bool.and_comm]

end ViveProofs.Packages.Slice
