import Colang.SystemPrimitive
import Colang.SystemHistory

/-!
The concrete instance of the common source language. A type lists occupied words,
owned arrays, and vacant slots. The raw machine carries actual UInt64 arrays,
allocation identities and release receipts. Scope cleanup is an explicit primitive
that can be installed on either exit. Shared state is empty for this library.
-/
namespace Colang.System

theorem laws : Language.Laws rules runtime model where
  widen := by
    intro d s t x g fit rep
    have eq : s = t := by simpa [rules] using fit
    exact eq ▸ rep
  refl _ _ := trivial
  stable _ h := h
  descend _ _ := ⟨trivial, trivial⟩
  left _ _ := ⟨trivial, trivial⟩
  right _ _ := ⟨trivial, trivial⟩
  primitive := by
    intro op t outs d x g e checked rep _
    obtain ⟨b, y, u, raw, branch, good⟩ := primitive_sound rep op e checked
    exact .inr ⟨b, y, (), u, by simp [runtime, raw], branch, good, trivial, trivial⟩
  partition := @Rep.partition
  recombine := @Rep.recombine

/-- At a fork or a suspended call the two territories share no allocator. This
separates all cells of every old or future allocation in those banks. -/
theorem sibling_banks_disjoint {d l r} {k : Cut} (family : Family k d l r) :
    ∀ b ∈ l, b ∉ r := by
  have nd := family.1.nodup_iff.mp family.2
  exact fun b hl hr => (List.pairwise_append.mp nd).2.2 b hl b hr rfl

/-- All live workers and suspended frames share the same unique partition. -/
structure Custody (d : List Nat) (rows : State) : Prop where
  names : (banks rows).Perm d
  unique : d.Nodup
  good : ∀ r ∈ rows, Accounted r

private theorem Rep.custody (h : Rep d t x) : Custody d x := ⟨h.bankPerm, h.unique, h.accounted⟩

private theorem Custody.join {k d a b} (family : Family k d a b)
    (ha : Custody a xs) (hb : Custody b ys) : Custody d (xs ++ ys) :=
  ⟨by simpa [banks] using (ha.names.append hb.names).trans family.1.symm,
   family.2, fun r hr => (List.mem_append.mp hr).elim (ha.good r) (hb.good r)⟩

theorem typed_custody (typed : Language.Typed rules model p d g exits machine) :
    Custody d (allRows machine) := by
  induction typed with
  | active _ _ rep => exact Rep.custody rep
  | returned rep => exact Rep.custody rep
  | weaken _ _ ih => exact ih
  | calling _ family frame _ _ ih => exact Custody.join (k := 0) family ih (Rep.custody frame)
  | joining _ family _ _ _ ih jh => exact Custody.join (k := 0) family ih jh

structure CellAddress where
  bank : Nat
  epoch : Nat
  offset : Nat

def MayAccess (m : Language.Machine State Cut) (a : CellAddress) : Prop :=
  ∃ row ∈ allRows m, row.bank = a.bank ∧
    ∃ data, row.val = .owner a.epoch data ∧ a.offset < data.size

/-- Every address accessible to any nested worker is disjoint from every address
accessible to the sibling. Only successful in-bounds accesses can name a raw cell. -/
def ForkSafe : Language.Machine State Cut → Prop
  | .active .. | .returned .. => True
  | .calling _ _ _ _ _ c => ForkSafe c
  | .joining _ _ _ _ l r =>
    ForkSafe l ∧ ForkSafe r ∧ ∀ addr, MayAccess l addr → ¬ MayAccess r addr

theorem forkSafe_of_banks (m : Language.Machine State Cut) (h : (banks (allRows m)).Nodup) :
    ForkSafe m := by
  induction m with
  | active | returned => trivial
  | calling _ _ _ _ frame c ih =>
    apply ih
    exact (List.pairwise_append.mp (by simpa [banks, allRows] using h)).1
  | joining _ _ _ _ l r ih jh =>
    have split : (banks (allRows l) ++ banks (allRows r)).Nodup := by simpa [banks, allRows] using h
    obtain ⟨left, right, sep⟩ := List.pairwise_append.mp split
    refine ⟨ih left, jh right, ?_⟩
    rintro a ⟨x, hx, bx, _⟩ ⟨y, hy, bY, _⟩
    exact sep _ (List.mem_map_of_mem (f := Row.bank) hx) _
      (List.mem_map_of_mem (f := Row.bank) hy) (bx.trans bY.symm)

theorem receipts_on_return (rep : Rep d t x) (noOwner : Kind.owner ∉ t) :
    (x.flatMap Row.terminalIds).Perm (born x) ∧ (x.flatMap Row.terminalIds).Nodup := by
  have rows : x.flatMap Row.terminalIds = x.flatMap Row.tracked := by
    apply congrArg List.flatten
    apply List.map_congr_left
    intro r hr
    have hkind : r.val.kind ≠ .owner := fun bad => noOwner (bad ▸ rep.typed ▸
      List.mem_map_of_mem (f := Val.kind ∘ Row.val) hr)
    cases val : r.val <;> simp_all [Val.kind, Row.tracked, Row.terminalIds, Val.liveEpochs]
  rw [rows]
  exact ⟨global_accounted rep.accounted, global_nodup rep.accounted (rep.bankPerm.nodup_iff.mpr rep.unique)⟩

/-- Cancel the stopped machine between atomic steps. Unwind children before their
suspended caller and settle every remaining local owner. This library has no pending
foreign operations. An asynchronous library must retain and reap their obligations. -/
def unwind : Language.Machine State Cut → State
  | .active _ _ x | .returned _ x => x.map Row.kill
  | .calling _ _ _ _ frame child => unwind child ++ frame.map Row.kill
  | .joining _ _ _ _ l r => unwind l ++ unwind r

theorem unwind_rows (m : Language.Machine State Cut) : unwind m = (allRows m).map Row.kill := by
  induction m <;> simp_all [unwind, allRows]

/-- Closed entry for a checked source program. For *every* finite turn sequence,
raw execution succeeds, every acquired identity has exactly one live owner or
receipt, concurrent workers cannot access the same cell, and the returned
state matches the declared success or failure contract. A closed output with
no owner slots has exactly one release receipt per acquired allocation. -/
theorem checked_program {p : Language.Program Ctx Op Cut} (verified : Language.check rules p = true)
    {f : Nat} {proc : Language.Proc Ctx Op Cut} (found : p[f]? = some proc) (n : Nat)
    (entry : proc.entry = List.replicate n .vacant) (schedule : List (Language.Turn Bool)) :
    let allocated := history (Language.erase p) (.active f 0 (initial n)) schedule
    ∃ m, Language.run runtime (Language.erase p) (.active f 0 (initial n)) () schedule = some (m, ()) ∧
      ((allRows m).flatMap Row.tracked).Perm allocated ∧
      ((allRows m).flatMap Row.tracked).Nodup ∧ ForkSafe m ∧
      ((unwind m).flatMap Row.terminalIds).Perm allocated ∧ ((unwind m).flatMap Row.terminalIds).Nodup ∧
      ∀ b x, m.result? = some (b,x) →
        Rep (List.range n) (Language.pick proc.exits b) x ∧
        (Kind.owner ∉ Language.pick proc.exits b →
          (x.flatMap Row.terminalIds).Perm allocated ∧ (x.flatMap Row.terminalIds).Nodup) := by
  have start : model.rep (List.range n) proc.entry (initial n) () := entry ▸ initial_rep n
  obtain ⟨m, g, ran, typed, _, finished⟩ := Language.checked_run laws verified found start trivial schedule
  cases g
  have custody := typed_custody typed
  have nd := custody.names.nodup_iff.mpr custody.unique
  have actual := initial_history ran
  obtain ⟨cancelled, once⟩ := cleanup_global custody.good nd
  refine ⟨m, ran, (global_accounted custody.good).trans actual, global_nodup custody.good nd,
    forkSafe_of_banks m nd, by simpa [unwind_rows] using cancelled.trans actual,
    by simpa [unwind_rows] using once, ?_⟩
  intro b x done
  have rep := finished b x done
  refine ⟨rep, fun closed => ?_⟩
  have same : allRows m = x := by cases m <;> simp_all [Language.Machine.result?, allRows]
  obtain ⟨receipts, unique⟩ := receipts_on_return rep closed
  exact ⟨receipts.trans (same ▸ actual), unique⟩

end Colang.System
