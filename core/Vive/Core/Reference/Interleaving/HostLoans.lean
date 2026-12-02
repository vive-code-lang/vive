-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.HostControl

namespace Vive.Core.Reference.Interleaving.Hosted
open FrameOccupancy

/-- Keep the leaf's actual publication as well as its typed postcondition.
    The staged result cannot rebind a retained input descriptor. -/
def Supply (p : Checked) : Provider.Supply := fun d args ok out =>
  Composition.Supply p.records d args ok out ∧ ∃ staged, out = Provider.commit d args staged ok

abbrev Path (p : Checked) (policy : RunPolicy) := Provider.History p policy (Supply p)
abbrev Current (p : Checked) (policy : RunPolicy) (q : CheckedProc) (args : Slots) :=
  Provider.Current p policy (Supply p) q (entrySlots q args)

theorem Path.typed (path : Path p policy f initial pc slots) :
    Provider.History p policy (Composition.Supply p.records) f initial pc slots := by
  induction path with
  | entry => exact .entry
  | jump _ site prior => exact .jump prior site
  | op _ site ran prior => exact .op prior site ran
  | scheduled _ site observed prior => exact .scheduled prior site observed
  | denied _ site refused prior => exact .denied prior site refused
  | windowRefused _ site refused prior => exact .windowRefused prior site refused
  | call _ site take name _ exit prior child => exact .call prior site take name child exit
  | native _ site take name leaf reply prior => exact .native prior site take name leaf reply.1

theorem Current.typed (current : Current p policy q args f ks) :
    Provider.Current p policy (Composition.Supply p.records) q (entrySlots q args) f ks := by
  have parked {child s ks} (stack : Provider.SavedPath p policy (Supply p) q (entrySlots q args) child s ks) :
      Provider.SavedPath p policy (Composition.Supply p.records) q (entrySlots q args) child s ks := by
    induction stack with
    | root => exact .root
    | push _ path site take resolved plain outer =>
      exact .push outer (Path.typed path) site take resolved plain
  obtain ⟨_,stack,path⟩ := current
  exact ⟨_,parked stack,Path.typed path⟩

/-- Check only the reachable declarations. A repeated argument may
    supply several windows, each of which must restore its parent. -/
def views (p : Checked) (names : List String) : Bool :=
  names.all fun name => (p.findProc? name).any fun q =>
    q.code.all (Schedule.stable p q) && (q.decl.nativeLeaf.isNone || q.decl.args.all fun s =>
      !s.live || !s.ty.isMemoryView || (q.decl.liveOnExit true s && q.decl.liveOnExit false s))

private theorem site_kept {q : CheckedProc} {pc : Nat}
    (known : views p names) (here : Registered p names q)
    (held : Schedule.descriptor q i) (site : q.code[pc]? = some ins) :
    Schedule.preserves p i ins := by
  obtain ⟨name,member,resolved⟩ := here
  have proof := List.all_eq_true.mp known name member
  simp only [resolved,Option.any_some,Bool.and_eq_true] at proof
  obtain ⟨bound,rfl⟩ := Array.getElem?_eq_some_iff.mp site
  exact Schedule.preserved (Array.all_eq_true.mp proof.1 _ bound) held

private theorem at_native (known : views p names) (here : Registered p names q)
    (leaf : q.decl.nativeLeaf = some provider)
    (reply : Supply p q.decl args ok out) (retained : Schedule.descriptor q j) :
    j < out.size ∧ out[j]! = args[j]! := by
  obtain ⟨name,member,resolved⟩ := here
  have proof := List.all_eq_true.mp known name member
  simp only [resolved,Option.any_some,Bool.and_eq_true,leaf,Option.isNone_some,Bool.false_or] at proof
  cases slot : q.decl.args[j]? with
  | none => simp [Schedule.descriptor,slot] at retained
  | some s =>
    have bound := (List.getElem?_eq_some_iff.mp slot).1
    obtain ⟨live,view⟩ := (by simpa [Schedule.descriptor,slot] using retained : s.live = true ∧ s.ty.isMemoryView = true)
    have exits := List.all_eq_true.mp proof.2 s (List.mem_of_getElem? slot)
    have onExit : q.decl.liveOnExit ok s = true := by
      simp [live,view] at exits
      cases ok <;> first | exact exits.1 | exact exits.2
    obtain ⟨_,staged,rfl⟩ := reply
    exact ⟨by simpa only [Provider.commit,Array.size_ofFn] using bound,by simp [Provider.commit_at slot,onExit,live]⟩

private theorem rebind {s out : Slots} {i : Nat}
    (enter : prepareCall s xs ws = .ok (some (actual,parents)))
    (passed : ∀ j, (i,j) ∈ xs.zipIdx → j < out.size ∧ out[j]! = actual[j]!) :
    (restoreArgs (moveArgs s xs) xs (restoreParents parents out))[i]? = s[i]? := by
  by_cases used : i ∈ xs
  rotate_left
  · exact Range.call_other _ _ _ _ used
  by_cases bound : i < s.size
  rotate_left
  · rw [Array.getElem?_eq_none (Nat.le_of_not_gt bound),Array.getElem?_eq_none]
    simpa [restoreArgs_size,moveArgs_size] using Nat.le_of_not_gt bound
  rw [Array.getElem?_eq_getElem bound,← getElem!_pos s i bound]
  obtain ⟨j,here⟩ := List.mem_iff_getElem?.mp used
  apply ByteInputs.call_restore (by simpa [moveArgs_size] using bound) ⟨(i,j),List.mem_zipIdx_iff_getElem?.mpr here,rfl⟩
  rintro ⟨i,j⟩ pair rfl
  obtain ⟨inside,same⟩ := passed j pair
  obtain ⟨came,agree⟩ := prepare_projection enter pair
  exact Provider.restored parents out j inside (came.imp_left (fun h => by rw [same,CallInventory.value_eq_join,h]; rfl)) agree

theorem Path.descriptor (path : Path p policy q start pc slots) (safe : Control p names)
    (known : views p names) (here : Registered p names q) (held : Schedule.descriptor q i) :
    slots[i]? = start[i]? := by
  have pass {f : CheckedProc} {i pc : Nat} {name ts xs ws y n child j}
      (loc : Registered p names f) (arg : Schedule.descriptor f i)
      (site : f.code[pc]? = some (.step (.call name ts xs ws) y n)) (pair : (i,j) ∈ xs.zipIdx)
      (found : p.procs.find? (·.decl.name == name) = some child) :
      Registered p names child ∧ Schedule.descriptor child j := by
    have hit : p.findProc? name = some child := Checked.findProc?_eq _ _ ▸ found
    have seen := ((safe.body loc).calls site hit).1
    have forwards := List.all_eq_true.mp (site_kept known loc arg site) (i,j) pair
    exact ⟨⟨name,seen,hit⟩,by simpa [Checked.findProc?_eq,found] using forwards⟩
  induction path generalizing i with
  | entry => rfl
  | jump _ _ prior | denied _ _ _ prior | windowRefused _ _ _ prior => exact prior here held
  | scheduled _ site raw prior =>
    have keeps := site_kept known here held site
    cases raw <;> try exact prior here held
    rw [Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_ne (bne_iff_ne.mp keeps)]
    exact prior here held
  | op _ site raw prior => exact (Schedule.primitive_kept (site_kept known here held site) raw).trans (prior here held)
  | native _ site prep resolved leaf given prior =>
    apply Eq.trans _ (prior here held)
    apply rebind prep
    intro j pair
    obtain ⟨child,kept⟩ := pass here held site pair resolved
    exact at_native known child leaf given kept
  | @call _ _ _ _ _ _ _ _ _ _ actual _ callee _ ret _ _ site prep resolved history _ prior inner =>
    apply Eq.trans _ (prior here held)
    apply rebind prep
    intro j pair
    obtain ⟨child,kept⟩ := pass here held site pair resolved
    have bound := (List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp pair)).1
    have inside : j < actual.size := by rwa [prepare_size prep]
    have seen := inner child kept
    rw [entrySlots,Array.getElem?_append_left inside] at seen
    exact ⟨by rw [Provider.History.frame_size history]; simp [entrySlots]; omega,
      by simp only [CallInventory.value_eq_join,seen]⟩

end Vive.Core.Reference.Interleaving.Hosted
