-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.HostControl
import Vive.Core.Reference.Provider.ABI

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
    q.code.all (Schedule.stable p q) && Schedule.publishes q

theorem site_kept {q : CheckedProc} {pc : Nat}
    (known : views p names) (here : Registered p names q)
    (held : Schedule.descriptor q i) (site : q.code[pc]? = some ins) :
    Schedule.preserves p q.decl i ins := by
  obtain ⟨name,member,resolved⟩ := here
  have proof := List.all_eq_true.mp known name member
  simp only [resolved,Option.any_some,Bool.and_eq_true] at proof
  obtain ⟨bound,rfl⟩ := Array.getElem?_eq_some_iff.mp site
  exact Schedule.preserved (Array.all_eq_true.mp proof.1 _ bound) held

/-- Native publication keeps each incoming descriptor on either exit. -/
theorem publishedDescriptor (known : Schedule.publishes q) (leaf : q.decl.nativeLeaf = some provider)
    (retained : Schedule.descriptor q j) (committed : out = Provider.commit q.decl args staged tag) :
    j < out.size ∧ out[j]! = args[j]! := by
  simp only [Schedule.publishes,leaf,Option.isNone_some,Bool.false_or] at known
  cases slot : q.decl.args[j]? with
  | none => simp [Schedule.descriptor,slot] at retained
  | some s =>
    have bound := (List.getElem?_eq_some_iff.mp slot).1
    simp only [Schedule.descriptor,slot,Option.any_some] at retained
    have exits := List.all_eq_true.mp known s (List.mem_of_getElem? slot)
    simp [retained] at exits
    have live := (Bool.and_eq_true_iff.mp retained).1
    have exit : q.decl.liveOnExit tag s := by cases tag <;> first | exact exits.1 | exact exits.2
    subst out
    exact ⟨by simpa only [Provider.commit,Array.size_ofFn] using bound,by simp [Provider.commit_at slot,exit,live]⟩

theorem at_native (known : views p names) (here : Registered p names q)
    (leaf : q.decl.nativeLeaf = some provider)
    (reply : Supply p q.decl args ok out) (retained : Schedule.descriptor q j) :
    j < out.size ∧ out[j]! = args[j]! := by
  obtain ⟨name,member,resolved⟩ := here
  have proof := List.all_eq_true.mp known name member
  simp only [resolved,Option.any_some,Bool.and_eq_true] at proof
  obtain ⟨_,_,committed⟩ := reply
  exact publishedDescriptor proof.2 leaf retained committed

theorem rebind {s out : Slots} {i : Nat}
    (enter : prepareCall s xs ws = .ok (some (actual,parents)))
    (passed : ∀ j, (i,j) ∈ xs.zipIdx → j < out.size ∧ out[j]! = actual[j]!) :
    (restoreArgs (moveArgs s xs) xs (restoreParents parents out))[i]? = s[i]? := by
  apply Range.restore_preserves_slot
  intro j pair
  obtain ⟨inside,same⟩ := passed j pair
  exact restore_retained enter (List.mem_zipIdx_iff_getElem?.mp pair) inside (fun _ => same)

theorem Path.keeps (path : Path p policy q start pc slots) (safe : Control p names mode)
    (known : views p names) (here : Registered p names q)
    (held : ∀ {pc : Nat} {ins}, q.code[pc]? = some ins → Schedule.preserves p q.decl i ins) :
    slots[i]? = start[i]? := by
  have pass {f : CheckedProc} {i pc : Nat} {name ts xs ws y n child j}
      (loc : Registered p names f) (arg : Schedule.preserves p f.decl i (.step (.call name ts xs ws) y n))
      (site : f.code[pc]? = some (.step (.call name ts xs ws) y n)) (pair : (i,j) ∈ xs.zipIdx)
      (found : p.procs.find? (·.decl.name == name) = some child) :
      Registered p names child ∧ Schedule.descriptor child j := by
    have hit : p.findProc? name = some child := Checked.findProc?_eq _ _ ▸ found
    have seen := ((safe.body loc).calls site hit).1
    have forwards := List.all_eq_true.mp arg (i,j) pair
    exact ⟨⟨name,seen,hit⟩,by simpa [Checked.findProc?_eq,found] using forwards⟩
  induction path generalizing i with
  | entry => rfl
  | jump _ _ prior | denied _ _ _ prior | windowRefused _ _ _ prior => exact prior here held
  | scheduled _ site raw prior =>
    exact (Schedule.scheduled_kept (held site) raw).trans (prior here held)
  | op _ site raw prior => exact (Schedule.primitive_kept (held site) raw).trans (prior here held)
  | native _ site prep resolved leaf given prior =>
    apply Eq.trans _ (prior here held)
    apply rebind prep
    intro j pair
    obtain ⟨child,kept⟩ := pass here (held site) site pair resolved
    exact at_native known child leaf given kept
  | @call _ _ _ _ _ _ _ _ _ _ actual _ callee _ ret _ _ site prep resolved history _ prior inner =>
    apply Eq.trans _ (prior here held)
    apply rebind prep
    intro j pair
    obtain ⟨child,kept⟩ := pass here (held site) site pair resolved
    have bound := (List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp pair)).1
    have inside : j < actual.size := by rwa [prepare_size prep]
    have seen := inner child (site_kept known child kept)
    rw [entrySlots_arg inside] at seen
    exact ⟨by rw [Provider.History.frame_size history]; simp [entrySlots]; omega,
      by simp only [CallInventory.value_eq_join,seen]⟩

theorem Path.descriptor (path : Path p policy q start pc slots) (safe : Control p names mode)
    (known : views p names) (here : Registered p names q) (held : Schedule.descriptor q i) :
    slots[i]? = start[i]? :=
  path.keeps safe known here (site_kept known here held)

end Vive.Core.Reference.Interleaving.Hosted
