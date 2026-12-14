-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.ByteOrigin.Ground

namespace Vive.Core.Reference.ByteOrigin
open Interleaving
open Hosted (Stored)
variable {p : Checked} {q : CheckedProc} {i j pc : Nat} {s params : Slots} {v : ByteView}

theorem Covers.body [Measure] (plan : Covers p) (found : p.findProc? name = some q) : Body p q :=
  plan q (List.mem_of_find?_eq_some (Checked.findProc?_eq p name ▸ found))

theorem Body.at [Measure] (plan : Body p q) (ins : q.code[pc]? = some op) :
    inspect p q (analyze p q) (selected p q) pc op := by
  obtain ⟨inside,rfl⟩ := Array.getElem?_eq_some_iff.mp ins
  exact plan.2.2.2 ⟨pc,inside⟩

theorem Body.dimensions [Measure] (plan : Body p q) (site : q.code[pc]? = some (.step op y n)) (physical : Measure.physical) :
    dimensions p q op := by
  have check := (Bool.and_eq_true_iff.mp (plan.at site)).1
  simpa only [physical, Bool.not_true, Bool.false_or] using check

theorem Body.step [Measure] (plan : Body p q) (site : q.code[pc]? = some (.step op y n)) (tag : Bool) :
    validInputs (labels p q pc) (uses op) ∧ forwards p q (analyze p q) pc op ∧
      Allows (selected p q) (fun i => after p q (labels p q pc) tag i op)
        (roots (labels p q (if tag then y else n))) := by
  have law := plan.at site
  simp only [inspect,Bool.and_eq_true,decide_eq_true_eq] at law
  obtain ⟨_, ⟨inputs, transfer⟩, success, refusal⟩ := law
  refine ⟨inputs, transfer, ?_⟩
  cases tag <;> assumption

theorem Body.arguments [Measure] (plan : Body p q) (site : q.code[pc]? = some (.step (.call name ts ids ws) y n)) :
    validInputs (labels p q pc) ids := (Bool.and_eq_true_iff.mp (plan.step site true).2.1).1

theorem Body.projections [Measure] (plan : Body p q) (site : q.code[pc]? = some (.step (.call name ts ids ws) y n)) :
    projected p q ids ws := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (plan.step site true).2.1).2).1

theorem Body.align [Measure] (plan : Body p q) (site : q.code[pc]? = some (.step (.call name ts ids ws) y n))
    (found : Machine.findProc p name = .ok child) : aligned p q child ids ws := by
  have contract := (Bool.and_eq_true_iff.mp (plan.step site true).2.1).2
  rwa [Hosted.found found] at contract

theorem Body.worker [Measure] (plan : Body p q) (fork : Parallel.site q pc = .ok site) : Worker p q (analyze p q) pc site := by
  have allowed := (plan.step (ParallelReturn.site_calls q pc site fork).2.1 true).2.1
  simp only [forwards,fork] at allowed
  exact of_decide_eq_true allowed

theorem Body.jump [Measure] (plan : Body p q) (ins : q.code[pc]? = some (.jump next)) :
    Allows (selected p q) (roots (labels p q pc)) (roots (labels p q next)) :=
  of_decide_eq_true (plan.at ins)

theorem Body.outputs [Measure] (plan : Body p q) (ins : q.code[pc]? = some (.ret ok)) :
    Allows (formal p q) (roots (labels p q pc)) (gives q) :=
  of_decide_eq_true (plan.at ins)

theorem read (proof : validInputs r ids) (used : i ∈ ids) : Label.unresolved ∉ roots r i := by
  simpa using List.all_eq_true.mp proof i used

theorem gives_self (q : CheckedProc) (inside : i < q.decl.args.length) : Label.arg i ∈ gives q i := by
  unfold gives
  split
  · simp
  · split <;> simp [allArgs,inside]

theorem gives_safe (q : CheckedProc) (i : Nat) : Label.unresolved ∉ gives q i := by
  unfold gives
  split
  · simp
  · split <;> by_cases held : holdsStorage q i <;> simp [allArgs,held]

theorem gives_held (h : Label.held ∈ gives q i) : holdsStorage q i := by
  by_cases unheld : holdsStorage q i
  · exact unheld
  unfold gives at h
  split at h
  · simp at h
  · split at h <;> simp [allArgs,unheld] at h

/-- Only a declaration naming a shared storage root may return a new
    immutable image. External windows keep their exact named origins. -/
def HeldResult (q : CheckedProc) (i : Nat) (v : ByteView) :=
  holdsStorage q i ∧ Held v

theorem HeldResult.storage (h : HeldResult q i v) :
    q.decl.slots[i]!.ty.readsOctets ∧
    ∃ src ∈ q.decl.args, src.name ∈ q.decl.slots[i]!.roots ∧ src.ty.storedByteRoot := by
  simpa [holdsStorage,Check.slotAt_eq] using h.1

theorem HeldResult.no_external (h : HeldResult q i v) : ¬v.external := by
  obtain ⟨_,eq,_⟩ := h.2.backing
  simp [ByteView.external,eq,ByteRegion.stored?]

theorem StoredAt.leave [Measure] (h : StoredAt p q params pc s) (plan : Body p q) (seen : q.code[pc]? = some (.ret tag))
    (loans : OctetLifetime.Body p q) (typed : Stored p q s) (width : s.size = q.decl.slots.length) :
    Returned p q params s := by
  intro i bound view src
  have uses := recognizes typed src
  have selected : i ∈ formal p q := by
    apply Analysis.Indexed.mem_matching.mpr
    have slot := getElem?_pos q.decl.args i bound
    simpa only [Check.slotAt_eq,formalSlot slot,slot,Option.any_some] using uses
  have origin := (h.all width typed i _ src).move ((plan.outputs seen) _ selected)
  rw [loans.done seen] at origin
  exact origin.rebase (fun _ x => same_scope (by simp) (by simp) x)

theorem Returned.source [Measure] (h : Returned p q params s) (bound : i < q.decl.args.length) (slot : Present s[i]! v) :
    (Literal p (span p q i v) ∨ ∃ j : Nat, Derived params[j]! (span p q i v) (stride p q j)) ∨
    HeldResult q i (span p q i v) := by
  obtain ⟨x,member,origin⟩ := h i bound v slot
  cases x
  · exact .inl (.inr ⟨_,origin⟩)
  · exact .inl (.inl origin)
  · exact (List.not_mem_nil origin.1).elim
  · exact (gives_safe _ _ member).elim
  · exact .inr ⟨gives_held member,origin⟩

/-- For a declared external result, the originating parameter is a named
    argument or one of its already borrowed parameters. The incoming
    value at the result's own position can also be retained. -/
theorem Returned.declared [Measure] (h : Returned p q params s) (bound : i < q.decl.args.length) (slot : Present s[i]! v)
    (annotation : q.decl.slots[i]!.origins = some names) :
    (Derived params[i]! (span p q i v) (stride p q i) ∨
      ∃ j ∈ relatives q names.roots, Derived params[j]! (span p q i v) (stride p q j)) ∨
    HeldResult q i (span p q i v) := by
  obtain ⟨x,member,origin⟩ := h i bound v slot
  unfold gives at member
  split at member
  · cases List.mem_singleton.mp member; exact .inl (.inl origin)
  simp only [Check.slotAt_eq,annotation,List.mem_cons,List.mem_append,List.mem_map] at member
  rcases member with rfl | ⟨j,member,rfl⟩ | extra
  · exact .inl (.inl origin)
  · exact .inl (.inr ⟨j,member,origin⟩)
  · split at extra
    · cases List.mem_singleton.mp extra; exact .inr ⟨by assumption,origin⟩
    · contradiction

/-- For an initially vacant external result, a caller that supplied dependent
    loans from the correct named parameters gets a projection from
    one of those original parameters back. -/
theorem Returned.linked [Measure] (h : Returned p q params s) (bound : i < q.decl.args.length)
    (slot : Present s[i]! v) (empty : params[i]! = none) (annotation : q.decl.slots[i]!.origins = some names)
    (args : ∀ j ∈ relatives q names.roots, ∀ w, Present params[j]! w →
      ∃ k < q.decl.args.length, q.decl.args[k]!.name ∈ names.roots ∧ Derived params[k]! (span p q j w) (stride p q k)) :
    (∃ k < q.decl.args.length, q.decl.args[k]!.name ∈ names.roots ∧ Derived params[k]! (span p q i v) (stride p q k)) ∨
    HeldResult q i (span p q i v) := by
  rcases h.declared bound slot annotation with (⟨_,⟨_,had,_⟩,_⟩ | ⟨j,root,source,local_,sub⟩) | held
  · rw [empty] at had; contradiction
  · obtain ⟨k,inside,named,parent⟩ := args j root _ local_
    exact .inl ⟨k,inside,named,parent.then sub⟩
  · exact .inr held

end Vive.Core.Reference.ByteOrigin
