-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Typing.Ownership.Simple
import Vive.Core.Reference.Typing.Ownership.Uses
import Vive.Core.Reference.Typing.Host
import Vive.Core.IR.Object.Proof

/-! Inline object operations preserve live resources across decoding and replication. -/

namespace Vive.Core.Reference.Typed
open Typing Ownership
open FrameOccupancy.Composition (layout Shaped chose source_slot)

variable {r : Resources}

private theorem collected {xs : List α} {f : α → Option Value} {a : Asset} (made : xs.mapM f = some vs)
    (every : ∀ x v, f x = some v → a.value v = 0) : weight a.value vs = 0 := by
  induction xs generalizing vs with
  | nil => cases made; simp
  | cons x xs ih =>
    rw [List.mapM_cons] at made
    obtain ⟨v,read,rest⟩ := Option.bind_eq_some.mp made
    obtain ⟨_,more,done⟩ := Option.bind_eq_some.mp rest
    cases done
    simp only [weight.cons, every x v read, ih more, Nat.add_zero]

/-- Successful inline decoding can only construct scalar leaves and products. -/
theorem decoded (a : Asset) (read : readObject obj bytes offset = some v) : a.value v = 0 := by
  rw [readObject.eq_def] at read
  cases obj
  case scalar t =>
    obtain ⟨bits,_,read⟩ := Option.bind_eq_some.mp read
    dsimp only at read
    split at read
    · cases read; simp
    · obtain ⟨_,_,done⟩ := Option.bind_eq_some.mp read
      cases done; simp
    · obtain ⟨_,_,next⟩ := Option.bind_eq_some.mp read
      obtain ⟨_,_,done⟩ := Option.bind_eq_some.mp next
      cases done
      unfold integerValue
      split <;> simp
  all_goals
    dsimp only at read
    obtain ⟨vs,children,done⟩ := Option.bind_eq_some.mp read
    cases done
    rw [Asset.record]
    apply collected children
  case array => exact fun _ _ h => decoded a h
  case product =>
    rintro ⟨f,pos⟩ _ h
    exact decoded a h
termination_by sizeOf obj
decreasing_by
  · simp_all; omega
  · have := List.sizeOf_lt_of_mem f.property
    simp_all; omega

theorem Realizes.object_cost (st : Realizes g f s) (perm : Discards g) (dups : Duplicates g op)
    (types : HasOperands g op) (reads : Reads g f op) (enough : Asset.capacity.frame s ≤ m.held)
    (ran : runOp policy s m op = .ok out) (kind : op matches .object .. | .lend .. | .restore ..) :
    Ownership.Step s m out := by
  have basis (known : (FrameOccupancy.Composition.objects g.records (row g f) (fun i => layout g.records (g.ty i)) op).isSome) :
      Ownership.Step s m out := by
    obtain ⟨_,some_⟩ := Option.isSome_iff_exists.mp known
    have seen := @Realizes.facts Resources.unrestricted _ _ _ #[] st.forget
    letI := Resources.unrestricted
    exact (FrameOccupancy.Composition.objects_sound seen ran some_).cost enough
  cases op <;> try contradiction
  case' object action => cases action
  case reborrow dst src =>
    have facts := sources reads
    operand_facts at facts
    have clean : disposable g.records (.data (layout g.records (g.ty dst))) := by
      rcases Ty.whole_types types.1 with ⟨d,a⟩ | ⟨d,a⟩ | ⟨_,d,a⟩
      · rw [window_layout d]; rfl
      all_goals rw [d]; rfl
    have dst_ := row_disposable (st.write_bound types (i := dst) (by write_port)) clean
    apply basis
    simp only [FrameOccupancy.Composition.objects,dst_,facts,true_and]
    rcases Ty.whole_types types.1 with ⟨d,a⟩ | ⟨d,a⟩ | ⟨e,d,a⟩
    · rw [window_layout d,window_layout a]; rfl
    · rw [d,a]; rfl
    · rw [d]
      simp [show layout g.records (.slice e) = .slice e from rfl,
        FrameOccupancy.Composition.Fact.kind,FrameOccupancy.Composition.whole_type a]
  case write => exact basis rfl
  case restore d i n elem edit =>
    apply basis
    cases edit
    · rfl
    obtain ⟨root,exclusive⟩ := Ty.elementLoan_exclusive types.1.1 types.1.2.symm
    have plain := (Ty.elementLoan_spec types.1.1).2.2
    have spec := FrameOccupancy.Composition.loanShape types.1.1 exclusive
    have held : Holds f d true := (reads.2.1 (.write,d) List.mem_cons_self).1
    have fit : (row g f)[d]!.fits (layout g.records (n.sourceType elem)) := by
      rw [live_fact held,root]
      exact .inr rfl
    simp [FrameOccupancy.Composition.objects,fit,spec,plain]
  case lend d _ _ _ | view d _ _ _ _ | project d _ _ _ =>
    have dst : layout g.records (g.ty d) = .bytes := by
      first | exact typed_view_layout types.1.1 | exact window_layout types.1.1 | exact window_layout (Ty.elementLoan_spec types.1).2.1
    apply basis
    simp only [FrameOccupancy.Composition.objects]
    split
    · rfl
    rename_i no
    exact (no (row_disposable (st.write_bound types (by write_port)) (by rw [dst]; rfl))).elim
  case' beginPrefix | openPrefix | closePrefix | pushPrefix | popPrefix =>
    have shape := types.1
    have facts := sources reads
    operand_facts at facts
    have seen := st.facts (args := #[])
  case beginPrefix dst n =>
    obtain ⟨t,_,_⟩ := shape
    have free := st.room perm types reads (i := dst) (by write_port) rfl
    exact (FrameOccupancy.Composition.ArrayPrefix.began (t := t) seen free ran).cost enough
  case openPrefix dst src n =>
    obtain ⟨t,_,target,source⟩ := shape
    have ne : src ≠ dst := by rintro rfl; rw [source] at target; contradiction
    have free := st.room perm types reads (i := dst) (by write_port) rfl
    exact (FrameOccupancy.Composition.ArrayPrefix.opened (t := t) seen ne free
      (by rw [facts,source]; exact data_fits) ran).cost enough
  case closePrefix dst src n =>
    obtain ⟨t,_,source,target⟩ := shape
    have ne : src ≠ dst := by rintro rfl; rw [source] at target; contradiction
    have free := st.room perm types reads (i := dst) (by write_port) rfl
    exact (FrameOccupancy.Composition.ArrayPrefix.closed (t := t) seen ne free
      (by rw [facts,source]; rfl) ran).cost enough
  case pushPrefix home item n =>
    change g.ty home = .arrayPrefix n (g.ty item) at shape
    exact (FrameOccupancy.Composition.ArrayPrefix.pushed (t := g.ty item) seen (prefix_distinct shape)
      (by rw [facts.2,shape]; rfl) (by rw [facts.1]; exact data_fits) ran).cost enough
  case popPrefix home item =>
    obtain ⟨n,ty⟩ := pop_prefix_type shape
    have free := st.room perm types reads (i := item) (by write_port) rfl
    exact (FrameOccupancy.Composition.ArrayPrefix.popped (n := n) (t := g.ty item) seen (prefix_distinct ty)
      (by rw [facts,ty]; rfl) free ran).cost enough
  case fill d src n =>
    have clean := dups _ List.mem_cons_self
    have room := st.room perm types reads (i := d) (by write_port) rfl
    obtain ⟨v,held,done⟩ := Result.bind_ok ran
    cases done
    exact preserved fun a => a.replace (by
      rw [room.2 a,Asset.some,Asset.record]
      symm; apply weight.zero
      intro x hx
      rw [(List.mem_replicate.mp hx).2]
      exact clean.value a v ((st.slot src).typed v (source_slot held)))
  case read d src idx desc =>
    have room := st.room perm types reads (i := d) (by write_port) rfl
    obtain ⟨_,_,next⟩ := Result.bind_ok ran
    obtain ⟨_,_,done⟩ := Result.bind_ok next
    dsimp only at done
    split at done
    · cases done; exact unchanged _ _
    simp only [pure_bind] at done
    split at done
    · rename_i v read
      cases done
      exact preserved fun a => a.replace (by rw [room.2 a,Asset.some,decoded a read])
    · cases done; exact unchanged _ _

end Vive.Core.Reference.Typed
