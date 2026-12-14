-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Transition.Objects
import Vive.Core.Reference.FrameOccupancy.Host
import Vive.Core.Reference.FrameOccupancy.Slices
import Vive.Core.Reference.FrameOccupancy.ArrayPrefix
import Vive.Core.Typing.Objects
import Vive.Core.Reference.ElementLoan
import Vive.Core.Reference.ObjectCodec.Typed
import Vive.Core.Reference.ObjectCodec.Decode

namespace Vive.Core.Reference.FrameOccupancy.Composition
open Ownership

section
variable {resources : Resources}

theorem represents (ok : ObjectShape.describes rs obj t) : representation rs obj (layout rs t) := by
  rw [ObjectShape.describes.eq_def] at ok
  split at ok <;> try contradiction
  · obtain ⟨eq, _⟩ := Bool.and_eq_true_iff.mp ok
    cases eq_of_beq eq
    simp [representation]
  · obtain ⟨eq, child⟩ := Bool.and_eq_true_iff.mp ok
    cases eq_of_beq eq
    dsimp only [layout]
    rw [representation]
    simp [List.all_eq_true]
    exact .inr (represents child)
  · rename_i align fields name args
    cases found : rs.find? (·.name == name) <;> simp only [found, Option.any_none, Option.any_some] at ok
    · contradiction
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at ok
    obtain ⟨⟨⟨⟨⟨_, owned⟩, cases_⟩, _⟩, size⟩, each⟩ := ok
    dsimp only [layout]
    simp only [found, owned, Bool.false_eq_true, ↓reduceIte, cases_]
    rw [representation]
    simp only [size, ObjectShape.product_offsets, Nat.le_refl, decide_true, Bool.true_and]
    apply List.all_eq_true.mpr
    rintro ⟨f, ty⟩ inFields
    exact represents (List.all_eq_true.mp each (f, ty) inFields)
termination_by sizeOf obj
decreasing_by
  · simp_all; omega
  · have := List.sizeOf_lt_of_mem f.property
    simp_all; omega

open ObjectCodec (parts paired)

private theorem part_types (fit : representation rs obj k) (many : ObjectCodec.composite obj) :
    ∃ ts, k = .product ts ∧ (parts obj).length = ts.length ∧
      ∀ (i : Nat) child shift t, (parts obj)[i]? = some (child,shift) → ts[i]? = some t →
        representation rs child (layout rs t) := by
  rw [representation.eq_def] at fit
  split at fit <;> try contradiction
  · obtain ⟨size,each⟩ := Bool.and_eq_true_iff.mp fit
    refine ⟨_,rfl,by simp [parts,beq_iff_eq.mp size],?_⟩
    intro i child shift t loc ty
    obtain ⟨_,_,eq⟩ := List.mem_map.mp (List.mem_of_getElem? loc)
    cases (Prod.mk.inj eq).1
    exact List.all_eq_true.mp each t (List.mem_of_getElem? ty)
  · rename_i a fs ts
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at fit
    refine ⟨_,rfl,by simp [parts,ObjectShape.product_offsets,fit.1.1],?_⟩
    intro i child shift t loc ty
    obtain ⟨inside,eq⟩ := List.getElem?_eq_some_iff.mp loc
    simp only [parts,List.getElem_zip,Prod.mk.injEq] at eq
    have bound : i < fs.attach.length := by simp [fit.1.1]; exact (List.getElem?_eq_some_iff.mp ty).1
    have hit := paired.mpr ⟨i,getElem?_pos fs.attach i bound,ty⟩
    simpa [eq.1] using List.all_eq_true.mp fit.2 _ hit

theorem atom_shaped (atom : ObjectCodec.Scalar t v raw) : Shaped rs (layout rs t) v := by
  cases atom with
  | fp => exact .fp
  | boolean => exact .word
  | int domain _ _ _ => rw [layout_integer domain]; exact Shaped.integer _ _

theorem parts_shaped (many : ObjectCodec.composite obj) (len : xs.length = (parts obj).length)
    (ih : ∀ f p x, ((f,p),x) ∈ (parts obj).zip xs → ∀ {t}, representation rs f t → Shaped rs t x)
    (fit : representation rs obj k) : Shaped rs k (.record xs) := by
  obtain ⟨ts,rfl,width,aligned⟩ := part_types fit many
  refine .product (len.trans width).symm ?_
  intro t x hit
  obtain ⟨i,ty,value⟩ := paired.mp hit
  have room : i < (parts obj).length := by rw [width]; exact (List.getElem?_eq_some_iff.mp ty).1
  have loc := getElem?_pos (parts obj) i room
  exact ih _ _ _ (paired.mpr ⟨i,loc,value⟩) (aligned i _ _ t loc ty)

private theorem shaped_image (image : ObjectCodec.Form src obj off v) (fit : representation rs obj k) :
    Shaped rs k v := by
  induction image generalizing k with
  | scalar atom _ =>
    rw [representation] at fit
    rw [← beq_iff_eq.mp fit]
    exact atom_shaped atom
  | @fields obj xs off many len _ ih =>
    exact parts_shaped many len ih fit

private theorem read_shape (fit : representation rs obj k)
    (read : readObject obj bytes offset = some v) : Shaped rs k v :=
  shaped_image (ObjectCodec.read_form read) fit

/-- A scalar or aggregate image at any byte source has the declared shape. -/
theorem image_typed (ok : ObjectShape.describes rs obj ty) (image : ObjectCodec.Form src obj off v) :
    Shaped rs (layout rs ty) v :=
  shaped_image image (represents ok)

/-- Every successful decode publishes a value of the complete declared type. -/
theorem readObject_typed (ok : ObjectShape.describes rs obj ty) (read : readObject obj bytes offset = some v) :
    Shaped rs (layout rs ty) v :=
  image_typed ok (ObjectCodec.read_form read)

theorem readArray_typed (read : readObject (.array n (.scalar t)) bytes offset = some v) :
    Shaped rs (layout rs (.array n t)) v := by
  apply read_shape _ read
  dsimp only [layout]
  simp [representation,List.all_eq_true]

theorem readBuffer_typed (spec : ObjectShape.describes rs shape t)
    (read : readObject (.array n shape) bytes 0 = some (.record vs)) :
    Shaped rs (.buffer t) (.buffer cap vs.toArray) := by
  have item : Shaped rs (layout rs (.array n t)) (.record vs) :=
    readObject_typed (by simp [ObjectShape.describes,spec]) read
  dsimp only [layout] at item
  cases item with
  | product len fields =>
    apply Shaped.buffer
    intro v member
    have mem : v ∈ vs := by simpa using member
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem mem
    have hit := List.getElem_mem (l := (List.replicate n t).zip vs) (n := i) (by simp [len,hi])
    exact fields _ _ (by simpa using hit)

theorem loanShape (ok : Ty.elementLoan? actual formal rs = some (n,t)) (editable : n ≠ .slice) :
    (n.element t).describes rs t := by
  apply ObjectShape.ofType_describes
  cases n with
  | slice => contradiction
  | fixed _ _ => exact (Ty.elementLoan_fixed ok).2
  | buffer _ => exact (Ty.elementLoan_buffer ok).2
  | place _ => exact (Ty.elementLoan_place ok).2.1

theorem restore_typed {n : LoanExtent} (spec : (n.element t).describes rs t)
    (read : ElementLoan.restore n t data old = some v) : Shaped rs (layout rs (n.sourceType t)) v := by
  cases n with
  | slice => contradiction
  | fixed len shape => exact readObject_typed (by simpa [LoanExtent.sourceType,LoanExtent.element,ObjectShape.describes] using spec) read
  | place _ => exact readObject_typed spec read
  | buffer _ =>
    obtain ⟨_,_,_,_,decoded,rfl⟩ := ElementLoan.buffer_restored read
    exact readBuffer_typed spec decoded

/-- Inline representations contain no live assets. -/
theorem image_zero (a : Asset) (image : ObjectCodec.Image ObjectCodec.Pattern src obj off v) : a.value v = 0 := by
  apply image.values (P := fun x => a.value x = 0)
  · intro x bits scalar
    cases scalar <;> simp
  · intro xs held
    exact (a.record xs).trans (weight.zero xs held)

private theorem inline_zero (a : Asset) (spec : ObjectShape.describes rs obj ty)
    (plain : obj.plain) (held : Shaped rs (layout rs ty) v) : a.value v = 0 :=
  image_zero a (ObjectCodec.writable (ObjectCodec.concrete_of_plain plain) spec held)

/-- All resources of a plain buffer belong to the container itself. -/
private theorem buffer_quota (a : Asset) (spec : ObjectShape.describes rs obj t) (plain : obj.plain)
    (held : Shaped rs (.buffer t) (.buffer cap xs)) : a.value (.buffer cap xs) = a.quota cap := by
  cases held with
  | buffer items =>
    rw [Asset.buffer,weight.zero,Nat.add_zero]
    intro x hit
    exact inline_zero a spec plain (items x (by simpa using hit))

private theorem region_update (regions : out.mem = {m with regions := out.mem.regions, vacantRegions := out.mem.vacantRegions})
    (same : ∀ a : Asset, a.frame out.slots = a.frame s) : Step s m out := by
  unfold Step
  rw [regions]
  refine ⟨Nat.le_refl _,fun a => ?_⟩
  simp only [same]
  cases a <;> rfl

end

theorem objects_sound (seen : Matches rs args a s)
    (raw : runOp policy s m op = .ok out) (check : objects rs a typed op = some e) :
    Handled rs args s m out e := by
  cases op <;> try contradiction
  case' lend | restore => dsimp only [objects] at check
  case lend dst _ _ _ =>
    split at check <;> cases check
    rename_i clean
    obtain ⟨_,_,_,_,_,rfl⟩ := ElementLoan.lent raw
    exact ⟨seen.put dst ⟨_,rfl,Resources.admits_all _⟩,fun _ => region_update rfl fun key =>
      key.replace (by simp [omitted key (seen.slot dst) clean])⟩
  case restore dst i n t edit =>
    obtain ⟨_,closed,pass,result⟩ := ElementLoan.restored raw
    have regions := closed.frame
    cases edit
    · cases check
      change out.slots = s at result
      exact ⟨by simpa [Edges.observed,pass,result] using seen,
        fun _ => region_update regions fun _ => by rw [result]⟩
    simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte] at check
    obtain ⟨_,_,_,read,slots⟩ := result
    split at check <;> cases check
    rename_i ok
    have before := seen.value ok.1 closed.held
    split at read
    rotate_left
    · cases read
      rw [closed.slots] at slots
      refine ⟨?_,fun _ => region_update regions fun _ => by rw [slots]⟩
      have typed := seen.put dst (Fact.stored before)
      rw [closed.slots] at typed
      simpa [Edges.observed,pass,slots] using typed
    have after := restore_typed (resources := Resources.unrestricted) ok.2.1 read
    refine ⟨by simpa [Edges.observed,pass,slots] using seen.put dst (Fact.stored after),
      fun _ => region_update regions ?_⟩
    intro key
    rw [slots]
    apply key.replace
    rw [source_slot closed.held,Asset.some,Asset.some]
    cases n with
    | slice => contradiction
    | buffer _ =>
      obtain ⟨_,_,_,rfl,_,rfl⟩ := ElementLoan.buffer_restored read
      rw [buffer_quota key ok.2.1 ok.2.2 before,buffer_quota key ok.2.1 ok.2.2 after]
    | place _ =>
      rw [inline_zero key ok.2.1 ok.2.2 before,inline_zero key ok.2.1 ok.2.2 after]
    | fixed len shape =>
      let array := ObjectShape.array len (shape.getD (.scalar t))
      have spec : array.describes rs (.array len t) := by
        simpa [array,ObjectShape.describes,LoanExtent.element] using ok.2.1
      have plain : array.plain := by simpa [array,ObjectShape.plain,LoanExtent.element] using ok.2.2
      rw [inline_zero key spec plain before,inline_zero key spec plain after]
  case object op =>
    cases op <;> dsimp only [objects] at check
    case reborrow dst src =>
      obtain ⟨parent,read,done⟩ := Result.bind_ok raw
      cases done
      have input := source_slot read
      have fact := input ▸ seen.slot src
      split at check
      · rename_i t target
        split at check <;> cases check
        rename_i valid
        cases kind : a[src]!.kind with
        | none => simp [kind] at valid
        | some k =>
          have allowed : wholeSource rs t k := by simpa [kind] using valid.2
          have value := (seen.value (.inr kind) read).whole_resident allowed
          generalize eq : parent.whole = result at value
          cases value with
          | slice cells fit =>
            rename_i xs lo hi
            have issue := Projection.whole (xs := xs) (lo := lo) (hi := hi) input raw (by
              simp only [Slots.set_here (within seen valid.1),eq])
            refine ⟨seen.put dst ?_,fun _ => preserved fun key => key.replace ?_⟩
            · exact Fact.project fact issue (.slice cells fit)
            · simp [eq,omitted key (seen.slot dst) valid.1]
      · split at check <;> cases check
        rename_i clean
        have eq : parent.whole = parent := by
          rcases clean.2.2 with h|h
          · exact (seen.value (.inr h) read).unchanged (.inl rfl)
          · exact (seen.value (.inr h) read).unchanged (.inr rfl)
        refine ⟨seen.put dst ?_,fun _ => preserved fun key => key.replace ?_⟩
        · rw [eq]; exact fact
        · rw [eq,←input,omitted key (seen.slot dst) clean.1,omitted key (seen.slot src) clean.2.1]
    case' beginPrefix | openPrefix | closePrefix | pushPrefix | popPrefix =>
      split at check <;> try contradiction
      split at check <;> cases check
      rename_i size t kind ok
    case beginPrefix => exact ArrayPrefix.began seen (room seen ok) raw
    case openPrefix => exact ArrayPrefix.opened seen ok.1 (room seen ok.2.1) ok.2.2 raw
    case closePrefix =>
      rw [ok.2.2] at kind
      exact ArrayPrefix.closed seen ok.1 (room seen ok.2.1) kind raw
    case pushPrefix =>
      rw [ok.2.2] at kind
      exact ArrayPrefix.pushed seen ok.1 kind ok.2.1 raw
    case popPrefix => exact ArrayPrefix.popped seen ok.1 kind (room seen ok.2) raw
    case fill dst src n =>
      split at check <;> try contradiction
      rename_i ts kind
      split at check <;> cases check
      rename_i valid
      obtain ⟨v,held,done⟩ := Result.bind_ok raw
      cases done
      have product : Shaped rs (.product ts) (.record (List.replicate n v)) := by
        refine .product (by simp [valid.2.2.1]) ?_
        intro t x hit
        obtain ⟨i,bound,eq⟩ := List.mem_iff_getElem.mp hit
        rw [List.getElem_zip,List.getElem_replicate] at eq
        cases eq
        exact seen.value (valid.2.2.2 _ (List.getElem_mem _)) held
      refine ⟨seen.put dst (Fact.stored product),fun _ => preserved fun key => key.replace ?_⟩
      rw [omitted key (seen.slot dst) valid.1,Asset.some,Asset.record]
      symm; apply weight.zero
      intro x hx; rw [(List.mem_replicate.mp hx).2]
      have plain := omitted key (seen.slot src) valid.2.1
      simpa only [source_slot held,Asset.some] using plain
    case view dst src off count shape =>
      split at check <;> cases check
      rename_i clean
      obtain ⟨_,_,next⟩ := Result.bind_ok raw
      obtain ⟨_,_,next⟩ := Result.bind_ok next
      obtain ⟨_,_,done⟩ := Result.bind_ok next
      dsimp only at done
      repeat' first
        | solve | cases done; exact .no seen
        | solve
          | cases done
            exact ⟨seen.put dst ⟨_,rfl,Resources.admits_all _⟩,fun _ => preserved fun key =>
              key.replace (by simp [omitted key (seen.slot dst) clean])⟩
        | split at done
    case project dst src idx pr =>
      split at check <;> cases check
      rename_i clean
      obtain ⟨_,_,next⟩ := Result.bind_ok raw
      obtain ⟨_,_,done⟩ := Result.bind_ok next
      dsimp only at done
      split at done
      · cases done; exact .no seen
      split at done <;> cases done
      · exact .no seen
      · exact ⟨seen.put dst ⟨_,rfl,Resources.admits_all _⟩,fun _ => preserved fun key =>
          key.replace (by simp [omitted key (seen.slot dst) clean])⟩
    case read dst src idx shape =>
      split at check <;> cases check
      rename_i valid
      obtain ⟨_,_,next⟩ := Result.bind_ok raw
      obtain ⟨_,_,done⟩ := Result.bind_ok next
      dsimp only at done
      split at done
      · cases done; exact .no seen
      simp only [pure_bind] at done
      split at done
      · rename_i v read
        cases done
        have content := Fact.stored (args := args) (read_shape valid.2.2 read)
        exact ⟨seen.put dst content,fun _ => preserved fun key =>
          key.replace ((omitted key (seen.slot dst) valid.1).trans (omitted key content valid.2.1).symm)⟩
      · cases done; exact .no seen
    case write =>
      cases check
      obtain ⟨_,_,next⟩ := Result.bind_ok raw
      obtain ⟨_,_,done⟩ := Result.bind_ok next
      dsimp only at done
      split at done
      · cases done; exact .no seen
      simp only [pure_bind] at done
      obtain ⟨_,_,stored⟩ := Result.bind_ok done
      cases stored
      exact ⟨seen,fun _ => ⟨Nat.le_refl _,fun key => by cases key <;> rfl⟩⟩

end Vive.Core.Reference.FrameOccupancy.Composition
