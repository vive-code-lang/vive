-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Primitive.Frame
import ViveProofs.Execution.Domains.Views
import Vive.Core.Reference.ElementLoan
import Vive.Core.Reference.ObjectCodec.Declarations
import Vive.Core.IR.Object.Proof
import Vive.Core.Reference.ObjectCodec.Parts

/-! The typed object reader accepts only bytes encoding valid values at every scalar leaf of the declared C layout. -/
namespace ViveProofs.Execution.Domains
open Vive.Core Reference Typing
open ViveProofs.Arithmetic (Representable InRange range_of_contains)

open FrameOccupancy.Composition (layout)
open ObjectCodec (parts unpacked decode_parts paired)

private theorem one (read : readObject (.scalar t) data base = some v) : Valid rs t v := by
  rw [ObjectCodec.read_scalar] at read
  obtain ⟨b,scalar,_⟩ := ObjectCodec.canonical read
  cases scalar with
  | boolean ok =>
    apply Valid.boolean
    have bound := UInt64.le_iff_toNat_le.mp ok
    change _ ≤ 1 at bound
    by_cases eq : b.toNat = 0
    · exact .inl (congrArg Value.word (UInt64.toNat_inj.mp eq))
    have eq : b.toNat = 1 := by omega
    exact .inr (congrArg Value.word (UInt64.toNat_inj.mp eq))
  | fp => exact Valid.plain rfl
  | int type_ _ _ domain =>
    cases t <;> first | contradiction | exact Valid.plain rfl | skip
    cases Option.some.inj type_
    exact Valid.integer (fun _ => ⟨_,domain,rfl⟩)

theorem decoded (ok : ObjectShape.describes rs obj t) (read : readObject obj data base = some v) : Valid rs t v := by
  have made := ObjectCodec.generated ok
  rw [ObjectShape.describes.eq_def] at ok
  split at ok <;> try contradiction
  · obtain ⟨eq,_⟩ := Bool.and_eq_true_iff.mp ok
    cases eq_of_beq eq
    exact one read
  · rename_i n element m ty
    obtain ⟨size,child⟩ := Bool.and_eq_true_iff.mp ok
    cases eq_of_beq size
    rw [decode_parts (by rfl)] at read
    obtain ⟨values,rows,rfl⟩ := Option.map_eq_some.mp read
    obtain ⟨width,each⟩ := unpacked.mp rows
    refine Valid.array ?_ (by simpa [parts] using width)
    intro v hit
    obtain ⟨i,idx⟩ := List.mem_iff_getElem?.mp hit
    have bound : i < (parts (.array n element)).length := by rw [←width]; exact (List.getElem?_eq_some_iff.mp idx).1
    have part := getElem?_pos (parts (.array n element)) i bound
    simp only [parts,List.getElem_map,List.getElem_range] at part
    exact decoded child (each _ _ _ (paired.mpr ⟨i,part,idx⟩))
  · rename_i align fs name args
    cases found : rs.find? (·.name == name) <;> simp only [found,Option.any_none,Option.any_some] at ok
    · contradiction
    rename_i r
    simp only [Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq] at ok
    obtain ⟨⟨⟨⟨⟨_,owned⟩,empty⟩,_⟩,size⟩,_⟩ := ok
    rw [decode_parts (by rfl)] at read
    obtain ⟨values,rows,rfl⟩ := Option.map_eq_some.mp read
    obtain ⟨width,each⟩ := unpacked.mp rows
    refine .mk True.intro ?_
    simp only [layout,found,owned,empty,Bool.false_eq_true,↓reduceIte]
    refine .product ?_ ?_
    · rw [width,←size]; simp [parts,ObjectShape.product_offsets]
    intro t v hit
    obtain ⟨i,f,idx⟩ := paired.mp hit
    rw [List.getElem?_map] at f
    obtain ⟨field,mem,rfl⟩ := Option.map_eq_some.mp f
    obtain ⟨generated,part⟩ := ObjectCodec.field found made mem
    exact decoded (ObjectShape.ofType_describes generated) (each _ _ _ (paired.mpr ⟨i,part,idx⟩))
termination_by sizeOf obj
decreasing_by
  · simp_all; omega
  · have smaller := ObjectCodec.smaller (List.mem_of_getElem? part)
    subst obj
    exact smaller

private theorem Valid.whole (h : Valid rs t v) (ok : t.sliceElement? = some e) :
    Valid rs (.slice e) v.whole := by
  have data := h.children
  cases t <;> try contradiction
  case' ref t =>
    cases data <;> try contradiction
    rename_i item
    have data := item.children
    cases t <;> try contradiction
  all_goals have items := data.items (t := e) (by
    cases Option.some.inj ok; simp [layout,FrameOccupancy.Composition.elements])
  all_goals cases data <;> try contradiction
  all_goals exact .mk True.intro (.slice (by simpa [Items] using items) (by first | assumption | simp))

variable {g : Env}

theorem State.objects (h : State g s) (shape : Typing.Object g op)
    (run : runOp policy s m (.object op) = .ok out) : Values g.records g.slots out.slots := by
  cases op
  case reborrow dst src =>
    obtain ⟨_,read,done⟩ := Result.bind_ok run
    cases done
    apply h.values.put
    rcases Ty.whole_types shape with ⟨window,_⟩ | ⟨d,a⟩ | ⟨_,d,a⟩
    · cases t : g.ty dst <;> rw [t] at window <;> first | contradiction | exact .plain rfl
    · rw [d]; exact .plain rfl
    · rw [d]; exact (h.read read).whole a
  case read =>
    obtain ⟨_,_,next⟩ := Result.bind_ok run
    obtain ⟨_,_,done⟩ := Result.bind_ok next
    dsimp only at done
    split at done <;> try (cases done; exact h.values)
    split at done <;> cases done <;> try exact h.values
    exact h.values.put (decoded shape.2.2 (by assumption))
  case beginPrefix dst n =>
    obtain ⟨_,_,ty⟩ := shape
    cases run
    apply h.values.put
    rw [ty]
    exact .mk True.intro (.arrayPrefix (by simp) (by simp))
  case openPrefix dst src n =>
    obtain ⟨_,_,target,source⟩ := shape
    obtain ⟨v,read,done⟩ := Result.bind_ok run
    cases done
    apply (h.values.clear src).put
    have old := (h.read read).children
    rw [source,layout] at old
    have full := old
    rw [target]
    cases old with
    | plain => contradiction
    | product len _ =>
      simp only [List.length_replicate] at len
      exact .mk True.intro (.arrayPrefix (by omega) (full.arrayItems len.symm))
  case' closePrefix dst src n =>
    obtain ⟨_,_,source,target⟩ := shape
  case' pushPrefix home item n =>
    have source : g.ty home = .arrayPrefix n (g.ty item) := shape
  case' popPrefix home item =>
    obtain ⟨_,source⟩ := pop_prefix_type shape
  case' closePrefix | pushPrefix | popPrefix =>
    obtain ⟨v,read,done⟩ := Result.bind_ok run
    have old := (h.read read).children
    rw [source,layout] at old
    cases old <;> try contradiction
    rename_i vs size items
    dsimp only at done
    split at done <;> try (cases done; exact h.values)
  case closePrefix =>
    rename_i full
    cases done
    apply (h.values.clear src).put
    rw [target]
    exact Valid.array items (by simpa using full)
  case pushPrefix =>
    simp only [pure_bind] at done
    obtain ⟨v,held,done⟩ := Result.bind_ok done
    cases done
    apply (h.values.clear item).put
    rw [source]
    refine .mk True.intro (.arrayPrefix (by simp; omega) ?_)
    exact List.forall_mem_append.mpr ⟨items,by simpa using h.read held⟩
  case popPrefix =>
    rename_i v atI
    obtain ⟨rest,rfl⟩ := List.getLast?_eq_some_iff.mp atI
    cases done
    refine (h.values.put ?_).put (items v (by simp))
    rw [source]
    simp only [List.dropLast_append_of_ne_nil (by simp : [v] ≠ []),show [v].dropLast = [] from rfl,List.append_nil]
    refine .mk True.intro (.arrayPrefix (by simp only [List.length_append] at size; omega) ?_)
    exact (List.forall_mem_append.mp items).1
  case fill d src n =>
    obtain ⟨v,held,done⟩ := Result.bind_ok run
    cases done
    apply h.values.put
    rw [show g.ty d = .array n (g.ty src) from shape]
    exact Valid.array (by simp [h.read held]) (by simp)
  case restore a v n t edit =>
    obtain ⟨_,closed,_,saved⟩ := ElementLoan.restored run
    cases edit
    · rw [show out.slots = s from saved]; exact h.values
    obtain ⟨_,_,_,read,slots⟩ := saved
    split at read
    rotate_left
    · rw [slots,read,(ElementLoan.readonly closed).1]; exact h.values
    rw [slots]
    apply h.values.put
    obtain ⟨owned,exclusive⟩ := Ty.elementLoan_exclusive shape.1 shape.2.symm
    rw [owned]
    cases n with
    | slice => contradiction
    | fixed len layout =>
      have item := ObjectShape.ofType_describes (Ty.elementLoan_fixed shape.1).2
      exact decoded (by simp [LoanExtent.sourceType,ObjectShape.describes,item]) read
    | place _ =>
      exact decoded (ObjectShape.ofType_describes (Ty.elementLoan_place shape.1).2.1) read
    | buffer layout =>
      obtain ⟨cap,xs,ys,_,decodedRows,rfl⟩ := ElementLoan.buffer_restored read
      have item := ObjectShape.ofType_describes (Ty.elementLoan_buffer shape.1).2
      have ok : Valid g.records (.array xs.size t) (.record ys) :=
        decoded (by simp [ObjectShape.describes,item]) decodedRows
      refine .mk True.intro (.buffer ?_)
      have rows := ok.children
      change Contents _ (.product (List.replicate xs.size t)) _ at rows
      intro value hit
      obtain ⟨i,idx⟩ := List.mem_iff_getElem?.mp (by simpa using hit : value ∈ ys)
      have bound := (List.getElem?_eq_some_iff.mp idx).1
      have width : xs.size = ys.length := by
        cases rows with
        | plain => contradiction
        | product width _ => simpa using width
      exact rows.field (by simp [width,bound]) idx
  case write =>
    exact h.values.outside fun _ _ => Reference.object_frame run (by simp [ObjectOp.slotWrites])
  case lend d _ _ _ | view d _ _ _ _ | project d _ _ _ =>
    have bare : relevant g.records (g.ty d) = false := by
      first
      | rw [shape.1]; rfl
      | have kind := (Ty.elementLoan_spec shape).2.1
        cases ty : g.ty d <;> rw [ty] at kind <;> first | rfl | contradiction
      | have kind := shape.1
        cases ty : g.ty d <;> rw [ty] at kind <;> first | rfl | contradiction
    apply h.values.outside
    intro i tracked
    apply Reference.object_frame run
    simp only [ObjectOp.slotWrites, ObjectOp.destination, List.mem_singleton]
    rintro rfl
    rw [bare] at tracked
    contradiction

end ViveProofs.Execution.Domains
