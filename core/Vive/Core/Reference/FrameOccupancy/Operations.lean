-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Primitive.Frame
import Vive.Core.Check.SlotNames
import Vive.Core.Reference.FrameOccupancy.Backing
import Vive.Core.Reference.FrameOccupancy.Sparse
import Vive.Core.Reference.FrameOccupancy.Octets
import Vive.Core.Reference.FrameOccupancy.Scalar
import Vive.Core.Reference.FrameOccupancy.Growth
import Vive.Core.Reference.FrameOccupancy.Copies
import Vive.Core.Reference.FrameOccupancy.Compact
import Vive.Core.Reference.FrameOccupancy.Objects
import Vive.Core.Reference.Provider.Scheduled
import Vive.Core.Reference.FrameOccupancy.Variants

/-! Reference values and physical slot facts across ordinary calls. -/
namespace Vive.Core.Reference.FrameOccupancy.Composition
open Check

def simple (d : Proc) (a : Facts) : Op → Option Edges
  | .divmod q r _ d => some ⟨(a.set! q (.data .word)).set! r (.data .word),
      match d with | .lit n => if n == 0 then some a else none | _ => some a⟩
  | .releaseEmpty src => some ⟨a.set! src .vacant,some a⟩
  | .openWindow w => some ⟨a.set! w.dst .bytes,some a⟩
  | .alloc dst _ | .fromWords dst _ | .store dst .. => some ⟨a.set! dst (.data .owner),some a⟩
  | .move src dst => some { yes := (a.set! src .vacant).set! dst a[src]! }
  | .drop i | .clear i => some { yes := a.set! i .vacant }
  | .cmp .. | .boolEq .. | .shas .. | .joinStart | .choice | .byteStore .. => some ⟨a,some a⟩
  | .bank bank => some <| match bank with
    | .save .. => ⟨a,none⟩
    | .restore dst _ => ⟨a.set! dst (.data .word),some a⟩
    | .views i _ | .copy i .. => ⟨a.set! i (.data .owner),some a⟩
    | .cleanup => ⟨clear a (Provider.cleanup d),none⟩
  | .protocol op => some ⟨match op with | .recvWord _ i => a.set! i (.data .word) | _ => a,some a⟩
  | .load dst .. | .byteLoad dst .. | .octetLoad dst .. | .octetFind dst .. | .lookup dst _ => some ⟨a.set! dst (.data .word),some a⟩
  | .equalViews dst .. | .sfind dst .. | .smask dst .. | .countZeros _ dst _ | .set dst _ | .bin _ dst .. | .select _ dst .. | .len dst _ | .capacity dst _ | .slen dst _ | .scap dst _ =>
    some { yes := a.set! dst (.data .word) }
  | .lendOctets dst _ => some {yes := a.set! dst .bytes}
  | .endLoans xs => some { yes := clear a xs }
  | _ => none

/-- The typed source of an ordinary byte window and the index of a
    newly materialized loan belong to the ordinary region domain. -/
structure Issuance [Resources] (s : Slots) (m : Memory) (op : Op) : Prop where
  window : ∀ w parent, op = .openWindow w → readByteView s w.source = .ok parent → Resources.admits parent.region
  fresh : ∀ dst src, op = .lendOctets dst src → Resources.bytes m.regions.size

theorem simple_sound [Resources] (seen : Matches records args a s)
    (ran : runOp policy s mem op = .ok out) (known : simple d a op = some edges)
    (permits : Issuance s mem op := by constructor <;> intros <;> first | apply Resources.admits_all | trivial) :
    edges.observed records args out := by
  cases op <;> try cases known
  case choice | protocol | bank => cases ran
  case fromWords dst xs =>
    change newOwner policy s mem dst xs.length (fun _ => xs.toArray.mapM (readArg s)) = .ok out at ran
    unfold newOwner at ran
    cases req : Reference.request policy mem xs.length with
    | mk ok mem' =>
      cases ok <;> simp only [req,Bool.not_false,Bool.not_true,Bool.false_eq_true,↓reduceIte,pure_bind] at ran
      · cases ran; exact ⟨_,rfl,seen⟩
      obtain ⟨_,_,done⟩ := Result.bind_ok ran
      cases done
      exact seen.put dst (Fact.stored .owner)
  case lookup i tbl =>
    obtain ⟨_,_,done⟩ := Result.bind_ok ran
    dsimp only at done
    split at done <;> cases done
    · exact seen.put i (Fact.stored .word)
    · exact ⟨_,rfl,seen⟩
  case octetLoad d _ _ _ =>
    obtain ⟨view,_,next⟩ := Result.bind_ok ran
    cases view <;> try contradiction
    obtain ⟨_,_,done⟩ := Result.bind_ok next
    dsimp only at done
    split at done
    · cases done; exact ⟨_,rfl,seen⟩
    · obtain ⟨_,_,lanes⟩ := Result.bind_ok done
      obtain ⟨_,_,finish⟩ := Result.bind_ok lanes
      cases finish; exact seen.put d (Fact.stored .word)
  case octetFind d _ _ _ =>
    obtain ⟨view,_,next⟩ := Result.bind_ok ran
    cases view <;> try contradiction
    obtain ⟨needle,_,done⟩ := Result.bind_ok next
    cases needle <;> try contradiction
    dsimp only at done
    split at done <;> cases done
    · exact seen.put d (Fact.stored .word)
    · exact ⟨_,rfl,seen⟩
  case load | byteLoad =>
    obtain ⟨_,_,next⟩ := Result.bind_ok ran
    obtain ⟨_,_,done⟩ := Result.bind_ok next
    dsimp only at done
    split at done <;> cases done <;> first | exact ⟨_,rfl,seen⟩ | exact seen.put _ (Fact.stored .word)
  case byteStore =>
    obtain ⟨_,_,next⟩ := Result.bind_ok ran
    obtain ⟨_,_,next⟩ := Result.bind_ok next
    obtain ⟨_,_,done⟩ := Result.bind_ok next
    dsimp only at done
    split at done
    · cases done; exact ⟨_,rfl,seen⟩
    · obtain ⟨_,_,last⟩ := Result.bind_ok done
      obtain ⟨_,_,finish⟩ := Result.bind_ok last
      cases finish; exact seen
  case smask | sfind =>
    obtain ⟨⟨_,_⟩,_,more⟩ := Result.bind_ok ran
    obtain ⟨_,_,done⟩ := Result.bind_ok more
    first
    | cases done; exact seen.put _ (Fact.stored .word)
    | obtain ⟨_,_,finish⟩ := Result.bind_ok done; cases finish; exact seen.put _ (Fact.stored .word)
  case select fn dst =>
    obtain ⟨_,_,step⟩ := Result.bind_ok ran
    obtain ⟨_,_,read⟩ := Result.bind_ok step
    obtain ⟨_,_,done⟩ := Result.bind_ok read
    cases done
    exact seen.put _ (Fact.stored .word)
  case openWindow w =>
    obtain ⟨dst,src,first,n,series⟩ := w
    obtain ⟨v,held,next⟩ := Result.bind_ok ran
    obtain ⟨_,_,more⟩ := Result.bind_ok next
    obtain ⟨_,_,done⟩ := Result.bind_ok more
    split at done <;> cases done
    · rename_i child narrowed
      obtain ⟨_,_,formed⟩ := Option.bind_eq_some.mp narrowed
      refine seen.put dst ⟨_,rfl,?_⟩
      rw [(ByteView.window_within formed).1]
      exact permits.window _ v rfl held
    · exact ⟨_,rfl,seen⟩
  case releaseEmpty src =>
    obtain ⟨v,_,next⟩ := Result.bind_ok ran
    cases v <;> try contradiction
    all_goals
      obtain ⟨⟨_,_⟩,_,done⟩ := Result.bind_ok next
      dsimp only at done
      split at done <;> cases done
      · exact ⟨_,rfl,seen⟩
      · exact seen.put src rfl
  case divmod q r _ den =>
    obtain ⟨n,_,next⟩ := Result.bind_ok ran
    obtain ⟨d,read,done⟩ := Result.bind_ok next
    dsimp only at done
    split at done
    · rename_i zero
      cases done
      refine ⟨a,?_,seen⟩
      cases den
      · cases read; simp [zero]
      · rfl
    · cases done
      exact (seen.put q (f := (.data .word)) (v := some (.word (n/d))) (Fact.stored .word)).put r (Fact.stored .word)
  case store dst _ _ =>
    obtain ⟨v,_,body⟩ := Result.bind_ok ran
    cases v <;> try cases body
    obtain ⟨_,_,read⟩ := Result.bind_ok body
    obtain ⟨_,_,done⟩ := Result.bind_ok read
    dsimp only at done
    split at done <;> cases done
    · exact ⟨_,rfl,seen⟩
    · exact seen.put dst (Fact.stored .owner)
  case alloc dst n =>
    obtain ⟨_,_,(⟨ok,slots⟩|⟨ok,id,slots⟩)⟩ := alloc_frame ran <;> simp only [Edges.observed,ok,slots]
    · exact ⟨_,rfl,seen⟩
    · exact seen.put dst (Fact.stored .owner)
  case joinStart =>
    cases ran
    unfold Edges.observed
    split
    · exact seen
    · exact ⟨_,rfl,seen⟩
  case cmp | boolEq | shas =>
    obtain ⟨x,_,next⟩ := Result.bind_ok ran
    try obtain ⟨_,_⟩ := x
    obtain ⟨_,_,done⟩ := Result.bind_ok next
    cases done
    unfold Edges.observed
    split
    · exact seen
    · exact ⟨_,rfl,seen⟩
  case clear i => cases ran; exact seen.put i rfl
  case lendOctets dst src =>
    obtain ⟨v,region,frame⟩ := Backing.loan ran
    obtain ⟨⟨_,_⟩,_,done⟩ := Result.bind_ok ran
    cases done
    change Matches records args (a.set! dst .bytes) _
    dsimp only at frame
    rw [frame]
    exact seen.put dst ⟨v,rfl,region ▸ permits.fresh dst src rfl⟩
  case endLoans xs => cases ran; exact seen.clear xs
  case move src dst =>
    obtain ⟨v,read,done⟩ := Result.bind_ok ran
    cases done
    exact (seen.put src (f := .vacant) rfl).put dst ((source_slot read) ▸ seen.slot src)
  case drop i =>
    obtain ⟨_,_,done⟩ := Result.bind_ok ran
    cases done
    exact seen.put i rfl
  case bin fn dst x y =>
    obtain ⟨_,_,next⟩ := Result.bind_ok ran
    obtain ⟨_,_,done⟩ := Result.bind_ok next
    cases done
    exact seen.put dst (Fact.stored .word)
  all_goals
    obtain ⟨v,_,done⟩ := Result.bind_ok ran
    first | cases done; exact seen.put _ (Fact.stored .word) | obtain ⟨_,_⟩ := v; cases done; exact seen.put _ (Fact.stored .word)


def transfers (rs : List Record) (a : Facts) (typed : Nat → Layout) (op : Op) : Option Edges :=
  dense rs a typed op <|> slices rs a typed op <|> copies rs a op <|> variants rs a op <|> compact rs a op <|> host rs a op <|> objects rs a typed op

def primitive (rs : List Record) (d : Proc) (a : Facts) (op : Op) : Option Edges :=
  let typed := fun i => layout rs (Check.slotAt d i).ty
  simple d a op <|> projection rs a typed op <|> aggregate rs a typed op <|> storage rs a typed op <|> sparse rs a op <|> octets a op <|> growth a op <|> transfers rs a typed op

theorem chose {x y : Option Edges} (found : (x <|> y) = some item) :
    x = some item ∨ y = some item := by
  cases x <;> simp_all

theorem transfers_sound (seen : Matches records args a s)
    (ran : runOp policy s mem op = .ok out) (known : transfers records a typed op = some edges) :
    Handled records args s mem out edges := by
  rcases chose known with h | h
  · exact dense_sound seen ran h
  rcases chose h with h | h
  · exact slices_sound seen ran h
  rcases chose h with h | h
  · exact copies_sound seen ran h
  rcases chose h with h | h
  · exact variants_sound seen ran h
  rcases chose h with h | h
  · exact compact_sound seen ran h
  rcases chose h with h | h
  · exact host_sound seen ran h
  · exact objects_sound seen ran h

theorem unpack_size (seen : Matches records args a s)
    (known : primitive records d a (.unpack src ids) = some edges)
    (held : liveAt s src = .ok (.record vs)) : ids.length = vs.length := by
  simp only [primitive,simple,projection,aggregate,storage,sparse,octets,growth,transfers,dense,slices,copies,variants,compact,host,objects] at known
  split at known <;> try contradiction
  rename_i ts ty
  split at known <;> try contradiction
  have product := seen.value (shape := .product ts) (.inr ty) held
  cases product
  omega

theorem primitive_sound (seen : Matches records args a s)
    (ran : runOp policy s mem op = .ok out) (known : primitive records d a op = some edges) :
    edges.observed records args out := by
  rcases chose known with h | h
  · exact simple_sound seen ran h
  rcases chose h with h | h
  · exact projection_sound seen ran h
  rcases chose h with h | h
  · exact aggregate_sound seen ran h
  rcases chose h with h | h
  · exact storage_sound seen ran h
  rcases chose h with h | h
  · exact sparse_sound seen ran h
  rcases chose h with h | h
  · exact octets_sound seen ran h
  rcases chose h with h | h
  · exact growth_sound seen ran h
  · exact (transfers_sound seen ran h).next

end Vive.Core.Reference.FrameOccupancy.Composition
