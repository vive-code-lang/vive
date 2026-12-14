-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Adapter.Payload
import Vive.Core.Reference.Library.Adapter.Reader

/-! Follow operations on named fields and temporary references. Individual
    library readers supply only their storage-specific primitives. -/
namespace Vive.Core.Reference.Library.Adapter
variable {W V : Type}

/-- Read the recorded live count from direct or borrowed indexed storage. -/
inductive IndexedLength : Value → UInt64 → Prop where
  | direct : IndexedLength (.indexed count cells) count.toUInt64
  | borrowed : IndexedLength (.reference (.indexed count cells)) count.toUInt64

private theorem IndexedLength.read (shape : IndexedLength v len) (src : liveAt slots i = .ok v) :
    runOp policy slots mem (.slen dst i) = .ok ⟨true,slots.set! dst (word len),mem⟩ := by
  cases shape <;> simp only [runOp,readIndexed,src,bind,Except.bind,pure,Except.pure] <;> rfl

@[inline] def Template.indexedLength? [DecidableEq V] {e : World I W V} (s : Template W V) (row : V) (len : W)
    (shape : ∀ x, IndexedLength ((e x).object row) ((e x).scalar len)) :
    Option (Effect e (.slen dst i) s m) :=
  if h : s.object? i = some row then
    some ⟨true,s.set! dst (.word (.ref len)),m,fun x => by
      dsimp only; rw [Env.put]; exact (shape x).read ((e x).held h)⟩
  else none

private def Structured.write (s : Structured W V) (is : List Nat) (ps : List (Payload W V)) :=
  (is.zip ps).foldl (fun t (i,p) => t.set! i p.symbol) s

private theorem Structured.writes (s : Structured W V) (e : Env W V) (is : List Nat) (ps : List (Payload W V)) :
    e.structured.slots (s.write is ps) =
      (is.zip (ps.map (Payload.value e))).foldl (fun t (i,v) => t.set! i (some v)) (e.structured.slots s) := by
  induction is generalizing ps s with
  | nil => rfl
  | cons i is ih =>
    cases ps with
    | nil => rfl
    | cons p ps =>
      change e.structured.slots (Structured.write _ is ps) = _
      rw [ih,Env.put,Payload.render]; rfl

private theorem Structured.collect (s : Structured W V) (e : Env W V) (is : List Nat)
    (h : is.mapM s.slot = some ps) : is.mapM (liveAt (e.structured.slots s)) = .ok (ps.map (Payload.value e)) := by
  induction is generalizing ps with
  | nil => cases h; rfl
  | cons i is ih =>
    simp only [List.mapM_cons,bind,Option.bind] at h
    split at h <;> try contradiction
    rename_i p head
    dsimp only at h
    split at h <;> try contradiction
    rename_i rest tail
    cases h
    simp only [List.mapM_cons,Structured.live e head,ih tail,bind,Except.bind,pure,Except.pure,List.map_cons]

def Structured.read (s : Structured W V) (src : Nat) (path : PlacePath) :
    Option {p // s.place src path = some p} :=
  match s.place src path with
  | none => none
  | some p => some ⟨p,rfl⟩

variable {I : Type}
abbrev World.structured (env : World I W V) := fun x => (env x).structured

def structured? (e : World I W V) (op : Op) (s : Structured W V) (m : Nat) :
    Option (Effect e.structured op s m) := match op with
  | .borrow dst src path => do
    let ⟨payload,h⟩ ← s.read src path
    return ⟨true,s.set! dst (.object (.ref payload)),m,fun x => by
      simp only [World.structured,runOp,s.project (e x) h,Env.put,bind,Except.bind,pure,Except.pure]; rfl⟩
  | .scalar dst (.project src path) => do
    let ⟨payload,h⟩ ← s.read src path
    return ⟨true,s.set! dst payload.symbol,m,fun x => by
      simp only [World.structured,runOp,scalarResult,s.project (e x) h,Env.put,Payload.render,
        bind,Except.bind,pure,Except.pure]⟩
  | .scalar dst (.copy src) => match h : s.slot src with
    | some payload => some ⟨true,s.set! dst payload.symbol,m,fun x => by
        simp only [World.structured,runOp,scalarResult,Structured.live (e x) h,Env.put,
          Payload.render,bind,Except.bind,pure,Except.pure]⟩
    | none => none
  | .drop i => match h : s.slot i with
    | some val =>
      if inert : val.inert then some ⟨true,s.set! i .vacant,m,fun x => by
        simp only [World.structured,runOp,Structured.live (e x) h,Payload.discard (e x) val inert,
          Env.put,Env.value,bind,Except.bind,pure,Except.pure]⟩
      else none
    | none => none
  | .endLoans loans => some ⟨true,s.clear loans,m,fun x => by
      simp only [runOp,Env.clear,pure,Except.pure]; rfl⟩
  | .clear i => some ⟨true,s.set! i .vacant,m,fun x => by
      simp only [runOp,Env.put,Env.value,pure,Except.pure]⟩
  | .unpack src is => match h : s.slot src with
    | some (.record fs) => some ⟨true,Structured.write (s.set! src .vacant) is fs.list,m,fun x => by
        simp only [World.structured,runOp,Structured.live (e x) h,Payload.value,Fields.mapped,Structured.writes,
          Env.put,Env.value,bind,Except.bind,pure,Except.pure]⟩
    | _ => none
  | .caseOf src tag is false => match h : s.slot src with
    | some (.record (.cons (.word (.lit value)) fs)) =>
      let matched := value.toNat == tag
      let out := if matched then Structured.write (s.set! src .vacant) is fs.list else s
      some ⟨matched,out,m,fun x => by
        have got : variantAt ((e x).structured.slots s) src false = .ok (value.toNat,fs.values (e x)) := by
          simp only [variantAt,Structured.live (e x) h,Payload.value,Fields.values,Env.number,
            Bool.false_eq_true,↓reduceIte,bind,Except.bind,pure,Except.pure]
        simp only [World.structured,runOp,got,bind,Except.bind,pure,Except.pure,Bool.false_eq_true,↓reduceIte]
        unfold out matched
        by_cases eq : value.toNat = tag
        · simp [eq,Structured.writes,Fields.mapped,Env.put,Env.value,-Array.set!_eq_setIfInBounds]
        · simp [eq]⟩
    | _ => none
  | .inject dst tag is => match h : is.mapM s.slot with
    | none => none
    | some ps =>
      let v := Payload.tuple (.word (.lit tag.toUInt64) :: ps)
      some ⟨true,(s.clear is).set! dst v.symbol,m,fun x => by
        simp only [World.structured,runOp,s.collect (e x) is h,Env.put,Env.clear,Payload.render,v,
          Payload.value_tuple,bind,Except.bind,pure,Except.pure]; rfl⟩
  | .pack dst is => match h : is.mapM s.slot with
    | none => none
    | some ps => some ⟨true,(s.clear is).set! dst (Payload.tuple ps).symbol,m,fun x => by
        simp only [World.structured,runOp,s.collect (e x) is h,Env.put,Env.clear,Payload.render,Payload.value_tuple,
          bind,Except.bind,pure,Except.pure]; rfl⟩
  | _ => none

end Vive.Core.Reference.Library.Adapter
