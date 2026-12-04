-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Indexed.Views.Serial

/-! Pair each subscript in the source expression with the concrete
    value evaluated at its own lexical boundary. The visits are
    separated by nonempty effect histories in source order. -/
namespace Vive.Compiler.Correspondence.Framed.Indexed.Views
open Core Reference
open Frame.Order.Serial (Visit Entry Stack)

structure Sample (σ : Type) where
  input : Index
  visit : Visit σ
  number : UInt64

def Sample.step (x : Sample σ) := (x.number.toNat,x.input.fields)

def Sample.actual (p : Frame.Order.Program) (policy : RunPolicy) (oracle : Provider.Oracle σ)
    (worker : Entry σ) (x : Sample σ) :=
  x.visit.here p policy oracle worker x.input.value.ready ∧ readArg x.visit.slots x.input.value.value = .ok x.number

def Samples (p : Frame.Order.Program) (policy : RunPolicy) (oracle : Provider.Oracle σ)
    (worker : Entry σ) (xs : List (Sample σ)) :=
  (∀ x ∈ xs, x.actual p policy oracle worker) ∧
    xs.Pairwise (fun x y => Visit.Before p.graph policy oracle x.visit y.visit)

variable {σ : Type} {p : Frame.Order.Program} {policy : RunPolicy} {oracle : Provider.Oracle σ}
  {worker root : Entry σ} {first : Index} {rest : List Index} {old finish : Visit σ} {x : Sample σ}

theorem Sample.actual.prefix (seen : x.actual p policy oracle worker) (saved : Stack p.graph policy oracle root worker ks) :
    Provider.Prefix p.graph policy oracle root.proc root.args root.mem root.host
      ⟨worker.proc,x.visit.pc,x.visit.slots⟩ ks x.visit.mem x.visit.host := by
  have act := seen.1.active
  exact act.actual.extend act.effects saved.entered

private theorem Samples.one (a : x.actual p policy oracle worker) : Samples p policy oracle worker [x] :=
  ⟨by simpa,by simp⟩

private theorem Samples.add (ys : Samples p policy oracle worker (y::tail_))
    (a : x.actual p policy oracle worker) (earlier : Visit.Before p.graph policy oracle x.visit y.visit) :
    Samples p policy oracle worker (x::y::tail_) := by
  refine ⟨List.forall_mem_cons.mpr ⟨a,ys.1⟩,List.pairwise_cons.mpr ⟨?_,ys.2⟩⟩
  rintro z hz
  rcases List.mem_cons.mp hz with eq | seen
  · cases eq; exact earlier
  · exact earlier.trans ((List.pairwise_cons.mp ys.2).1 z seen)

theorem Trace.unpack (trail : Trace p policy oracle worker stop (key first) (keys first rest key) old k vals finish) :
    ∃ tail_ : List (Sample σ), tail_.map Sample.input = rest ∧ vals = places first.fields (tail_.map Sample.step) ∧
      Samples p policy oracle worker (⟨first,old,k⟩::tail_) := by
  induction rest generalizing first old k vals with
  | nil =>
    have seen : Sample.actual p policy oracle worker ⟨first,old,k⟩ := trail.start
    refine ⟨[],rfl,?_,Samples.one seen⟩
    simp only [keys,List.map_nil,places] at trail ⊢
    split at trail <;> rename_i empty <;> simp only [empty,Bool.false_eq_true,↓reduceIte]
    · cases trail; rfl
    · cases trail with
      | then_ _ _ _ rest => cases rest; rfl
  | cons i xs ih =>
    change Trace _ _ _ _ _ _ (⟨first.fields,some (key i)⟩::keys i xs key) _ _ _ _ at trail
    cases trail with
    | then_ here pos ordered more =>
      obtain ⟨tail_,src,selected,seen⟩ := ih (first:=i) more
      refine ⟨⟨i,_,_⟩::tail_,by simp [src],?_,seen.add ⟨here,pos⟩ ordered⟩
      rw [selected]
      rfl

def Selection.head (sel : Selection σ) (r : Request) := Sample.mk r.first sel.prior sel.index

/-- The array indices and field names used to interpret the first
    row are exactly those in the original expression. -/
theorem Lookup.authored {site : Query} (loc : Located site p worker.proc r) (h : Lookup p policy oracle worker r c sel finish) :
    ∃ tail_ : List (Sample σ), let all := sel.head r::tail_
      all.map (·.input.expr) = site.path.coordinates ∧ all.map (·.input.fields) = site.path.selectors ∧
      sel.parts = places r.first.fields (tail_.map Sample.step) ∧
      (∀ x ∈ all, x.input.coordinate.Known p.script x.input.value) ∧ Samples p policy oracle worker all := by
  obtain ⟨rest,order,vals,seen⟩ := h.trail.unpack
  have same : (sel.head r::rest).map Sample.input = r.indices := by simp [Selection.head,Request.indices,order]
  obtain ⟨positions,names⟩ := loc.syntax
  rw [←same,List.map_map] at positions names
  exact ⟨rest,positions,names,vals,fun x mem => loc.coords x.input (same ▸ List.mem_map.mpr ⟨x,mem,rfl⟩),seen⟩

end Vive.Compiler.Correspondence.Framed.Indexed.Views
