-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Indexed.Subscripts
import Vive.Compiler.Correspondence.Joint

/-! Pair each subscript in the source expression with the concrete
    value evaluated at its own lexical boundary. The visits are
    separated by nonempty effect histories in source order. -/
namespace Vive.Compiler.Correspondence.Framed.Indexed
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

theorem Samples.one (a : x.actual p policy oracle worker) : Samples p policy oracle worker [x] :=
  ⟨by simpa,by simp⟩

theorem Samples.add (ys : Samples p policy oracle worker (y::tail_))
    (a : x.actual p policy oracle worker) (earlier : Visit.Before p.graph policy oracle x.visit y.visit) :
    Samples p policy oracle worker (x::y::tail_) := by
  refine ⟨List.forall_mem_cons.mpr ⟨a,ys.1⟩,List.pairwise_cons.mpr ⟨?_,ys.2⟩⟩
  rintro z hz
  rcases List.mem_cons.mp hz with eq | seen
  · cases eq; exact earlier
  · exact earlier.trans ((List.pairwise_cons.mp ys.2).1 z seen)

theorem Samples.head (ys : Samples p policy oracle worker (x::tail_)) : x.actual p policy oracle worker :=
  ys.1 _ (List.mem_cons_self ..)

theorem Subscripts.Ordered.authored {labels : List (Sample σ)} (ok : Ordered x_ p q r)
    (same : labels.map Sample.input = r.indices) :
    labels.map (·.input.expr) = x_.path.coordinates ∧ labels.map (·.input.fields) = x_.path.selectors ∧
      ∀ sample ∈ labels, sample.input.coordinate.Known p.script sample.input.value := by
  obtain ⟨positions,names⟩ := ok.syntax
  rw [←same,List.map_map] at positions names
  exact ⟨positions,names,fun x mem => ok.coords x.input (same ▸ List.mem_map.mpr ⟨x,mem,rfl⟩)⟩

end Vive.Compiler.Correspondence.Framed.Indexed
