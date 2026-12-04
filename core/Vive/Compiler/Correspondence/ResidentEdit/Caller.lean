-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.ResidentEdit.Typed

/-! Replace a physical call to a resident adapter by its public
    behavior. Restoring the public prefix reconstructs exactly the
    caller that would resume with the complete private return frame. -/
namespace Vive.Compiler.Correspondence.ResidentEdit
open Core Reference FrameOccupancy

private theorem get (args : Slots) (inside : i < n) : (args.toList.take n).toArray[i]! = args[i]! := by
  simp only [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,List.getElem?_toArray,List.getElem?_take,inside,
    ↓reduceIte,Array.getElem?_toList]

private theorem restore (s vals : Slots) (args : List Nat) (n : Nat) (bound : args.length ≤ n) :
    restoreArgs s args (vals.toList.take n).toArray = restoreArgs s args vals := by
  have assign (s : Slots) (ps : List (Nat×Nat)) (ok : ∀ p ∈ ps, p.2 < n) :
      ps.foldl (fun t (i,j) => t.set! i (vals.toList.take n).toArray[j]!) s =
        ps.foldl (fun t (i,j) => t.set! i vals[j]!) s := by
    induction ps generalizing s with
    | nil => rfl
    | cons p ps ih =>
      obtain ⟨i,j⟩ := p
      obtain ⟨head,tail_⟩ := List.forall_mem_cons.mp ok
      simp only [List.foldl_cons]
      rw [get vals head]
      exact ih _ tail_
  apply assign
  intro p mem
  exact Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp mem)).1 bound

private theorem projected {args : List Nat} (bound : args.length ≤ n) (reply : Machine.Stop) :
    Provider.Continues p policy oracle (Provider.save f args [] yes no) ks (publicStop n reply) m h out final k =
      Provider.Continues p policy oracle (Provider.save f args [] yes no) ks reply m h out final k := by
  cases reply with
  | fault => rfl
  | returned =>
    simp only [publicStop,Provider.Continues,Provider.save,ParallelReturn.resumeCaller,restoreParents,List.foldl_nil]
    rw [restore _ _ _ _ bound]

variable {k : Kind} {n : Nat} {f : Machine.Frame} {oracle : Provider.Oracle σ}

private theorem supplied {args : List Nat} {vals : Slots} (ready : prepareCall f.slots args [] = .ok (some (vals,[]))) :
    args.length = vals.size := by
  change Except.ok (some ((args.map fun i => f.slots[i]!).toArray,[])) = _ at ready
  have same := (Prod.mk.inj (Option.some.inj (Except.ok.inj ready))).1
  rw [←same]
  simp

theorem Worker.invocation (w : Worker k n p q) (x : Input) (kind : x.owner.kind = k) (valid : x.owner.Well)
    (site : f.proc.code[f.pc]? = some (.step (.call name ts args []) yes no))
    (prep : prepareCall f.slots args [] = .ok (some (x.args n,[])))
    (found : p.findProc? name = some q) (ordinary : q.decl.nativeLeaf = none)
    (cert : Composition.Certificate source p name hosted) (inputs : Composition.Inputs p.records q.decl (x.args n))
    (supply : Provider.Supplies p oracle (Composition.Supply p.records)) :
    Provider.Execution p x.policy oracle f stack x.mem host result mem final ↔
      ∃ reply mid observed, w.behavior x kind valid oracle host reply mid observed ∧
        Provider.Continues p x.policy oracle (Provider.save f args [] yes no) stack reply mid observed result mem final := by
  have local_ : Machine.findProc p name = .ok q := by rw [Machine.findProc,found]
  have covered : args.length ≤ (x.args n).size := Nat.le_of_eq (supplied prep)
  rw [Provider.Execution.invoked site prep local_]
  simp only [Provider.Invocation,ordinary,←w.correct x kind valid cert found inputs supply]
  constructor
  · rintro ⟨reply,mid,obs,run,next⟩
    refine ⟨_,mid,obs,⟨_,run,rfl⟩,?_⟩
    rw [projected covered]; exact next
  · rintro ⟨_,mid,obs,⟨reply,run,rfl⟩,next⟩
    rw [projected covered] at next
    exact ⟨reply,mid,obs,run,next⟩

/-- At a reached source caller, the enclosing graph's certificate
    supplies the wrapper's own frame and argument typing. -/
theorem Worker.atCall {entry : String} (w : Worker k n p q) (x : Input) (kind : x.owner.kind = k) (valid : x.owner.Well)
    (site : f.proc.code[f.pc]? = some (.step (.call name ts args []) yes no))
    (prep : prepareCall f.slots args [] = .ok (some (x.args n,[])))
    (found : p.findProc? name = some q) (ordinary : q.decl.nativeLeaf = none)
    (cert : Composition.Certificate source p entry hosted) (resolved : p.findProc? entry = some root)
    (inputs : Composition.Inputs p.records root.decl initial) (supply : Provider.Supplies p oracle (Composition.Supply p.records))
    (at_ : Provider.Current p x.policy (Composition.Supply p.records) root (entrySlots root initial) f stack) :
    Provider.Execution p x.policy oracle f stack x.mem host result mem final ↔
      ∃ reply mid observed, w.behavior x kind valid oracle host reply mid observed ∧
        Provider.Continues p x.policy oracle (Provider.save f args [] yes no) stack reply mid observed result mem final := by
  have local_ : Machine.findProc p name = .ok q := by rw [Machine.findProc,found]
  obtain ⟨child⟩ := cert.forChild resolved inputs at_ site found (by simp [ordinary])
  have supplied_ := cert.called resolved inputs at_ site local_ prep
  exact w.invocation x kind valid site prep found ordinary child supplied_.typed supply

end Vive.Compiler.Correspondence.ResidentEdit
