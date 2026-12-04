-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Headers.Prepared
import ViveProofs.Inference.Headers.Address

/-! Distinct procedure names keep every allocated cell reachable
    from the final parameter and result table. A later import
    fills a missing key and retains the source's own declaration. -/
namespace ViveProofs.Inference.Bodies.Setup
open Vive.Surface Vive.Surface.Elaboration Unification

open Headers (refs Segment Frame StoreOnly)
open ViveProofs.Parser (Reads reads_bind)
open Traversal (sequence)

structure Covers (q : Problem) : Prop where
  frame : Frame q.store
  present : ∀ i < q.store.size, ∃ (k : String) (f : Signature), q.signatures[k]? = some f ∧ i ∈ refs f

theorem Covers.address (h : Covers q) (lt : i < q.store.size) : ∃ a, Headers.reference q a = some i := by
  obtain ⟨k,f,found,mem⟩ := h.present i lt
  obtain ⟨p,slot⟩ := List.mem_iff_getElem?.mp mem
  exact ⟨(k,p),by simp [Headers.reference,found,slot]⟩

theorem Covers.put (h : Covers q) {k : String} (empty : q.signatures[k]? = none)
    (seg : Segment q.store z.store (refs f)) (put : z.signatures = q.signatures.insert k f) :
    Covers z := by
  refine ⟨seg.frame,?_⟩
  intro i lt
  by_cases initial : i < q.store.size
  · obtain ⟨n,g,old,seen⟩ := h.present _ initial
    have ne : k ≠ n := by rintro rfl; rw [empty] at old; cases old
    exact ⟨n,g,by simp [put,Std.HashMap.getElem?_insert,ne,old],seen⟩
  · exact ⟨k,f,by simp [put],seg.covers i (by omega) lt⟩

private theorem added (ok : Reads (registerWork w) q () z) (h : Frame q.store) :
    ∃ f, Segment q.store z.store (refs f) ∧ z.signatures = q.signatures.insert w.decl.name.text f := by
  unfold registerWork at ok
  obtain ⟨_,_,path,read⟩ := (reads_bind ..).mp ok
  cases path
  obtain ⟨f,_,slots,put⟩ := (reads_bind ..).mp read
  cases put
  obtain ⟨assigned,eq⟩ := Headers.formals_ok slots
  exact ⟨f,(assigned.layout h).1,congrArg (fun m : Std.HashMap String Signature => m.insert w.decl.name.text f) eq.signatures⟩

def names (ws : List Work) := ws.map (·.decl.name.text)
def Distinct (work : Array Work) := (names work.toList).Nodup
def Fresh (q : Problem) (ws : List Work) := ∀ k ∈ names ws, q.signatures[k]? = none

private theorem authored (ws : List Work) (ok : Reads (sequence registerWork ws) q () z)
    (distinct : (names ws).Nodup) (h : Covers q) (fresh : Fresh q ws) : Covers z := by
  induction ws generalizing q with
  | nil => cases ok; exact h
  | cons w ws ih =>
    obtain ⟨_,v,one,more⟩ := (reads_bind ..).mp ok
    obtain ⟨f,seg,put⟩ := added one h.frame
    obtain ⟨other,rest⟩ := List.nodup_cons.mp distinct
    apply ih more rest (h.put (fresh _ (.head _)) seg put)
    intro k mem
    change w.decl.name.text ∉ names ws at other
    have ne : w.decl.name.text ≠ k := fun eq => other (eq.symm ▸ mem)
    simp [put,Std.HashMap.getElem?_insert,ne,fresh k (.tail _ mem)]

private theorem supplied {k : String} (h : Covers q) (run : Reads (registerImport k f) q () z) : Covers z := by
  unfold registerImport at run
  obtain ⟨_,_,get_,run⟩ := (reads_bind ..).mp run
  cases get_
  split at run
  · cases run; exact h
  rename_i miss
  have off : q.signatures[k]? = none := by simpa [Std.HashMap.contains_eq_isSome_getElem?] using miss
  obtain ⟨sig,_,read,put⟩ := (reads_bind ..).mp run
  cases put
  obtain ⟨slots,table⟩ := Headers.importedFormals_ok read
  exact h.put off (slots.layout h.frame).1 (congrArg (fun m : Std.HashMap String Signature => m.insert k sig) table.signatures)

private theorem imports (ok : Reads (sequence Headers.registerItem xs) q () z) (src : Covers q) : Covers z := by
  induction xs generalizing q with
  | nil => cases ok; exact src
  | cons x xs ih =>
    obtain ⟨_,v,read,rest⟩ := (reads_bind ..).mp ok
    exact ih rest (supplied src read)

theorem covered (ok : prepare work env ext ts = .ok checker) (distinct : Distinct work) : Covers checker.problem := by
  unfold prepare at ok
  obtain ⟨⟨_,q⟩,load,out⟩ := Vive.Core.Result.bind_ok ok
  cases Except.ok.inj out
  let initial := Headers.start env ext ts
  have read : Reads (registerSignatures work) initial () q := ViveProofs.Parser.finish_iff.mp load
  rw [Headers.register_series] at read
  obtain ⟨_,_,get_,rest⟩ := (reads_bind ..).mp read
  cases get_
  obtain ⟨_,v,locals,sigs⟩ := (reads_bind ..).mp rest
  exact imports sigs (authored _ locals distinct ⟨Headers.empty_frame,fun _ a => (Nat.not_lt_zero _ a).elim⟩
    (fun _ _ => Std.HashMap.getElem?_empty))

theorem bound (s : Store) (answer : (s.typeOf i).1 = some t) : i < s.size := by
  by_cases no : i < s.size
  · exact no
  have off : ¬ i < s.forest.nodes.size := no
  have root : Fixed s.forest.nodes i := by simp [Fixed,parent,cell,off]
  unfold Store.typeOf Store.root at answer
  dsimp only at answer
  rw [(s.forest.find i).trace.types,(s.forest.find i).trace.source.unique (.root root)] at answer
  simp [cell,off] at answer

end ViveProofs.Inference.Bodies.Setup
