-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Symbol
import Vive.Core.KeyLower.Rechecked
import ViveProofs.Diagnostics.Clone.Image
import ViveProofs.Diagnostics.KeySources.Library

/-! A package symbol starts with v and contains only identifier characters.
    Rechecking creates helper symbols with a distinct first character or
    decorates a lexical name with an at sign. -/
namespace ViveProofs.Packages.NativeWorkers
open Vive.Core KeyLower Vive.Compiler.Package
open Diagnostics

def Unassigned (named : Providers.Named) (n : String) := ∀ i, ¬Identifies named n i

/-- No unassigned declaration shadows a source instance's object symbol. -/
def Disjoint (g : Checked) (named : Providers.Named) (xs : List Assignment) :=
  ∀ q ∈ g.procs, Unassigned named q.decl.name → ∀ a ∈ xs, q.decl.name ≠ a.symbol

private def Possible (s : String) := s.toList.head? = some 'v' ∧ '@' ∉ s.toList

private theorem possible (rs : List Record) (q : CheckedProc) (i : ProcInstance) (ps : List String) :
    Possible (workerSymbol rs q i ps) := by
  refine ⟨rfl,?_⟩
  intro mem
  unfold workerSymbol at mem
  change '@' ∈ "vive_pkg_".toList ++ _ at mem
  rcases List.mem_append.mp mem with prefix_ | suffix_
  · exact (by decide : '@' ∉ "vive_pkg_".toList) prefix_
  let xs := q.decl.linkageOrigin.getD q.decl.origin :: i.name :: (i.types.flatMap (typeComponents rs) ++ ps)
  have ok := Wire.Component.joined_alphabet (xs := xs) suffix_
  rcases ok with h|h <;> contradiction

private theorem decorated (a b : String) : ¬ Possible (a ++ "@" ++ b) := by
  intro h
  apply h.2
  change '@' ∈ (a.toList ++ ['@']) ++ b.toList
  simp

private theorem internal_ (root suffix_ : String) : ¬ Possible (freshPrefix root ++ suffix_) := by
  obtain ⟨n,shape,_⟩ := Naming.shortest root
  rw [shape]
  rintro ⟨bad,_⟩
  change some '_' = some 'v' at bad
  contradiction

private theorem derived {r : KeySources.Request} (d : KeySources.Derived src rs symbol helpers r proc) :
    proc.name = symbol r.1 r.2 := by
  cases d with
  | template => rfl
  | owned => unfold Keys.owned; dsimp only [Id.run,pure,bind,Id.instMonad]; repeat' first | rfl | split
  | integer => unfold Keys.integerTraversal; dsimp only [Id.run,pure,bind,Id.instMonad]; repeat' first | rfl | split
  | record _ _ _ hit =>
    have sym := List.find?_some hit
    simp only [beq_iff_eq] at sym
    unfold Keys.recordTraversal
    rw [←sym]
    dsimp only [Id.run,pure,bind,Id.instMonad]
    repeat' first | rfl | split

private theorem initial (built : ConcreteImage.build p root all requestList .shared = .ok img)
    (m : q ∈ img.program.procs) (has : Possible q.name) : ∃ i, (i,q.name) ∈ img.named := by
  obtain ⟨copies,helpers,procs,ids,run⟩ := Clone.image built
  rw [procs,List.mem_append] at m
  rcases m with src|other
  · obtain ⟨j,h,eq⟩ := List.mem_iff_getElem.mp src
    have bound : j < img.named.length := by rw [←ids.1]; exact h
    let x := img.named[j]
    obtain ⟨_,_,_,at_,sym,_⟩ := ids.2 j x.1 x.2 (getElem?_pos _ j bound)
    rw [getElem?_pos _ j h,eq,Option.some.injEq] at at_
    rw [at_,sym]
    exact ⟨x.1,List.getElem_mem _⟩
  have keys : img.keyName = keySymbol root requestList := by
    obtain ⟨_,_,rest⟩ := Result.bind_ok built
    obtain ⟨_,_,done⟩ := Result.bind_ok rest
    cases done; rfl
  rcases KeySources.generated run with ⟨_,rfl⟩|⟨_,_,gen⟩
  · cases other
  rcases gen.member other with ⟨_,_,item⟩|⟨d,_,rfl⟩
  · rw [derived item,keys,keySymbol] at has
    simp only [String.append_assoc] at has
    exact (internal_ root _ has).elim
  change Possible (helperSymbol root d.name) at has
  simp only [helperSymbol,String.append_assoc] at has
  exact (internal_ root _ has).elim

private theorem installed (done : ProcedureScope.bind ds false = .ok s) (mem : q ∈ s.procs)
    (ok : Possible q.name) : ∃ d ∈ ds, d.name = q.name := by
  rw [(ProcedureScope.bind_lexical done).ordered] at mem
  obtain ⟨d,m,rfl⟩ := List.mem_map.mp mem
  refine ⟨d,m,?_⟩
  have ord : d ∈ ds.zipIdx.map Prod.fst := by simpa using m
  obtain ⟨⟨x,i⟩,idx,rfl⟩ := List.mem_map.mp ord
  obtain ⟨_,_,_,eq⟩ := ProcedureScope.installed_eq done
  rw [eq _ _ idx] at ok ⊢
  unfold ProcedureScope.assignName at ok ⊢
  simp only [Bool.false_and,Bool.false_eq_true,↓reduceIte] at ok ⊢
  split at ok <;> rename_i k
  · change Possible (x.name ++ "@" ++ toString i ++ "") at ok
    rw [String.append_empty] at ok
    exact (decorated _ _ ok).elim
  rw [if_neg k]

private theorem source (run : Admission.bindBodies input true {} none = .ok b) (mem : q ∈ b.source.procs)
    (ok : Possible q.name) : ∃ d ∈ input.procs, d.name = q.name := by
  obtain ⟨t⟩ := Admission.scope_trace run
  obtain ⟨e,hit,published⟩ := t.owned mem
  have same : e.name = q.name := by
    cases published with
    | ordinary _ shape => rw [shape]
    | family _ _ made chose =>
      obtain ⟨_,_,_,_,rfl,l,r⟩ := FloatFamilies.materialized _ _ _ made
      simp only [List.mem_cons,List.not_mem_nil,or_false] at chose
      rcases chose with rfl|rfl
      · rw [l.instanceName] at ok
        exact (decorated _ _ ok).elim
      · rw [r.instanceName] at ok
        exact (decorated _ _ ok).elim
  have bind_ := t.bind
  rw [t.rechecked.1] at bind_
  obtain ⟨c,mc,cs⟩ := installed bind_ hit (same.symm ▸ ok)
  obtain ⟨a,ma,shape⟩ := Check.parallel_origin t.providers c mc
  have ac : a.name = c.name := by
    cases shape with
    | body h => rw [h]
    | forward _ _ _ _ _ first =>
      rw [cs,same,ok.1] at first
      contradiction
  obtain ⟨d,md,done⟩ := Result.mapM_produced t.expand ma
  exact ⟨d,md,(rechecking_name done).symm.trans (ac.trans (cs.trans same))⟩

private theorem pruned (made : ConcreteImage.build p root all requestList .shared = .ok img) (done : img.recheck = .ok z)
    (h : Pruned z g) (mem : q ∈ g.procs) (ok : Possible q.decl.name) : ∃ i, (i,q.decl.name) ∈ img.named := by
  obtain ⟨a,ma,shape⟩ := h.worker mem
  have eq := congrArg (fun v : CheckedProc => v.decl.name) shape.unhide
  change q.decl.name = a.decl.name at eq
  obtain ⟨o,run⟩ := img.recheck_bodies done
  have present := List.mem_map_of_mem (f := fun v : CheckedProc => v.decl.name) ma
  change a.decl.name ∈ z.procs.map (·.decl.name) at present
  rw [run.names,←eq] at present
  obtain ⟨b,body,src,_⟩ := run.bound
  rw [←src] at present
  obtain ⟨d,md,same⟩ := List.mem_map.mp present
  obtain ⟨orig,member,id_⟩ := source body md (same.symm ▸ ok)
  rw [←same,←id_] at ok ⊢
  exact initial made member ok

private theorem local_instance {p : Checked} (run : p.specializeRoots roots .shared = .ok (graph,ids))
    (mem : q ∈ graph.procs) (ok : Possible q.decl.name) : ∃ i, Identifies ids q.decl.name i := by
  cases roots with
  | nil => cases run; cases mem
  | cons n ns =>
    obtain ⟨_,_,run⟩ := Result.bind_ok run
    obtain ⟨_,_,run⟩ := Result.bind_ok run
    obtain ⟨src,_,run⟩ := Result.bind_ok run
    cases src with
    | some _ => cases run; exact ⟨_,.inl ⟨rfl,rfl⟩⟩
    | none =>
      rcases lowerInstances_prune run with ⟨bad,_⟩|⟨_,img,z,_,make_,read,names,cut⟩
      · contradiction
      have all_ := img.prune_workers cut
      have members : Pruned z graph := ⟨all_.1,all_.2.1,all_.2.2.1,all_.2.2.2⟩
      obtain ⟨i,inside⟩ := pruned make_ read members mem ok
      change ids = img.named at names
      exact ⟨i,.inr (names.symm ▸ inside)⟩

theorem Basis.disjoint (h : Basis p roots trust archive w g prov) : Disjoint g w.named (assignments p g w.named prov) := by
  intro q mem fresh a ma eq
  obtain ⟨_,_,name⟩ := (h.origin ma).identity
  have ok : Possible q.decl.name := by rw [eq,name]; exact possible ..
  obtain ⟨i,hit⟩ := local_instance h.selected mem ok
  exact fresh i hit

end ViveProofs.Packages.NativeWorkers
