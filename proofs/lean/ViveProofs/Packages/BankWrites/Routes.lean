-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Associations.Map
import ViveProofs.Packages.BankWrites.Masks

/-! A forwarding step uses the selected implementation's indexed
    formal. Concrete type arguments substitute into its outbound
    calls. With no generic formals, the reachable inventory is finite. -/
namespace ViveProofs.Packages.BankWrites
open Vive.Core BankEffects

abbrev Procedures := Std.HashMap String CheckedProc

def instantiate (vs : List (String × Ty)) (child : Formal) : Formal :=
  (ProcInstance.ofCall child.1.name child.1.types vs,child.2)

def Route (methods : MethodTable) (procs : Procedures) (k : Formal) (children : List Formal) :=
  ∃ inst q rows xs, methods.select k.1 = .ok inst ∧ procs[inst.name]? = some q ∧
    uses q = .ok rows ∧ rows[k.2]? = some (.ok xs) ∧
    children = xs.map (instantiate (q.decl.params.zip inst.types))

private theorem found {rs : Array (Result (List Formal))} {i : Nat}
    (read : (rs[i]!).mapError msg = .ok xs) : rs[i]? = some (.ok xs) := by
  by_cases bound : i < rs.size
  · rw [getElem!_pos rs i bound] at read
    cases e : rs[i] <;> rw [e] at read <;> cases read
    exact Array.getElem?_eq_some_iff.mpr ⟨bound,e⟩
  · rw [getElem!_neg rs i bound] at read
    cases read

theorem route_iff : forwarding methods (index procs) key = .ok children ↔ Route methods procs key children := by
  obtain ⟨call,i⟩ := key
  unfold forwarding
  constructor
  · intro hit
    obtain ⟨inst,sel,hit⟩ := Result.bind_ok hit
    rw [index,Vive.Analysis.Associations.lookup_map] at hit
    cases read : procs[inst.name]? <;> rw [read] at hit
    · contradiction
    rename_i q
    obtain ⟨rows,ran,hit⟩ := Result.bind_ok hit
    obtain ⟨xs,val,done⟩ := Result.bind_ok hit
    exact ⟨inst,q,rows,xs,sel,read,ran,found val,Except.ok.inj done.symm⟩
  · rintro ⟨inst,q,rows,xs,sel,read,ran,has,rfl⟩
    obtain ⟨lim,at_⟩ := Array.getElem?_eq_some_iff.mp has
    have entry : rows[i]! = .ok xs := by rw [getElem!_pos rows i lim,at_]
    simp only [sel,index,Vive.Analysis.Associations.lookup_map,read,bind,Except.bind]
    change ((uses q) >>= _) = _
    rw [ran]
    simp only [bind,Except.bind,entry,Except.mapError,pure,Except.pure]
    rfl

theorem next_iff : outgoing p procs k = some xs ↔ conditional p.methods (index procs) k = false ∧ Route p.methods procs k xs := by
  unfold outgoing next?
  rw [←route_iff]
  cases conditional p.methods (index procs) k <;> cases forwarding p.methods (index procs) k <;> simp [Except.toOption]

def Concrete (procs : Procedures) := ∀ (name : String) q, procs[name]? = some q → q.decl.params = []

private def possible (q : CheckedProc) :=
  ((uses q).toOption.getD #[]).toList.flatMap fun slot => (slot.toOption.getD []).map (instantiate [])

private theorem targets (concrete : Concrete procs) (hop : Forward (outgoing p procs) i k) :
    k ∈ procs.toList.flatMap (possible ·.2) := by
  unfold Forward at hop
  cases x : outgoing p procs i <;> simp only [x,Option.getD_some,Option.getD_none,List.not_mem_nil] at hop
  obtain ⟨_,inst,q,rows,vs,_,read,run,hit,eq⟩ := next_iff.mp x
  rw [eq,concrete _ _ read,List.zip_nil_left] at hop
  refine List.mem_flatMap.mpr ⟨(inst.name,q),Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr read,?_⟩
  simp only [possible,run,Except.toOption,Option.getD_some]
  have item : Except.ok vs ∈ rows.toList := List.mem_of_getElem? (by simpa only [Array.getElem?_toList] using hit)
  exact List.mem_flatMap.mpr ⟨_,item,hop⟩

theorem Concrete.finite (h : Concrete procs) (roots) : Finite roots (outgoing p procs) :=
  ⟨roots ++ procs.toList.flatMap (possible ·.2),fun {_} m => List.mem_append_left _ m,
    fun _ _ _ hop => List.mem_append_right _ (targets h hop)⟩

/-- The emitted write masks always resolve with a concrete procedure
    table. The proof also handles recursive forwarding cycles. -/
theorem Concrete.finishes (h : Concrete procs) (p) (banked) :
    ∃ out, byteBankWrites p procs banked = .ok out := (admits _ _ _).mpr (h.finite _)

end ViveProofs.Packages.BankWrites
