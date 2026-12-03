-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Types.Expression
import ViveProofs.Text.Split

/-! Declaration names introduce distinct parameters. A bound may
    request a derived key or ordering, or a single float parameter.
    The key and ordering lists retain the source order. -/
namespace ViveProofs.CoreSyntax.Types
open Vive.Core
open Header (bind_iff)

def Bound (b : String) := b = "key" ∨ b = "ord" ∨ b = "float"

def Annotation (fields : List String) (name bound : String) :=
  (fields = [name] ∧ bound = "") ∨ (fields = [name,bound] ∧ Bound bound)

def Parameter (arg : String) (pair : String × String) :=
  Header.Name pair.1 ∧ reservedTypeName pair.1 = false ∧
  ∃ fields, Text.Delimited ':' arg.toList fields ∧
    Annotation (fields.map (fun s => String.mk (Text.strip s.toList))) pair.1 pair.2

private theorem source (arg : String) : Parameter arg pair ↔ Header.Name pair.1 ∧ reservedTypeName pair.1 = false ∧
    Annotation ((arg.splitOn ":").map String.trim) pair.1 pair.2 := by
  have shape (xs : List String) : Text.Delimited ':' arg.toList xs ↔ arg.splitOn ":" = xs := (Text.splitOn_iff arg ':').symm
  have trim : (fun s : String => String.mk (Text.strip s.toList)) = String.trim := funext fun s => (Text.trim s).symm
  simp only [Parameter,shape,trim]; simp

theorem parameter_iff : ProcedureName.parameter arg = .ok pair ↔ Parameter arg pair := by
  rw [source]
  cases pair with
  | mk n b =>
    simp only [ProcedureName.parameter]
    generalize (arg.splitOn ":").map String.trim = xs
    constructor
    · intro h
      split at h
      case h_1 t | h_2 t | h_3 t | h_4 t =>
        simp only [pure_bind] at h
        obtain ⟨x,id_,tail⟩ := Result.bind_ok h
        obtain ⟨valid,rfl⟩ := Header.identifier_iff.mp id_
        split at tail
        · cases tail
        · rename_i unreserved
          cases tail
          exact ⟨valid,Bool.eq_false_iff.mpr unreserved,by simp [Annotation,Bound]⟩
      next => cases h
    · rintro ⟨valid,avail,spell⟩
      have hit := Header.identifier_iff.mpr ⟨valid,rfl⟩
      rcases spell with ⟨rfl,rfl⟩ | ⟨rfl,rfl | rfl | rfl⟩ <;>
        simp [hit,avail,bind,Except.bind,pure,Except.pure]

def select (b : String) (pairs : List (String × String)) := (pairs.filter (·.2 == b)).map Prod.fst

def Roles (ps : List (String × String)) (d : ProcedureName) :=
  d.params = ps.map Prod.fst ∧ d.keyParams = select "key" ps ∧ d.orderParams = select "ord" ps ∧
    d.floatFamily = ps.any (·.2 == "float")

def Declaration (source : String) (d : ProcedureName) :=
  d.params.Nodup ∧ (d.floatFamily = true → d.params.length = 1) ∧
  ∃ args ps, Application source d.name args ∧ Each Parameter args ps ∧ Roles ps d

private theorem params_iff : args.mapM ProcedureName.parameter = .ok ps ↔ Each Parameter args ps := by
  rw [each_iff]
  exact ⟨fun h => h.imp fun _ _ _ e => parameter_iff.mp e,fun h => h.imp fun _ _ _ e => parameter_iff.mpr e⟩

theorem floating (ps : List (String × String)) : ps.any (·.2 == "float") ↔ ∃ n, (n,"float") ∈ ps := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨⟨n,b⟩,mem,h⟩
    rw [beq_iff_eq] at h
    change b = "float" at h
    exact ⟨n,h ▸ mem⟩
  · rintro ⟨n,mem⟩; exact ⟨_,mem,rfl⟩

private theorem declared (a : Application src name args) (ps : Each Parameter args binds) :
    declaredProc src = .ok d ↔ d.name = name ∧ Roles binds d ∧ d.params.Nodup ∧
      (d.floatFamily = true → d.params.length = 1) := by
  rw [declaredProc,typeApplication_iff.mpr a]
  simp only [bind,Except.bind,params_iff.mpr ps]
  simp only [Bool.and_eq_true,bne_iff_ne,decide_eq_true_eq]
  constructor
  · intro h
    split at h
    · rename_i uniq
      simp only [pure,Except.pure,Except.bind] at h
      split at h
      · cases h
      · rename_i size
        cases h
        exact ⟨rfl,⟨rfl,rfl,rfl,rfl⟩,uniq,fun f => Classical.byContradiction fun ne => size ⟨f,ne⟩⟩
    · cases h
  · cases d
    rintro ⟨rfl,⟨rfl,rfl,rfl,rfl⟩,uniq,size⟩
    have fits : ¬ (binds.any (·.2 == "float") ∧ (binds.map Prod.fst).length ≠ 1) := fun h => h.2 (size h.1)
    simp only [uniq,fits,if_true,if_false]
    rfl

theorem declaredProc_iff : declaredProc src = .ok d ↔ Declaration src d := by
  constructor
  · intro h
    have step := h
    unfold declaredProc at step
    obtain ⟨⟨name,args⟩,hit,rest⟩ := Result.bind_ok step
    obtain ⟨ps,parsed,_⟩ := Result.bind_ok rest
    have a := typeApplication_iff.mp hit
    have params := params_iff.mp parsed
    obtain ⟨rfl,roles,distinct,float⟩ := (declared a params).mp h
    exact ⟨distinct,float,args,ps,a,params,roles⟩
  · rintro ⟨distinct,float,_,_,a,ps,roles⟩
    exact (declared a ps).mpr ⟨rfl,roles,distinct,float⟩

theorem declaredName_iff : declaredName src = .ok (n,params) ↔ Declaration src ⟨n,params,[],[],false⟩ := by
  rw [declaredName,bind_iff]
  constructor
  · rintro ⟨⟨_,_,k,o,f⟩,ok,end_⟩
    cases k <;> cases o <;> cases f <;> simp [pure,Except.pure,bind,Except.bind,throw,throwThe] at end_
    obtain ⟨rfl,rfl⟩ := end_
    exact declaredProc_iff.mp ok
  · intro h
    exact ⟨_,declaredProc_iff.mpr h,rfl⟩

end ViveProofs.CoreSyntax.Types
