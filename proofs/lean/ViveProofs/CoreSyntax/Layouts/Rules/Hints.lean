-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Layouts.Rules.Arguments

/-! Instruction evidence for a formal. A host field carries its
    declared type to the destination. String, boolean and owner
    operations constrain specific argument positions. -/
namespace ViveProofs.CoreSyntax.Layouts.Rules
open Vive.Frontend.Layouts
open Vive.Source (Module)

def hostPart (path : String) := String.mk (path.toList.takeWhile (· != '.'))

private theorem host_part (path : String) : (path.splitOn ".").head? = some (hostPart path) := by
  have first : (path.splitOn ".").head! = hostPart path := Text.splitOn_head path '.'
  have nonempty : path.splitOn "." ≠ [] := ((Text.splitOn_iff path '.').mp rfl).nonempty
  rw [←first]
  cases e : path.splitOn "." with
  | nil => contradiction
  | cons => rfl

def Ground (ms : List Module) (name ty : String) : List String → Prop
  | ["field",dst,src,path] =>
    (name = dst ∧ Index.Last (Index.bindings ms Index.fields) path ty) ∨ (name = src ∧ ty = hostPart path)
  | ["str-eq",a,b] => name ∈ [a,b] ∧ ty = "str"
  | ["bool-eq",a,b] => name ∈ [a,b] ∧ ty = "bool"
  | ["bool-xor",d,a,b] => name ∈ [d,a,b] ∧ ty = "bool"
  | ["bool-set",d,_] => name = d ∧ ty = "bool"
  | ["bool-word",_,s] => name = s ∧ ty = "bool"
  | _ => False

theorem ground_iff : (name,ty) ∈ (catalog ms).hostTypes args ↔ Ground ms name ty args := by
  unfold Catalog.hostTypes Ground
  split
  · rename_i dst src path
    simp only [host_part,←Index.latest_iff,←Index.hostFields]
    cases (catalog ms).hostFields[path]? <;> simp [eq_comm]
  all_goals simp_all [or_and_right]

def Owner (args : List String) (name : String) :=
  match args with
  | op :: slot :: _ => match op with
    | "alloc" | "grow" | "release" | "store" | "views" | "owner.new" | "owner.grow"
    | "owner.from" | "owner.store" => slot = name
    | "load" | "owner.load" | "owner.len" => args[2]? = some name
    | "copy" => slot = name ∨ args[3]? = some name
    | _ => False
  | _ => False

theorem owners_iff : name ∈ owners args ↔ Owner args name := by
  unfold owners Owner
  split
  · dsimp only
    split <;> simp_all [eq_comm]
  · simp_all

def Hint (ms : List Module) (r : Row) (args : List String) (j : Job) :=
  let (key,ty) := j
  key.1 = r.site ∧ key.2 ∈ r.names ∧ (Ground ms key.2 ty args ∨ Owner args key.2 ∧ ty = "owner")

theorem hints_iff : j ∈ facts ms Row.hints ↔ Occurs ms (Hint ms) j := by
  obtain ⟨⟨site,name⟩,ty⟩ := j
  apply occurs_iff
  intro r args read
  simp only [Row.hints,read,Caller.hints,Row.place,Row.index,Row.formals,List.mem_filterMap,List.mem_append]
  have maps : (name,ty) ∈ (owners args).map (·,"owner") ↔ Owner args name ∧ ty = "owner" := by
    simp [owners_iff,←and_assoc]
    exact fun _ => eq_comm
  constructor
  · rintro ⟨⟨n,t⟩,source,put⟩
    dsimp only at put
    split at put
    · rename_i formal
      cases Option.some.inj put
      exact ⟨rfl,List.contains_iff_mem.mp formal,source.imp ground_iff.mp maps.mp⟩
    · cases put
  · rintro ⟨e,mem,src⟩
    change site = r.site at e
    subst site
    exact ⟨(name,ty),src.imp ground_iff.mpr maps.mpr,if_pos (List.contains_iff_mem.mpr mem)⟩

end ViveProofs.CoreSyntax.Layouts.Rules

