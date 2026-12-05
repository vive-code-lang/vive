-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Package.ABI
import ViveProofs.Text.Prefix
import ViveProofs.Wire.Decimal

/-! A nominal identity comprises the origin and the two optional
    provider bindings. Each list of fields is self-delimiting in
    a symbol, including empty and exceptional records. -/
namespace ViveProofs.Packages.Symbol
open Vive.Core.Native.Naming
open Vive.Core Vive.Compiler.Package

namespace Group

private def read : List String → List String × List String
  | [] => ([],[])
  | s::ss => match s.toList with
    | '!' :: n => let size := (String.mk n).toNat?.getD 0; (ss.take size,ss.drop size)
    | _ => ([s],ss)

private theorem literal (h : ¬ s.startsWith "!") : read (s::ss) = ([s],ss) := by
  simp only [read]
  split
  · rename_i cs eq
    exact (h ((Text.startsWith_iff _ _).mpr ⟨cs,eq⟩)).elim
  · rfl

private theorem marked (xs ys : List String) :
    read (("!" ++ toString xs.length) :: (xs ++ ys)) = (xs,ys) := by
  change ((xs ++ ys).take ((toString xs.length).toNat?.getD 0),(xs ++ ys).drop ((toString xs.length).toNat?.getD 0)) = _
  simp [(Wire.Numeral.rendered xs.length).parse]

private theorem recovers (xs ys : List String) : read (identityGroup xs ++ ys) = (xs,ys) := by
  unfold identityGroup
  dsimp only
  split
  · split
    · exact literal (by simpa using ‹(!_) = true›)
    · exact marked _ _
  · exact marked _ _

theorem split_iff : identityGroup xs ++ a = identityGroup ys ++ b ↔ xs = ys ∧ a = b := by
  constructor
  · intro eq
    have same := congrArg read eq
    rw [recovers,recovers] at same
    exact Prod.mk.inj same
  · rintro ⟨rfl,rfl⟩; rfl

theorem sequence (ns : List String) (left right : String → List String) :
    ns.flatMap (identityGroup ∘ left) ++ a = ns.flatMap (identityGroup ∘ right) ++ b ↔
      (∀ n ∈ ns, left n = right n) ∧ a = b := by
  induction ns with
  | nil => simp
  | cons n ns ih =>
    simp only [List.flatMap_cons,List.append_assoc,Function.comp_apply,split_iff,ih,List.forall_mem_cons,and_assoc]

end Group

abbrev Descriptor := String × Option HostOwnedBinding × Option StorageAllocator × Option String

def description (r : Record) : Descriptor := (r.origin,r.hostBinding,r.allocator,r.disposer)

def catalog (records : List Record) (n : String) := (records.find? (·.name == n)).map description

def fields : Option Descriptor → List String
  | none => []
  | some (origin,host,pool,drop) => [origin] ++
    (host.toList.flatMap fun h => [h.typeIdentity,h.dropSymbol,toString h.size,toString h.alignment]) ++
    (pool.toList.flatMap fun a => [a.allocate,a.release]) ++ drop.toList

private def ofFields : List String → Option Descriptor
  | [name] => some (name,none,none,none)
  | [name,k] => some (name,none,none,some k)
  | [name,a,b] => some (name,none,some ⟨a,b⟩,none)
  | [name,a,b,k] => some (name,none,some ⟨a,b⟩,some k)
  | [name,t,d,s,l] => some (name,some ⟨t,s.toNat?.getD 0,l.toNat?.getD 0,d⟩,none,none)
  | [name,t,d,s,l,k] => some (name,some ⟨t,s.toNat?.getD 0,l.toNat?.getD 0,d⟩,none,some k)
  | [name,t,d,s,l,a,b] => some (name,some ⟨t,s.toNat?.getD 0,l.toNat?.getD 0,d⟩,some ⟨a,b⟩,none)
  | [name,t,d,s,l,a,b,k] => some (name,some ⟨t,s.toNat?.getD 0,l.toNat?.getD 0,d⟩,some ⟨a,b⟩,some k)
  | _ => none

private theorem numbers (n : Nat) : (toString n).toNat? = some n := (Wire.Numeral.rendered n).parse

private theorem describes (d : Option Descriptor) : ofFields (fields d) = d := by
  cases d with
  | none => rfl
  | some d =>
    obtain ⟨n,h,p,k⟩ := d
    cases h <;> cases p <;> cases k <;> simp [fields,ofFields,numbers]

theorem fields_eq : fields x = fields y ↔ x = y := by
  constructor
  · intro eq
    exact (describes x).symm.trans ((congrArg ofFields eq).trans (describes y))
  · exact congrArg fields

def nominals : Ty → List String
  | .named n xs => n :: xs.flatMap (fun t => nominals t)
  | .array _ t | .view _ t | .destinations t | .destination t | .cell t | .buf t | .slots t | .slice t | .compact t | .ref t =>
    nominals t
  | _ => []
termination_by t => sizeOf t

def entries (rs : List Record) (n : String) := identityGroup (fields (catalog rs n))

private theorem flatMap {f g : α → List β} (xs : List α) (eq : ∀ x ∈ xs, f x = g x) : xs.flatMap f = xs.flatMap g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forall_mem_cons] at eq
    simp only [List.flatMap_cons,eq.1,ih eq.2]

theorem descriptors (rs : List Record) (t : Ty) : nominalIdentities rs t = (nominals t).flatMap (entries rs) := by
  fun_induction nominalIdentities rs t <;> simp only [nominalIdentities,nominals,List.flatMap_cons,List.flatMap_nil] <;> try assumption
  case case1 n ts ih =>
    have nested : ts.flatMap (fun t => nominalIdentities rs t) = (ts.flatMap (fun t => nominals t)).flatMap (entries rs) := by
      rw [List.flatMap_assoc]
      exact flatMap ts ih
    rw [nested]
    unfold entries catalog
    cases rs.find? (·.name == n) <;> simp [description,fields]

theorem type_definition (rs : List Record) (t : Ty) :
    typeComponents rs t = typeLabel t :: (nominals t).flatMap (entries rs) := by rw [typeComponents,descriptors]

theorem typed_token : label ∈ typeComponents rs t ↔ label = typeLabel t ∨
    ∃ n ∈ nominals t, label ∈ entries rs n := by simp [type_definition]

def Agreement (rs os : List Record) (ns : List String) := ∀ n ∈ ns, catalog rs n = catalog os n

def Sources (i : ProcInstance) := i.types.flatMap nominals

theorem boundary {a b : List String} :
    nominalIdentities rs t ++ a = nominalIdentities os t ++ b ↔ Agreement rs os (nominals t) ∧ a = b := by
  rw [descriptors,descriptors]
  have pairs := Group.sequence (a := a) (b := b) (nominals t) (fields ∘ catalog rs) (fields ∘ catalog os)
  simp only [Function.comp_apply,fields_eq] at pairs
  exact pairs

theorem agree {ts : List Ty} (h : Agreement rs os (ts.flatMap nominals)) :
    ts.flatMap (typeComponents rs) = ts.flatMap (typeComponents os) := by
  apply flatMap
  intro t hit
  simp only [type_definition,List.cons.injEq,true_and]
  apply flatMap
  intro n m
  rw [entries,entries,h n (List.mem_flatMap.mpr ⟨t,hit,m⟩)]

end ViveProofs.Packages.Symbol
