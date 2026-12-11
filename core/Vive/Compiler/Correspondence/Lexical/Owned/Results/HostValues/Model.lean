-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Exact.Language
import Vive.Compiler.Correspondence.Lexical.Domain

/-!
# Declared host values

The declaration of a host record names the type at each field
position. A host slice contains values of its declared element
type and has a valid window. A Boolean has exactly the two
canonical representations. The inductive judgment also covers
finite values whose record schemas refer to one another.
-/
namespace Vive.Compiler.Correspondence.Lexical.Owned.Results.HostValues

open Core.Reference (Value Slots)


inductive Form where
  | unknown
  | word
  | bit
  | text
  | record (name : String)
  | slice (item : Form)
  deriving DecidableEq, Repr, Inhabited

def surface : Surface.Ty → Form
  | .rawWord => .word
  | .named "Bool" => .bit
  | .text => .text
  | .host name => .record name
  | .hostSlice t => .slice (surface t)
  | _ => .unknown

abbrev Catalog := List (String × List Form)

def catalog (types : Surface.TypeEnv) : Catalog :=
  types.hosts.toList.map (fun (n,fields) => (n,fields.ordered.toList.map (surface ∘ Prod.snd)))

def columns (c : Catalog) (name : String) := (c.find? (·.1 == name)).map Prod.snd

inductive Holds (c : Catalog) : Form → Value → Prop where
  | unknown : Holds c .unknown v
  | word : Holds c .word (.word w)
  | bit (range_ : Domain.boolean.contains w) : Holds c .bit (.word w)
  | text : Holds c .text (.byteView v)
  | unlisted (none_ : columns c name = none) : Holds c (.record name) v
  | record (known_ : columns c name = some ts) (size : ts.length = vs.length)
      (all : ∀ t v, (t,v) ∈ ts.zip vs → Holds c t v) :
      Holds c (.record name) (.reference (.record vs))
  | slice (bounds : lo ≤ hi ∧ hi ≤ values.size) (all : ∀ v ∈ values, Holds c t v) :
      Holds c (.slice t) (.slice values lo hi)

def Includes (big small : Catalog) := ∀ col ∈ small, columns big col.1 = some col.2

instance : Decidable (Includes big small) := by unfold Includes; infer_instance

theorem Includes.lookup (h : Includes big small) (hit : columns small key = some ts) : columns big key = some ts := by
  cases found : small.find? (·.1 == key) <;> simp [columns,found] at hit
  rename_i pair
  obtain ⟨n,fields⟩ := pair
  cases hit
  have nm : n = key := by simpa using List.find?_some found
  subst n
  exact h _ (List.mem_of_find?_eq_some found)

theorem Holds.restrict (h : Holds big t v) (smaller : Includes big small) : Holds small t v := by
  induction h with
  | unknown => exact .unknown
  | word => exact .word
  | bit h => exact .bit h
  | text => exact .text
  | @unlisted name _ none_ =>
    cases cols : columns small name
    · exact .unlisted cols
    · have := smaller.lookup cols
      rw [none_] at this
      contradiction
  | @record name ts vs known_ size _ ih =>
    cases cols : columns small name
    · exact .unlisted cols
    · cases Option.some.inj (known_.symm.trans (smaller.lookup cols))
      exact .record cols size ih
  | slice b _ ih => exact .slice b ih

theorem Holds.field {idx : Nat} (row : Holds c (.record n) v) (schema : columns c n = some ts)
    (item : ts[idx]? = some t) : ∃ vs x, v = .reference (.record vs) ∧ vs[idx]? = some x ∧ Holds c t x := by
  cases row with
  | unlisted none_ => rw [none_] at schema; contradiction
  | @record _ fields vals known_ size typed =>
    cases Option.some.inj (known_.symm.trans schema)
    obtain ⟨pos,rfl⟩ := List.getElem?_eq_some_iff.mp item
    have within : idx < vals.length := size ▸ pos
    refine ⟨_,vals[idx],rfl,getElem?_pos vals idx within,typed _ _ ?_⟩
    apply List.mem_of_getElem? (i := idx)
    rw [getElem?_pos _ _ (by rw [List.length_zip]; omega),List.getElem_zip]

theorem Holds.element {x y : Marked.Atom} (parent : Holds c (.slice t) v) (val : x.value env = some v)
    (item : (Marked.Atom.element x y).value env = some w) : Holds c t w := by
  cases parent with
  | @slice lo hi vs _ bounds all =>
    cases pos : y.value env <;> simp [Marked.Atom.value,val,pos] at item
    rename_i index
    cases index <;> try contradiction
    rename_i i
    simp at item
    obtain ⟨h,rfl⟩ := item
    have inside : lo+i.toNat < vs.size := by omega
    rw [getElem!_pos vs _ inside]
    exact all _ (Array.getElem_mem inside)

end Vive.Compiler.Correspondence.Lexical.Owned.Results.HostValues
