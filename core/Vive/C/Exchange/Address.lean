-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Exchange.Guards

/-! Addresses in the typed storage model. A slot object and a backing
allocation are separate regions. Projections are relative to one
resident, with an optional initial projection for a sparse field. -/
namespace Vive.C.Exchange
open Scalar (Place)
open Compaction.Rearrange (Path)

inductive Region where
  | object (slot : Place)
  | cell (store : Place) (i : Nat)
  deriving DecidableEq,Repr

structure Address where
  root : Region
  path : Path
  deriving DecidableEq,Repr

def Address.extend (addr : Address) (path : Path) := Address.mk addr.root (addr.path++path)

def Home.address (s : WordStore) (h : Home) : Option Address := match h.root with
  | .object slot => some ⟨.object slot,h.path⟩
  | .cell _ store i => (word s i).map (fun x => ⟨.cell store x.toNat,h.path⟩)

theorem Home.address_extend (hit : address s home = some base) (path : Path) :
    address s (home.extend path) = some (base.extend path) := by
  obtain ⟨root,p⟩ := home
  cases root with
  | object slot => cases Option.some.inj hit; rfl
  | cell t store index =>
    obtain ⟨i,read,rfl⟩ := Option.map_eq_some'.mp hit
    simp [address,extend,read,Address.extend]

/-- The object root and its field projections, when the offered value
already occupies a subobject of one of the worker's arguments. -/
def external : Place → Place × Path
  | .field parent name => let (obj,path) := external parent; (obj,path++[name])
  | p => (p,[])

theorem Home.external (s : WordStore) (p : Place) :
    Home.address s (Home.var p) = some ⟨.object (Exchange.external p).1,(Exchange.external p).2⟩ := by
  induction p with
  | field parent name ih =>
    simpa [var,Exchange.external,Address.extend] using Home.address_extend ih [name]
  | _ => rfl

abbrev Key := Option Nat

structure Ports where
  store : Place
  member : Path
  other : Place

def Ports.indexed (p : Place) := Ports.mk p [] p

def Ports.endpoint (t : Ports) : Key → Address
  | some i => ⟨.cell t.store i,t.member⟩
  | none => ⟨.object (external t.other).1,(external t.other).2⟩

def Ports.leaf (t : Ports) (i : Key) (p : Path) := (t.endpoint i).extend p

@[simp] theorem Ports.same (t : Ports) (i j : Key) (p q : Path) :
    t.leaf i p = t.leaf j q ↔ i = j ∧ p = q := by
  cases i <;> cases j <;> simp [leaf,endpoint,Address.extend]

abbrev Points (t : Ports) (s : WordStore) (h : Home) (i : Key) := h.address s = some (t.endpoint i)

theorem Ports.here (t : Ports) (r : Reads s expr x) :
    Points t s ((Home.cell ty t.store expr).extend t.member) x.toNat := by
  simp [Points,endpoint,Home.address,Home.cell,Home.extend,r]

theorem Ports.there (t : Ports) (s : WordStore) : Points t s (.var t.other) none := Home.external s t.other

theorem Ports.atIndex {p other : Place} (r : Reads s expr x) :
    Points ⟨p,[],other⟩ s (Home.cell ty p expr) x.toNat := Ports.here ⟨p,[],other⟩ r

end Vive.C.Exchange
