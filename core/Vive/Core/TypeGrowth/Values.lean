-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.TypeGrowth.Terms

/-! Each parameter receives literal values and template applications
    from its predecessors. Constructor applications use parameters
    from an earlier stage. This gives a separate finite domain at each
    parameter and a product over the distinct variables at a call site. -/
namespace Vive.Core.TypeGrowth.Values

open Typing.Nominals (terms parts self mem_terms smaller)
open TypeBindings (Env)

abbrev Pattern := String × Ty

structure Cell where
  literals : List Ty
  forms : List Pattern

def Cell.le (a b : Cell) := a.literals ⊆ b.literals ∧ a.forms ⊆ b.forms

abbrev Rules := Vertex → Cell

def fill (values : Vertex → List Ty) (form : Pattern) :=
  (contexts (fun x => values (form.1,x)) (names [form.2])).map form.2.subst

def domain (rules : Rules) : Nat → Vertex → List Ty
  | 0,v => (rules v).literals
  | n+1,v => (rules v).literals ++ (rules v).forms.flatMap (fill (domain rules n))

theorem seeded {rules : Rules} (m : t ∈ (rules v).literals) : t ∈ domain rules k v := by
  cases k
  · exact m
  · exact List.mem_append_left _ m

private theorem covers {rules : Rules} (le : (rules a).le (rules b)) : domain rules k a ⊆ domain rules k b := by
  cases k
  · exact le.1
  intro u m
  rcases List.mem_append.mp m with literal | form
  · exact seeded (le.1 literal)
  obtain ⟨t,h,from_⟩ := List.mem_flatMap.mp form
  exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨t,le.2 h,from_⟩)

private theorem increment (rules : Rules) (n) (v) : domain rules n v ⊆ domain rules (n+1) v := by
  induction n generalizing v with
  | zero => exact fun _ h => seeded h
  | succ n ih =>
    intro x m
    rcases List.mem_append.mp m with literal | form
    · exact seeded literal
    obtain ⟨p,h,ix⟩ := List.mem_flatMap.mp form
    obtain ⟨bs,where_,rfl⟩ := List.mem_map.mp ix
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨p,h,List.mem_map_of_mem
      (expanded (fun k => ih (p.1,k)) _ where_)⟩)

theorem enlarge (le : m ≤ n) : domain rules m v ⊆ domain rules n v := by
  induction le with
  | refl => exact fun _ h => h
  | step _ ih => exact fun _ h => increment _ _ _ (ih h)

theorem filled {rules : Rules} (form : (src,t) ∈ (rules v).forms)
    (known : ∀ k ∈ names [t], (Ty.var k).subst env ∈ domain rules n (src,k)) :
    t.subst env ∈ domain rules (n+1) v := by
  obtain ⟨bs,choices_,same⟩ := represent known
  exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,form,List.mem_map.mpr ⟨_,choices_,same _ List.mem_cons_self⟩⟩)

def Flows (rules : Rules) (es : List Edge) := ∀ e ∈ es, (rules e.src).le (rules e.dst)

def Resides (rules : Rules) (es : List Edge) (owner : String) (bs : Env) :=
  ∀ n, terms ((Ty.var n).subst bs) ⊆ domain rules (stage es (owner,n)) (owner,n)

def Captures (c : Cell) (src : String) (whole : Ty) :=
  (∀ u ∈ terms whole, isGround u → u ∈ c.literals) ∧
  (∀ u ∈ terms whole, expanding u → (src,u) ∈ c.forms)

def Delivered (es : List Edge) (src : String) (dst : Vertex) (t : Ty) :=
  ∀ k, Ty.var k ∈ terms t → Edge.mk (src,k) dst (t != .var k) ∈ es

theorem delivered (spec : Supplies es src dst ps ts) (hit : (ps.zip ts).lookup key = some t) :
    Delivered es src (dst,key) t := by
  obtain ⟨x,m,eq⟩ := placed (f := id) (types := ts) (by simpa using hit)
  change x=t at eq
  subst x
  exact fun k pos => spec (emits m (term_marked pos))

private theorem one (ok : check es = .ok ()) (src_ : Resides rules es src bs)
    (use_ : Captures (rules dst) src whole) (links : Delivered es src dst whole)
    (h : t ∈ terms whole) (compound : ¬∃ n, t = .var n) :
    t.subst bs ∈ domain rules (stage es dst) dst := by
  by_cases literal : isGround t
  · rw [ground literal]
    exact seeded (use_.1 _ h literal)
  have new_ := growth_of compound literal
  have nested_ (k) (var_ : Ty.var k ∈ terms t) : stage es (src,k) < stage es dst := by
    have ne : whole ≠ Ty.var k := by intro same; subst whole; exact compound ⟨_,only_var h⟩
    have law := stage_supports ok (links _ (Typing.Nominals.nested h var_))
    rw [bne_iff_ne.mpr ne] at law
    exact law
  obtain ⟨⟨x,_⟩,m,_⟩ := List.any_eq_true.mp new_
  have pos := nested_ _ (occurrence m)
  cases rank_ : stage es dst with
  | zero => omega
  | succ n =>
    apply filled (use_.2 _ h new_)
    intro k mem
    obtain ⟨t',eq,_,hit⟩ := name_iff.mp mem
    cases List.mem_singleton.mp eq
    have le := nested_ _ (occurrence hit)
    exact enlarge (by omega) (src_ k (self _))

/-- Every subterm of the substituted argument belongs to the recipient's
    domain. Such subterms may later be projected by family dispatch. -/
theorem formed (ok : check es = .ok ()) (flow : Flows rules es) (src_ : Resides rules es src bs)
    (use_ : Captures (rules dst) src whole) (links : Delivered es src dst whole)
    (h : t ∈ terms whole) (pos : u ∈ terms (t.subst bs)) :
    u ∈ domain rules (stage es dst) dst := by
  by_cases copy : ∃ n, t = .var n
  · obtain ⟨n,rfl⟩ := copy
    have arc := links n h
    have law := stage_supports ok arc
    have le : stage es (src,n) ≤ stage es dst := by unfold Supports at law; dsimp only at law; omega
    exact covers (flow _ arc) (enlarge le (src_ n pos))
  rcases mem_terms.mp pos with rfl | ⟨child,m,part⟩
  · exact one ok src_ use_ links h copy
  rw [Typing.Nominals.subst_parts (by simpa using copy)] at m
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp m
  exact formed ok flow src_ use_ links (Typing.Nominals.nested h (component hp)) part
termination_by sizeOf t
decreasing_by exact smaller hp

/-- Cache the numeric recurrence for variable positions appearing in
    call arguments. Uncached lookups evaluate the defining function. -/
private def index (keys : List Vertex) (f : Vertex → α) : Std.HashMap Vertex α :=
  keys.foldr (fun k table => table.insert k (f k)) {}

structure Table (α : Type) where
  known : Std.HashMap Vertex α
  fallback : Vertex → α

def memo (keys : List Vertex) (f : Vertex → α) : Table α := ⟨index keys f,f⟩

def Table.read (table : Table α) (key : Vertex) :=
  match table.known[key]? with | none => table.fallback key | some v => v

instance : CoeFun (Table α) (fun _ => Vertex → α) := ⟨Table.read⟩

private theorem valid {f : Vertex → α} {k : Vertex} (hit : (index keys f)[k]? = some t) : t = f k := by
  induction keys with
  | nil => simp [index] at hit
  | cons x xs ih =>
    change ((index xs f).insert x (f x))[k]? = some t at hit
    by_cases same : x = k
    · simpa [same] using hit.symm
    exact ih (by simpa [Std.HashMap.getElem?_insert,same] using hit)

@[simp] theorem memo_eq (keys) (f : Vertex → α) : (memo keys f).read = f := by
  funext k
  unfold Table.read memo
  split
  · rfl
  exact valid (by assumption)

def combinations (count : Vertex → Nat) (caller : String) (ts : List Ty) :=
  quantity (fun k => count (caller,k)) (names ts)

def width (keys : List Vertex) (rules : Rules) : Nat → Table Nat
  | 0 => memo keys (fun k => (rules k).literals.length)
  | n+1 =>
    let before := width keys rules n
    memo keys fun k => (rules k).literals.length + ((rules k).forms.map fun (src,t) => combinations before src [t]).sum

theorem size (keys : List Vertex) (rules : Rules) (n) (v) : (domain rules n v).length = width keys rules n v := by
  induction n generalizing v with
  | zero => simp [domain,width]
  | succ n ih => simp [domain,fill,width,List.length_flatMap,context_count,ih,combinations]

end Vive.Core.TypeGrowth.Values
