-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Headers.Allocation

/-! Every table row is bounded by the prepared store. Open positions are
    distinct both within one signature and across declarations. Adding
    a row preserves the previously allocated annotations. -/

namespace ViveProofs.Inference.Headers

open Vive.Surface Vive.Surface.Elaboration
open Unification

abbrev Index := String → Option Plan
def index (q : Problem) : Index := fun name => q.signatures[name]?.map (layout q.store)
def insert (before : Index) (key : String) (plan : Plan) : Index :=
  fun name => if key = name then some plan else before name

def Disjoint (s : Store) (f g : Signature) := ∀ i, raw s i = none → i ∈ refs f → i ∉ refs g

theorem Disjoint.symm (h : Disjoint s f g) : Disjoint s g f := fun i hole r l => h i hole l r

theorem Disjoint.grow (h : Disjoint s f g) (ext : Extends s t) (bounds : Allocated s (refs f)) :
    Disjoint t f g := fun i hole left right => h i ((ext.previous i (bounds _ left)).symm.trans hole) left right

structure Catalog (q : Problem) : Prop where
  frame : Frame q.store
  bounded : ∀ (name : String) (f : Signature), q.signatures[name]? = some f → Allocated q.store (refs f)
  distinct : ∀ (name : String) (f : Signature), q.signatures[name]? = some f → Distinct q.store (refs f)
  separate : ∀ (key name : String), key ≠ name → ∀ f g, q.signatures[key]? = some f →
    q.signatures[name]? = some g → Disjoint q.store f g

theorem blank (frame : Frame q.store) (empty : q.signatures = {}) : Catalog q :=
  ⟨frame, by simp [empty], by simp [empty], by simp [empty]⟩

theorem Catalog.changePath (h : Catalog q) (p : String) : Catalog {q with path := p} :=
  ⟨h.frame, h.bounded, h.distinct, h.separate⟩

def put (q : Problem) (name : String) (sig : Signature) (s : Store) : Problem :=
  {q with store := s, signatures := q.signatures.insert name sig}

private theorem put_hit (hit : (put q name sig s).signatures[k]? = some f) :
    (k = name ∧ f = sig) ∨ q.signatures[k]? = some f := by
  by_cases eq : name = k
  · have e : sig = f := by simpa [put, eq] using hit
    exact .inl ⟨eq.symm, e.symm⟩
  · exact .inr (by simpa [put, Std.HashMap.getElem?_insert, eq] using hit)

theorem Catalog.put (h : Catalog q) (seg : Segment q.store s (refs sig)) (name : String) :
    Catalog (Headers.put q name sig s) := by
  have independent (key f) (old : q.signatures[key]? = some f) : Disjoint s f sig :=
    fun i hole before after => Nat.not_le_of_gt (h.bounded key f old i before) (seg.fresh i after hole)
  refine ⟨seg.frame, ?_, ?_, ?_⟩
  · intro k f hit
    rcases put_hit hit with ⟨_, rfl⟩ | prev
    · exact seg.allocated
    · exact (h.bounded _ _ prev).grow seg.extends_
  · intro k f hit
    rcases put_hit hit with ⟨_, rfl⟩ | prev
    · exact seg.distinct
    · exact (h.distinct _ _ prev).grow (h.bounded _ _ prev) seg.extends_
  · intro k j ne f g hit other
    rcases put_hit hit with ⟨eq, rfl⟩ | left <;> rcases put_hit other with ⟨eq', rfl⟩ | right
    · exact (ne (eq.trans eq'.symm)).elim
    · exact (independent _ _ right).symm
    · exact independent _ _ left
    · exact (h.separate k j ne _ _ left right).grow seg.extends_ (h.bounded _ _ left)

theorem Catalog.index_put (h : Catalog q) (ext : Extends q.store s) (name : String) (sig : Signature) :
    index (Headers.put q name sig s) = insert (index q) name (layout s sig) := by
  funext key
  by_cases eq : name = key
  · simp [Headers.put, index, insert, eq]
  simp only [Headers.put, index, Std.HashMap.getElem?_insert, beq_iff_eq, eq, insert, ↓reduceIte]
  cases hit : q.signatures[key]? with
  | none => rfl
  | some f => simp [ext.layout (h.bounded _ _ hit)]

def background (q : Problem) := {q with store := {}, signatures := {}, path := ""}

structure Records (q z : Problem) (headers : Index) : Prop where
  catalog : Catalog z
  same : background z = background q
  rows : index z = headers

theorem Records.refl (h : Catalog q) : Records q q (index q) := ⟨h, rfl, rfl⟩

theorem Records.env (h : Records q z plans) : z.env = q.env := by
  have eq := congrArg Problem.env h.same
  exact eq

theorem Records.then (h : Records q z left) (k : Records z u right) : Records q u right :=
  ⟨k.catalog, k.same.trans h.same, k.rows⟩

theorem Records.newRow (h : Catalog q) (created : Assigned q.store plan sig s) (name : String) :
    Records q (put q name sig s) (insert (index q) name plan) := by
  obtain ⟨seg, layout⟩ := created.layout h.frame
  exact ⟨h.put seg name, rfl, layout ▸ h.index_put seg.extends_ name sig⟩

end ViveProofs.Inference.Headers
