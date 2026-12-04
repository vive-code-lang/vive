-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Cost.Expansion.Accounting

/-! Finite traces exist for every initial state and continuation. Their work bound includes the first rejecting row. -/
namespace ViveProofs.Cost.Expansion

open Vive
open Vive.Source (Declaration Line)
open Vive.Surface.Export (Names)
open Vive.Surface.Export.Inlining
open Worklist (weight)

open Inlining (Intervals Chosen)

variable {ctx : Context} {pool : List String} {frames lines : String→Nat}

def Supported (ctx : Context) (d : Declaration) (f l : Nat) :=
  ∀ bindings ret s, ∃ w out, Eval ctx d bindings ret s w out ∧ Paid w d f l

private def Children (ctx : Context) (fs ls : String→Nat) (rows : List Line) :=
  ∀ ln ∈ rows, ∀ x ∈ Export.direct ln.words, ∀ d, Chosen ctx x d → Supported ctx d (fs x) (ls x)

private theorem walk (p : Prices ctx pool frames lines) (children : Children ctx frames lines rows) (f : Frame) (s : State) :
    ∃ w out, Scan ctx f rows s w out ∧ Partial ctx frames lines rows w := by
  induction rows generalizing s with
  | nil => exact ⟨_,_,.end_,.zero _⟩
  | cons ln ls ih =>
    have rest : Children ctx frames lines ls := fun x mem=>children x (List.mem_cons_of_mem _ mem)
    cases e : prepare ctx f ln s with
    | error msg t => exact ⟨_,_,.rejected e,(Partial.zero _).line p _⟩
    | ok req t =>
      cases req with
      | none =>
        obtain ⟨_,_,next,budget⟩ := ih rest t
        exact ⟨_,_,.copied e next,budget.line p _⟩
      | some pair =>
        obtain ⟨d,c⟩ := pair
        obtain ⟨n,eq,pick⟩ := called e
        have invoke := children _ List.mem_cons_self n (by simp [eq]) d pick
        obtain ⟨w,out,run,paid⟩ := invoke c.bindings.slots (some c.cleanup) t
        cases out with
        | error msg out => exact ⟨_,_,.failed e run,stop paid eq pick⟩
        | ok v far =>
          cases v
          cases end_ : retire ln c far with
          | error msg out => exact ⟨_,_,.refused e run end_,stop paid eq pick⟩
          | ok u next =>
            cases u
            obtain ⟨r,result,tail,bnd⟩ := ih rest next
            exact ⟨_,_,.called e run end_ tail,bnd.join paid eq pick⟩

theorem Supported.enlarge (run : Supported ctx d n k) (wide : n ≤ f) (room : k ≤ l) : Supported ctx d f l := by
  intro bs ret s
  obtain ⟨_,_,w,h⟩ := run bs ret s
  exact ⟨_,_,w,h.le wide room⟩

private theorem ready (p : Prices ctx pool frames lines) (ok : Intervals ctx)
    (called : ∀ x ∈ Export.calls d.body.toList, ∀ child, Chosen ctx x child → Supported ctx child (frames x) (lines x)) :
    Supported ctx d (1+visits ctx frames d) (d.body.size+visits ctx lines d) := by
  intro bs ret s
  have range_ : (body ctx d ret).Sublist d.body.toList := Inlining.contents_sublist ok
  have children : Children ctx frames lines (body ctx d ret) := fun ln at_ x use_ child pick=>
    called x (List.mem_flatMap.mpr ⟨ln,range_.subset at_,use_⟩) child pick
  cases e : open_ ctx d bs ret s with
  | error _ _ => exact ⟨_,_,.stopped e,(Partial.zero _).all range_⟩
  | ok f t =>
    obtain ⟨_,_,r,cap_⟩ := walk p children f t
    exact ⟨_,_,.started e r,cap_.all range_⟩

theorem Prices.supported (p : Prices ctx pool frames lines) (ok : Intervals ctx)
    (name : n ∈ pool) (found : ctx.declarations[n]? = some d) : Supported ctx d (frames n) (lines n) := by
  generalize eq : frames n = k
  induction k using Nat.strongRecOn generalizing d n with
  | ind k ih =>
    rw [←eq]
    refine (ready p ok ?_).enlarge (p.frames name found) (p.lines name found)
    intro x use_ child got
    have lower := p.child name found use_ got
    exact ih _ (eq ▸ lower) (p.nested got) got.2 rfl

/-- Even an arbitrary first frame enters only selected children;
    all such children have decreasing prices. -/
theorem Prices.any (p : Prices ctx pool frames lines) (ok : Intervals ctx) (d : Declaration) :
    Supported ctx d (1+visits ctx frames d) (d.body.size+visits ctx lines d) :=
  ready p ok (fun _ _ _ got=>p.supported ok (p.nested got) got.2)

theorem Supported.execute (h : Supported ctx d f l) (bs ret s) :
    ∃ w, Eval ctx d bs ret s w (expand ctx d bs ret s) ∧ Paid w d f l := by
  obtain ⟨w,_,run,bnd⟩ := h bs ret s
  rw [run.result]
  exact ⟨w,run,bnd⟩

theorem result_iff (p : Prices ctx pool frames lines) (valid : Intervals ctx) :
    expand ctx d bs ret s = out ↔ ∃ w, Eval ctx d bs ret s w out := by
  constructor
  · rintro rfl
    obtain ⟨w,tr,_⟩ := (p.any valid d).execute bs ret s
    exact ⟨w,tr⟩
  rintro ⟨_,tr⟩; exact tr.result

end ViveProofs.Cost.Expansion
