-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Policy.Families.Width
import ViveProofs.CoreSyntax.Policy.Binding.Frame

/-! Each width checks the original restricted call. A solver
    review discharges the whole projected policy because either
    width gives a concrete caller, including a generic target. -/
namespace ViveProofs.CoreSyntax.Policy.Families
open Vive.Core
open Effects (Permit)
open Vive.IEEE (Precision)
open Transport (Direct)
open Binding (Available offered Corresponds Layout)
open FloatFamilies (lineAtWidth)

structure Receipt (p : Pair input g d) (w : Precision) (src : Line) (ps : List Permit) where
  pc : Nat
  named : Line
  before : p.base.body[pc]? = some named
  link : Binding.Link p.link.caller src named
  line : Line
  typed : lineAtWidth p.base.params p.param w named = .ok line
  position : (p.pick w).decl.body[pc]? = some line
  request : Vive.Source.Invocation
  read : src.content.call? = .ok (some request)
  permits : List Permit
  limit : line.effectLimit = some permits
  result : Transport.Restriction (p.pick w).worker pc line permits
  projection : Corresponds p.link.caller request result.route.invocation ps permits
  continuation : request.edge = result.route.invocation.edge
  grants : request.binding.grants = result.route.invocation.binding.grants

private theorem same (shape : row.content = ln.content) (start : Direct ln) : Direct row := by
  cases start with
  | call c => exact .call (shape.trans c)
  | text c => exact .text (shape.trans c)

theorem Pair.call (p : Pair raw g d) (w : Precision) {i : Nat} (src : d.body[i]? = some ln)
    (ordinary : Direct ln) (perm : ln.effectLimit = some ps) : Nonempty (Receipt p w ln ps) := by
  obtain ⟨pc,named,pos,⟨link⟩⟩ := p.link.row src ordinary
  let v := p.pick w
  obtain ⟨row,placed,typed⟩ := v.rows.at_index pos
  have eq := retained typed
  have contents := congrArg Line.content eq
  have limit := congrArg Line.effectLimit eq
  change row.content = named.content at contents
  obtain ⟨r⟩ := v.worker.route placed (same contents (link.direct ordinary))
  have hit := r.read
  rw [contents] at hit
  obtain ⟨req,qs,read,edge,grants,initial,proj⟩ := link.policy ordinary perm hit
  have final := limit.trans initial
  obtain ⟨review⟩ := v.worker.reviewed _ (findDecl?_member v.worker.lookup).1 _ _ _ _ (r.limited final)
  exact ⟨⟨pc,named,pos,link,row,typed,placed,req,read,qs,final,⟨r,review⟩,proj,edge,grants⟩⟩

theorem Pair.defaults (p : Pair raw g d) (w : Precision) :
    Available (offered d) (p.pick w).worker.path.matched := by
  unfold Available
  rw [Binding.entering,(p.pick w).worker.source,(p.pick w).defaults]
  exact p.link.available

theorem Receipt.location (r : Receipt p w src ps) : r.result.route.row.location = src.location := by
  have eq := congrArg Line.location (retained r.typed)
  exact (r.result.route.location.trans eq).trans r.link.location

theorem Receipt.authority {p : Pair raw g d} (r : Receipt p w src ps) :
    ∃ l : Layout (r.request.binding.operands.getD (offered d)) r.result.route.choice.inputs
        r.request.binding.operands.isSome ps r.permits,
      Resources r.result.review.trace.ctx r.result.review.app (Binding.permissions l.count ps) := by
  obtain ⟨shape⟩ := r.projection.layout (Binding.offered_of p.link.initial) (p.defaults w) r.result.route.choice
  exact ⟨shape,by rw [←shape.limit]; exact r.result.resources (p.pick w).exact_.noTypeArguments⟩

end ViveProofs.CoreSyntax.Policy.Families
