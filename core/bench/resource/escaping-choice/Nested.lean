import Vive.Core.Disposal.CallHistory
import Vive.Core.Disposal.Admission
import Vive.Core.Disposal.SourceAdmission
import Vive.Core.Disposal.Issued

/-! Instantiate the generic field classifier on the recursive Core declarations
    used by the node client. The ticket path below visits Node<Ticket> twice. -/
namespace Vive.Core.Disposal.Concrete

private def ticket : Ty := .named "Ticket" []
private def child (t : Ty) : Ty := .named "Node" [t]
private def field (name : String) (ty : Ty) : Field := { name, ty }
private def ticketDecl : Record :=
  { name := "Ticket", fields := [field "number" .word], isResource := true }
private def nodeDecl : Record :=
  { name := "Node", params := ["T"],
    fields := [field "children" (.slots (child (.var "T"))), field "item" (.var "T")] }
private def phantomDecl : Record :=
  { name := "Phantom", params := ["T"], fields := [field "marker" .word] }
private def records := [nodeDecl, ticketDecl, phantomDecl]

private theorem node_fields (t : Ty) :
    nodeDecl.fieldsAt [t] = [field "children" (.slots (child t)), field "item" t] := by
  simp [Record.fieldsAt,nodeDecl,field,child,Ty.subst]

private theorem ticket_here : OwnsResource records ticket :=
  .here (decl := ticketDecl) rfl rfl

private theorem item_edge (t : Ty) : OwnedEdge records (child t) t := by
  apply OwnedEdge.field (decl := nodeDecl) (f := field "item" t) rfl rfl rfl
  simp [node_fields]

private theorem children_edge (t : Ty) : OwnedEdge records (child t) (.slots (child t)) := by
  apply OwnedEdge.field (decl := nodeDecl) (f := field "children" (.slots (child t))) rfl rfl rfl
  simp [node_fields]

/-- Following the recursive child and then the owned item prevents a silent drop. -/
theorem recursive_ticket_no_disposer : (child ticket).dropParams records = none :=
  owned_resource_no_disposer (.next (children_edge ticket) (.next .slots (.next (item_edge ticket) ticket_here)))

/-- An unused parameter does not store a ticket in this declaration. -/
theorem phantom_fields (t : Ty) : phantomDecl.fieldsAt [t] = [field "marker" .word] := by
  simp [Record.fieldsAt,phantomDecl,field,Ty.subst]

private theorem phantom_disposer (t : Ty) : (.named "Phantom" [t] : Ty).dropParams records = some [] := by
  have found : records.find? (·.name == "Phantom") = some phantomDecl := rfl
  have ordinary : phantomDecl.isResource = false := rfl
  have visible : phantomDecl.isHostOwned = false := rfl
  let root := Ty.named "Phantom" [t]
  let go := ParamStep.children (Ty.dropStep records)
  have first : go root = .ok [.word] := by
    simp [go,root,ParamStep.children,Ty.dropStep,found,ordinary,visible,phantom_fields,field]
  have leaf : go .word = .ok [] := rfl
  have finite := (Analysis.Reachable.admits_iff_finite_solution (roots := [root]) (callees := go)).2
    (show ∃ allowed : List Ty, (∀ r ∈ [root], r ∈ allowed) ∧
      ∀ v ∈ allowed, ∃ cs, go v = .ok cs ∧ ∀ c ∈ cs, c ∈ allowed from by
        refine ⟨[root,.word],by simp,?_⟩
        intro v hv
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
        rcases hv with rfl | rfl
        · exact ⟨_,first,by simp⟩
        · exact ⟨_,leaf,by simp⟩)
  obtain ⟨nodes,ran⟩ := finite
  have possible : ∀ v, Analysis.Reachable.Reach [root] go v → v = root ∨ v = .word := by
    intro v visit
    induction visit with
    | root member => exact .inl (List.mem_singleton.mp member)
    | step _ edge mem ih =>
      rcases ih with rfl | rfl
      · rw [first] at edge; cases edge; exact .inr (List.mem_singleton.mp mem)
      · rw [leaf] at edge; cases edge; contradiction
  have empty : nodes.flatMap (ParamStep.parameters (Ty.dropStep records)) = [] := by
    apply List.flatMap_eq_nil_iff.mpr
    intro v mem
    rcases possible v (((Analysis.Reachable.reachableFromRoots_exact ran).2.1 v).1 mem) with rfl | rfl
    · simp [root,ParamStep.parameters,Ty.dropStep,found,ordinary,visible]
    · rfl
  change Analysis.Reachable.reachableFromRoots [Ty.named "Phantom" [t]] (ParamStep.children (Ty.dropStep records)) = .ok nodes at ran
  simp [Ty.dropParams,Ty.collectParams,Ty.dropStep,found,ordinary,visible,ran,empty,Except.toOption,phantom_fields,List.eraseDups,List.eraseDups.loop]


theorem phantom_ticket_disposer : (.named "Phantom" [ticket] : Ty).dropParams records = some [] :=
  phantom_disposer ticket

/-- The repeated recursive field still requires the caller's actual parameter. -/
theorem recursive_parameter_required (ok : (child (.var "U")).dropParams records = some deps) :
    "U" ∈ deps :=
  owned_parameter_in_summary
    (.next (children_edge (.var "U")) (.next .slots (.next (item_edge _) .here))) ok

/-- Even binding a phantom parameter to a resource imposes no requirement on it. -/
theorem specialized_phantom_has_no_owned_resource (env : List (String × Ty)) :
    ¬ OwnsResource records ((.named "Phantom" [.var "U"] : Ty).subst env) :=
  specialized_disposer_excludes_resource (phantom_disposer (.var "U")) (by simp)

/-- Inserting the caller's U for callee T does not rename it to the callee's U. -/
private def forwarding : List (String × Ty) := [("T",.var "U"),("U",.word)]

theorem forwarded_parameter : (.var "T" : Ty).subst forwarding = .var "U" := by
  simp [Ty.subst,forwarding]

theorem forwarded_recursive_ticket :
    (((child (.var "T")).subst forwarding).subst [("U",ticket)]).dropParams records = none := by
  simpa [Ty.subst,forwarding,child] using recursive_ticket_no_disposer

theorem forwarded_phantom_ticket :
    ((((.named "Phantom" [.var "T"]) : Ty).subst forwarding).subst [("U",ticket)]).dropParams records = some [] := by
  simpa [Ty.subst,forwarding] using phantom_ticket_disposer

end Vive.Core.Disposal.Concrete

#print axioms Vive.Core.Ty.subst
#print axioms Vive.Core.Disposal.Concrete.recursive_ticket_no_disposer
#print axioms Vive.Core.Disposal.Concrete.phantom_fields
#print axioms Vive.Core.Disposal.Concrete.phantom_ticket_disposer
#print axioms Vive.Core.Disposal.checked_call_argument
#print axioms Vive.Core.Disposal.checked_call_no_owned_resource
#print axioms Vive.Core.Disposal.Concrete.forwarded_recursive_ticket
#print axioms Vive.Core.Disposal.Concrete.forwarded_phantom_ticket
#print axioms Vive.Core.Disposal.owned_parameter_in_summary
#print axioms Vive.Core.Disposal.subst_resource_origin
#print axioms Vive.Core.Disposal.specialized_disposer_excludes_resource
#print axioms Vive.Core.Disposal.checked_call_specialization
#print axioms Vive.Core.Disposal.Concrete.recursive_parameter_required
#print axioms Vive.Core.Disposal.Concrete.specialized_phantom_has_no_owned_resource

#print axioms Vive.Core.Disposal.history_required_argument
#print axioms Vive.Core.Disposal.history_drop_no_owned_resource
#print axioms Vive.Core.Disposal.history_unwind_no_owned_resource
#print axioms Vive.Core.Disposal.accepted_history_local_no_owned_resource

#print axioms Vive.Core.Disposal.prepared_instance
#print axioms Vive.Core.Disposal.prepared_exact_target
#print axioms Vive.Core.Disposal.prepared_exact_local_no_owned_resource
#print axioms Vive.Core.Disposal.prepared_default_local_no_owned_resource

#print axioms Vive.Core.Disposal.checked_safety_image
#print axioms Vive.Core.Disposal.checked_prepared_image
#print axioms Vive.Core.Disposal.checked_source_disposal
#print axioms Vive.Core.Disposal.checked_exact_method_target

#print axioms Vive.Core.Disposal.nameInstances_keys
#print axioms Vive.Core.Disposal.nameInstances_symbols
#print axioms Vive.Core.Disposal.prepared_alias_lookup
#print axioms Vive.Core.Disposal.resolved_default_disposal
