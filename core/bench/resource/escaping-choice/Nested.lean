import Vive.Values.Disposal.ResourcePath

/-! Instantiate the generic field classifier on the recursive Core declarations
    used by the node client. The ticket path below visits Node<Ticket> twice. -/
namespace Vive.Values.Disposal.Concrete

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

private theorem item_edge : OwnedEdge records (child ticket) ticket := by
  apply OwnedEdge.field (decl := nodeDecl) (f := field "item" ticket) rfl rfl rfl
  simp [node_fields]

private theorem children_edge : OwnedEdge records (child ticket) (.slots (child ticket)) := by
  apply OwnedEdge.field (decl := nodeDecl) (f := field "children" (.slots (child ticket))) rfl rfl rfl
  simp [node_fields]

/-- Following the recursive child and then the owned item prevents a silent drop. -/
theorem recursive_ticket_no_disposer : (child ticket).dropParams records = none :=
  owned_resource_no_disposer (.next children_edge (.next .slots (.next item_edge ticket_here)))

/-- An unused parameter does not store a ticket in this declaration. -/
theorem phantom_fields (t : Ty) : phantomDecl.fieldsAt [t] = [field "marker" .word] := by
  simp [Record.fieldsAt,phantomDecl,field,Ty.subst]

theorem phantom_ticket_disposer : (.named "Phantom" [ticket] : Ty).dropParams records = some [] := by
  have found : records.find? (·.name == "Phantom") = some phantomDecl := rfl
  have ordinary : phantomDecl.isResource = false := rfl
  have visible : phantomDecl.isHostOwned = false := rfl
  rw [Ty.dropParams,Ty.collectParams.eq_1]
  simp [found,ordinary,visible,phantom_fields,field,List.mapM_cons,List.mapM_nil,
    Bind.bind,Option.bind,Pure.pure]
  rw [Ty.collectParams.eq_1]
  rfl

end Vive.Values.Disposal.Concrete

#print axioms Vive.Values.Ty.subst
#print axioms Vive.Values.Disposal.Concrete.recursive_ticket_no_disposer
#print axioms Vive.Values.Disposal.Concrete.phantom_fields
#print axioms Vive.Values.Disposal.Concrete.phantom_ticket_disposer
