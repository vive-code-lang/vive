# Root continuation proposal — not implemented

The existing private preparation mutates each pattern Node in place into an
ordinary match, with an empty selected arm and terminal fallback arms. Its
checker also publishes the selected bindings into the enclosing source block.
Rechecking a cleaned empty match loses that continuation scope.

Proposed bounded solution:

1. Before private preparation, identify the raw pattern Nodes in eligible mixed
   functions and keep an expansion-local mapping from their object identities
   to the selected tags. No new semantic Node or global AST flag is needed.
   Preserve ordinary pattern checking, duplicate names, fallback termination,
   owning/VariantCall restrictions and all original diagnostic causes.
2. Keep cumulative raw preflight over every pattern-bearing function before any
   raw helper clone. Snapshot only the unmarked helpers that need restoration;
   the new mixed functions will use normal untyped reconstruction instead.
3. Marker expansion retains the original pattern Node objects in its acquisition
   continuation. The ordinary private checker mutates those Nodes in place and
   resolves bindings as today. Validate that every tracked pattern remains an
   ordinary match with one selected arm before using that assumption.
4. The private ownership pass still identifies failure edges by actual Binding
   identity and the marked owner's state. It authorizes no final admission.
5. In the final statement rebuild, a tracked pattern match receives the rebuilt
   remainder of its own immediate statement list as its selected arm body. Its
   other arm(s) receive only their terminal fallback. Return from the list
   rebuild after inserting that match, so the tail is present exactly once.
   Prefix statements and the RHS remain in their original evaluation order.
6. Clean arm binders, owner renames and constructors using the existing routines.
   The selected arm's token payload list creates fresh final bindings; private
   Binding/Type objects never enter the new body. Ordinary duplicate/name checks
   already ran before this lexical rearrangement and run again where applicable.
7. Count every newly reconstructed Node through the existing global charge
   routine. Moving a tail adds no Node compared with its explicit-match control:
   the manually derived keep14/replace16 filler and global44/46 constants apply.
   Keep helper charges, raw preflight, parser/file/graph caps and final ordinary
   Checked construction without the prospective failure callback.
8. Retain the existing unmarked-helper restoration and metadata behavior.
   This proposal introduces no grammar, Core operation, ABI or runtime root.

First gate remains one scalar Result pattern and one marked acquisition in the
eligible function, without loops. Exact handling of extra owner-producing calls,
pattern placement/nesting and Result tags must agree with the frozen contract;
do not accidentally advertise broader admission from a permissive transform.

Independent review should challenge identity stability, duplicate local scope,
terminal fallback custody, prefix/tail evaluation, constructor qualification,
cleanup after consumed close, cumulative budgets and final checking. Removing
the current guard alone remains incorrect. No compiler/test/import/target was
run for this design note.
