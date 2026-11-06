# Required refusal neighbors

All are proposed independent files, not functions to concatenate into one
invalid module. Current count/marker mixtures first refuse `S_SCOPE` under
S-ITER-001/002; that is a preserved baseline, not a fresh result. Future codes
below are predictions for the proposed eligible R2 slice. The initial N07/N09/N10 and public/import predictions were resolved by
manual source review before implementation; see REVIEW.md. No code here is an
observed candidate result.
Never count a missing provider, syntax error or wrong-arity call as a custody
refusal.

For the snippets, use this complete common header, followed by exactly one
offered body. Substitute only `@POLICY@` with `keep` or `replace`.

```vive
module r2_refusal_neighbor;
domain Count = 0..3;
domain Total = 0..255;
domain Code = 0..63;
domain Done = 0..0;
resource Reader using close_reader;
open_reader() -> Result[Reader,Code];
close_reader(take reader:Reader) -> Result[Done,Code];
```

| ID | Offered change or body below | Must refuse because | Prospective code / authority |
| --- | --- | --- | --- |
| N01 | Consume then `continue` | Exact entry owner absent on continuing edge | `S_RESOURCE`; S-ITER-002, S-OWNER-005/012 |
| N02 | N01 with `break` instead of `continue` | Break preserves the loop-entry Binding too | `S_RESOURCE`; same rules |
| N03 | N01 with the `continue;` removed | Fallthrough/backedge still requires that Binding | `S_RESOURCE`; same rules |
| N04 | Return success with live marked owner | A marker does not install successful cleanup | `S_RESOURCE`; S-OWNER-012 |
| N05 | Mark acquisition inside constant-zero count | Every body checks; acquisition must be outside every loop | `S_SCOPE`; S-OWNER-012, S-ITER-001/002 |
| N06 | Owner alias assignment in a loop | Source owner cannot be copied into another Binding | `S_RESOURCE`; S-OWNER-001, VC-004 |
| N07 | Shadow the owner name with a scalar, then pass that scalar as owner | Same spelling cannot substitute for the live owner identity | `S_TYPE`; ordinary argument typing precedes custody |
| N08 | Private `edit` helper consumes its input then returns | Owning-caller return permission does not belong to a retained helper | `S_RESOURCE`; S-OWNER-004, S-ITER-002 |
| N09 | Reuse `policy.vive.in` with a checked terminal whose Err retains its owner | Finalizer must consume on both exits; no implicit retry/forget | `S_LIBRARY`; matched checked provider fails the take role |
| N10 | Return a dynamic Result with live owner | Only the supported explicit failure forms select scope settlement | `S_RESOURCE`; S-OWNER-012 |
| N11 | Assign the count index | Index immutability remains by Binding identity | `S_CONTROL`; S-ITER-001 |

N01 body:

```vive
pub run(limit:Count) -> Result[Total,Code] {
  using @POLICY@ h := open_reader();
  for i in 0..limit { done := close_reader(h)?; continue; }
  done := close_reader(h)?;
  return Ok(0);
}
```

N04 body:

```vive
pub run(limit:Count) -> Result[Total,Code] {
  using @POLICY@ h := open_reader();
  for i in 0..limit { return Ok(0); }
  done := close_reader(h)?;
  return Ok(0);
}
```

N05 body (the loop exit has no missing successful duty):

```vive
pub run(limit:Count) -> Result[Total,Code] {
  for i in 0..Count(0) {
    using @POLICY@ h := open_reader();
    done := close_reader(h)?;
  }
  return Ok(0);
}
```

N06 body:

```vive
pub run(limit:Count) -> Result[Total,Code] {
  using @POLICY@ h := open_reader();
  for i in 0..limit { alias := h; }
  done := close_reader(h)?;
  return Ok(0);
}
```

N07 replaces only N06's count body with
`{ h:Code := 0; done := close_reader(h)?; }`. The outer owner remains live;
the inner scalar is a different Binding. Compare the admitted scalar shadow
R28: equal spelling alone is neither permission nor a reason to reject.

N08 has these two bodies after the common header:

```vive
bad(edit h:Reader,limit:Count) -> Result[Total,Code] {
  for i in 0..limit { done := close_reader(h)?; return Ok(0); }
  return Ok(0);
}
pub run(limit:Count) -> Result[Total,Code] {
  using @POLICY@ h := open_reader();
  value := bad(h,limit)?;
  done := close_reader(h)?;
  return Ok(value);
}
```

N10 body (Result local is copyable, not itself a linear failure duty):

```vive
pub run(limit:Count) -> Result[Total,Code] {
  using @POLICY@ h := open_reader();
  for i in 0..limit {}
  answer:Result[Total,Code] := Err(0);
  return answer;
}
```

N11 replaces only N06's count body with `{ i = i; }`. It remains invalid
even if the endpoint is known zero.

Required whole-graph/profile neighbors are **static refusals**, not new runtime
cross-products:

- Two markers in the loop-bearing function, including sequential rather than
  simultaneously live markers: `S_SCOPE`, S-OWNER-012's exactly-one restriction.
  Mixed-policy rejection is already covered by existing non-count rules; do not
  pretend this two-marker fixture causally isolates it from the count limit.
- Incoming owner on a marked function remains `S_SCOPE`. Public resource
  declarations and imported owner/count graphs require `S_RESOURCE`, preserving
  the complete R1 preflight priority before marked-loop dispatch. The older while
  manifest `surface/tests/resources/failure-scope/loops/admission/cases.json`.
  Keep at least one unused imported/unused function witness so reachability
  pruning cannot grant admission.
- Pending/no-terminal/view duties, private operation units, builtin Bytes/Words,
  resource-role explicit CoreTarget, owning stored sums and public owner ABI:
  preserve refusal. Preserve pending/operation `S_OPERATION`, builtin host/span `S_VIEW`, and
  explicit-resource/public-owner/owning-sum `S_RESOURCE` priority; do not mask
  these with a missing terminal/provider. S-ITER-002 retains these
  separate profile boundaries.
- Direct or transitive acquisition in active loops, even with an empty entry
  tuple or zero endpoint: preserve refusal. Existing actual offered sources in
  `surface/tests/resources/count-iteration/acquirers/` and
  `rejections/sources/acquire-without-entry-owner-in-loop/` are independent
  anchors. Balanced cleanup does not make the profile exclusion a custody
  unsoundness claim. Endpoint preheaders inherit their outer context; do not
  accidentally authorize acquisition inside an enclosing count/while loop.

N09 needs a distinct **checked** Core provider showing the retained Err
occupancy. The existing
`surface/tests/resources/failure-scope/retained-provider.vive` demonstrates the
different consuming-success/retained-error contract for `HeldChoice`; it cannot
be passed to these Reader prototypes and counted as the intended refusal.
Admit the matching `providers/retained.vive` neighbor before executing N09.
