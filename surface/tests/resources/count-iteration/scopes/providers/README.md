# Checked provider prerequisites

These are source-only fixtures; admission, snapshots, raw-leaf adaptation and
native qualification are **unrun**. [Provenance](provenance.json) binds the
original Reader provider, observer and adapters to their Git objects.

`lease.vive` changes only four declaration lines of the original Reader
provider: the private nominal becomes Lease, and the public wrapper procedures
become `acquire_lease`, `pulse_lease` and `release_lease`. Bodies, raw foreign
declarations, `vloop_*` C names and evaluation order are unchanged.

| Procedure | Entry | Ok exit | Err exit |
| --- | --- | --- | --- |
| acquire_lease | Vacant owner and data | New Lease and data | Data; no Lease |
| pulse_lease | Exact live Lease; vacant data | Same Lease and data | Same Lease and data |
| release_lease | Exact live Lease; vacant data | Data; no Lease | Data; no Lease |

The handle remains private; callers cannot unpack or duplicate it. Native grant
authority belongs to this new declaring file. The old Reader provider, Source
client or generated importing Core file cannot grant its foreign leaves.

The existing scripted replacement matches the three unchanged `raw_*`
declarations. The qualified close-payload adapter modifies only successful
raw-close payloads after consumption. Reuse requires an exact reversible
comparison on these provider bytes and direct Done1 qualification. Scripted
state does not witness native FILE/token identity.

`retained.vive` preserves the entire original Reader provider as a prefix and
adds `refuse_close_reader`. Its declared success consumes, while error retains
the exact original Reader. The fixture always returns error zero without
touching the owner; its success is unreachable. This is a role-admission
neighbor, not a two-outcome runtime qualification.

The two N09 templates select that terminal through an intentionally incompatible
`take` prototype. The no-count case isolates `S_LIBRARY` from the R2 baseline;
the count case first has today's `S_SCOPE`, then must expose the same role
refusal after R2. Replacing the selected terminal with `close_reader` from the
same complete provider supplies a positive role control. Do not use a mismatched
HeldChoice fixture or a missing provider as the expected refusal.
