# Keeping an older owner live

[The prefix client](owner-prefix.vive) acquires two vectors. It transfers
the newer one to the helper, then reads the older one. If the newer helper
[refuses before settlement](before-terminal-trap.vive), the caller still
releases the older vector. The [public caller](import-public-take.vive)
uses the [re-exported helper](ownerlib.vive) from a separate module.
See the [component replay](../README.md) for the command and observations.

## Original additions

The literal edits and original public-body rejection in
[CASES.json](CASES.json) are historical. Public consuming helpers can now
be called from other modules.

These controls are separately authorized additions; original packet Sources,
five refusals and eight histories remain unchanged. All execution is UNRUN by
this independent author; no compiler implementation was inspected.

`owner-prefix.vive` acquires an older owner with one seed value, then a newer
owner with another seed value. Both are the existing Numbers/vector[word]
resource. The private helper takes and settles only the newer/innermost owner.
The caller then pops and releases its retained older owner. This uses the
existing two-owner ordinary caller budget, not a broader ownership profile.
The fixed input count=1 is retained for the four-input observer shape; this
literal pushes one value into each owner without a count loop.

Three manual histories use [1,7,1,guard] and expected requests [8,8], two
successful allocations and two releases: success exposes Complete(14,0,0),
controlled helper Err(0) exposes Refused(7,0,0), and the single exact helper
preterminal conversion-trap recipe leaves four sentinels unpublished. On that
trap the helper settles the transferred newer owner, and caller cleanup must
settle only older. Replaying caller cleanup for newer would double-finalize;
skipping older would leak. These are independent expectations, not measurements.

`ownerlib.vive` exposes a public Numbers resource and public domains throughout
its public ordinary consuming helper signature. Its explicit public provider
prototypes remain in the resource's defining module; discard is checked and
private. The importing scalar client invokes that helper. S_RESOURCE must
reject the **public ordinary take body** before/after linking consistently;
a private-type visibility failure cannot substitute for this obligation.
This catches Graph losing declaration visibility flags.

The private harness adds two methods for Source admission/emission and the
public-body refusal. Actual three-history Reference/native execution belongs
to Root. Allocator totals alone do not identify cleanup actors or establish a
complete event transcript. No new providers, scopes, views, async operations,
anchored inputs, owning returns or public owning transport are claimed.
