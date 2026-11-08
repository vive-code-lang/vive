# Filesystem postconditions before controller implementation

This pre-controller addendum clarifies the frozen manual at `48600144e`.
It changes no request, reply, source literal, refusal or manifest member.
No worker, controller, installation or execution authority is selected here.

The controller must compare an independently selected expected poststate, not
accept an observed reply as its own input oracle. Record original and final
six-field identities: device, inode, size, modification time, change time and
mode. A permitted transition is limited to the following explicit case.

| Worker | Required filesystem poststate |
| --- | --- |
| Every healthy worker | Exact original nodes, bytes, modes, identities and alias targets |
| N06 fault | Selected Source has the same device/inode/mode and exact 774-byte source-plus-LF object; record its size/times as the selected changed file. Every other node retains its original state. |
| N07 fault | Only the selected alias changes from A to B. Its providers directory retains device/inode/mode and exact final names; record its size/times without requiring equality. All regular files and all other directories retain complete original identities. |
| N09/N10 faults | Every filesystem node remains unchanged; their selected mutations are in memory only. |

For each N07 root, `providers/` begins and ends with exactly these names:

```text
A.vive
B.vive
reader.vive
selected.vive
```

Both regular referents, the wrapper and the Source retain their complete
identities, modes and bytes. The original alias names `A.vive`; the final alias
names `B.vive`. Both link texts have six UTF-8 bytes and mode `0777`. A fresh
`.selected-next.vive` symlink is allocated while the original alias still exists,
then atomically replaces it in the same directory. Record and require a distinct
final symlink inode on the original device. No temporary name may remain.

Creating and replacing directory entries can change the providers directory's
size, modification time and change time even when its final names match. Those
three fields are observations, not predicted equalities. Its device, inode,
directory kind and permissions remain invariant. Replacing the directory,
redirecting it, adding a name or changing an unrelated regular file must refuse.
This is a specific N07 postcondition, not a generic directory or `case_stamp`
exemption.

An unexpected filesystem failure, missing node, preexisting temporary name or
wrong final state is a failed attempt. Preserve its evidence; do not remove
unknown nodes, restore the old state to hide a failure, or count a generic error
as the selected provider refusal. For in-memory N09/N10 changes, keep the manual's
source-reach argument distinct from independent mutation telemetry, which is not
provided by this protocol.
