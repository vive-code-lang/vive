# Inspect the twelve-worker result

[check_saved.py](check_saved.py) reads the fixed `be7b5b589` report and the exact
pure receiver from `3a8386c17`. It executes no worker, compiler or process helper.
It checks all twelve complete request/reply/status records against the frozen
manual packet, actor order and runtime selection, plus all 39 reported files.
The largest complete reply is 9,409 bytes under the unchanged 16 KiB cap.

Root and the author passed normal and optimized saved inspection. Four
[literal controls](check_saved_controls.py) reject a Boolean fact ordinal,
missing loaded member, facts leaked into a fault and a 16,385-byte frame. Each
follows its unchanged positive. The author's first reader incorrectly assumed
an extra input permission mode; its failure/source remain retained. The corrected
reader compares recorded permissions with actual permissions. Root's maintained
edition also includes special permission bits via `stat.S_IMODE`.

The CLI requires explicit selected and recorded run/case roots, a frozen-data
root and the recorded repository prefix. Relocated lookup cannot fall back to
the original live files or rewrite receipt paths. The frozen root supplies the
exact receiver, four manual JSON files, identities and execution selection at
their repository-relative paths.

Twelve successful queries are worker-reported. Twenty snapshot invocations and
eighteen child attempts remain source predictions; the independent inner-child
count stays null. All 139 [release](https://github.com/vive-code-lang/vive/releases/tag/evidence-2026-11-05)
members pass download and standard restore; the maintained reader also passes
on the restored run, cases and frozen roots in both modes. Restore group
`scoped-origin-trusted-variants`. Saved inspection establishes neither execution
authentication nor public context/editor admission. Remaining causal groups
have their own gates.
