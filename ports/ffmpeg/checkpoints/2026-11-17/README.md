# FFmpeg source checkpoint, November 17, 2026

The final authoring snapshot is **bdc4104d9e05081c3bed69815405da604251ab40**. The initial capture, **4869faf33c89b7ffbbc15716b9a50b1e5a4a2edf**, is its ancestor. It preserves 5,689 new or changed paths in 371 subsystem commits. A further 1,054 authored paths already matched the published source when the snapshot was taken.

The snapshot includes partial conversions, tests that still need to run, and individually qualified providers awaiting combined integration. The [qualification report](QUALIFICATION.md) lists the tested configurations, complete FATE results and remaining work. See [the subsystem revisions](source-groups.json) to inspect the original source paths. To extract the complete snapshot into a separate directory, run:

```sh
mkdir ffmpeg-checkpoint
git archive bdc4104d9e05081c3bed69815405da604251ab40 | tar -x -C ffmpeg-checkpoint
```

The first parent of the checkpoint merge retains the normal registered product. Pin the full source revision above when continuing work on registrations awaiting integration.

The [publication ledger](publication.json) records each received handoff and its Git revision. The [path ledger](paths.json) lists the source preserved outside the ordinary checkout and any uncommitted authored paths.
