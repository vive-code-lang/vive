# Historical FFmpeg source snapshots

The private review commits for these experiments are absent from GitHub. The base commit in `revisions.json` is public. Each profile lists the files used by its original builder, executable and benchmark client. Files shared with the public base come directly from Git. The adjacent patches retain the original changes to the selected files, including changes between symlinks and regular files.

`prepare.py stage` reconstructs each source directory from the public base and its patch. The `revision` file records the original full Git revision. The source keeps the copyright and license notices attached to the original files. The separate upstream FFmpeg release archive and external FATE media are supplied at setup.

To inspect or regenerate one patch from a repository containing the original review commit, use the two revisions and file list in `revisions.json` with `git diff --no-renames --binary --diff-filter=AMT BASE REVISION -- FILES...`. Ordinary benchmark runs need only the public base and the retained changes.

The two original Core exporters are described in `issuers.json`. Both use public ancestor `fc01098a76a842292696867386f403ade86cc680`. Their retained changes cover the Lean modules imported by `NativeMain`, its Lake input, the runtime headers and its package files. `prepare.py compiler issuer-f88 issuer-probe --sources DIR` stages them and builds each executable with Lean 4.19.0. The port snapshots also carry the upstream FFmpeg license texts from the public base.
