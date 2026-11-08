# Run the N07 guard study

Use a fresh, fully populated, detached linked worktree at `80e823ddefce1503fdd08ce86512c66424a52fa6` and a fresh state directory outside that checkout. The runner verifies the source selection and modifies the study worktree during the mutation controls. Point it at the saved 83-file N07 evidence, the original ELF and the `research.tar.gz` archive selected in the [frozen protocol](../n07-guard-comparison.md). Keep these three inputs outside the disposable checkout. The ELF is the member `docs/research/results/surface-custody-context/sealed-query/normal/inputs/declarations.elf` of the private `surface-sealed-query-20261106.tar.gz` release asset.

Use a copy of the four Python files at the reviewed runner commit. Its Git object must be available in the study worktree's common object store. The producer host uses its original interpreter and alias. On a different host use its own Python and `--runtime control`.

```sh
runner="$study_source/docs/research/qualification_guard/run.py"
/usr/sbin/python3 -I -S -B "$runner" prepare --checkout "$study_checkout" \
  --state "$study_state" --evidence "$n07_saved" --elf "$declarations_elf" \
  --receipts "$research_archive" --runtime producer
/usr/sbin/python3 -I -S -B "$runner" controls "$study_state"
/usr/sbin/python3 -I -S -B "$runner" measure "$study_state" --revision "$study_revision"
```

Preparation reconstructs the existing healthy bundle from the original 43 addressed source members as inert data. The complete installation and runtime selections are checked before sampling. All measurements use a single writer for the dedicated checkout/state. Separate copies of the report prevent instances of the guard from sharing its temporary report file. Each child performs one warm and one timed call. Darwin's native `time -l` reports bytes, and GNU time's `%M` reports KiB. Use `--meter PATH` for a separately installed native time utility.

Retain `inputs.json`, `initially-absent.json`, `controls.json` and `measurement/` from the state directory. The rest of that directory contains the study's copies of existing evidence. The observation files enumerate regular-file reads, including multiple reads of the same named file, along with the observed directory/alias sets, interpreter, Git administrative paths, report destinations and Python module origins. Logical read counts describe input bytes seen by the process. Native elapsed time and process peak RSS include different parts of startup and enrollment as specified in the protocol.

Where an unprivileged Linux file-system call trace is available, this separate untimed probe records the common runtime, Git and snapshot file access as well. Review machine-local path names before publishing a trace.

```sh
strace -f -qq -e trace=%file -o "$study_state/snapshot-files.trace" \
  /usr/sbin/python3 -I -S -B "$runner" worker "$study_state" snapshot
```

The dedicated state retains failed attempts. Use separate new state for a new formal run. Remove the disposable checkout after the retained results and any review handoff are verified.
