# Replay of the Mac refusal traces

The strengthened checker accepted the ten saved independent failure logs from the filtered application `9e5bd7eff6890479ecba83b62c3e1c100e28e1a7` and two additional third-write logs from the canonical checker. It rejected 90 deliberately altered logs. This was an offline replay of existing stderr and the archived failure report. [Replay receipt](refusal-replay.json) · [Replay program](refusal_replay.py)

| Captures | Observed result |
| --- | --- |
| Four input/output aliases across public, diagnostic, and their sanitized builds | All reported exactly `vive-ffmpeg: write Matroska header: Invalid argument`. The two diagnostic logs also showed release of outstanding handles, one cancellation, both workers finishing, decoder join, and zero header/trailer admissions. |
| Hard eighth read in both independent diagnostic builds | Seven complete filtered pictures were accepted before the job failed. |
| Third mux write in both independent and both canonical diagnostic builds | Two attempts completed successfully. The third recorded rejection ordinal 3 and error −22 on the same packet. Each trace contains one cancellation, at least one transformed picture and no subsequent write attempt, write outcome or encoder flush. |
| Full-queue cancellation in both independent diagnostic builds | One queued picture was dropped, one producer offer was refused, and no picture was transformed. |

The independent run had already verified exit status 1 in each case, unchanged input bytes on alias refusal, and the two committed stock packets totaling 255 bytes after the failed write. The replay checks the original exit and alias observations against the archived report and validates the trace again. It does not decode media or recheck the byte contents of the files. The header error identifies the observed failure site and error class. The original same-input/output arguments and intact file supply the alias evidence. [Original observations](faults.json) · [Run provenance](functional.md)

The mutations cover missing or conflicting alias diagnostics, header admission after refusal, missing read and queue refusal evidence, missing writes, reordered rejection/error, wrong ordinal, errno or packet, and extra attempts or outcomes. An encoder flush is rejected on success, retry, EOF, error or injected refusal. As a separate control, adding a decoder flush leaves the write-specific assertion satisfied in all four logs. The replay supplies Darwin `EAGAIN = 35` to the archived trace parser so it can also read the Mac traces on another host.

The original published checker is preserved at `8fd19af87cf2b28981c8335c24541c0b305b8dbc`. Its bytes match `m5-runtime/published/check.py` in the retained packet. The packet also retains the separate source snapshots for the primary independent run and the supplemental fault run under `m5-runtime/source-at-launch/`. The assertions in this replay were added after those executions. [Original published checker](https://github.com/vive-code-lang/vive/blob/8fd19af87cf2b28981c8335c24541c0b305b8dbc/ports/ffmpeg/results/recode/hflip/9e5bd7e/macos/check.py) · [Current checker](check.py)

From the repository root, use the retained runtime packet and the original application’s helper tree.

```sh
app=9e5bd7eff6890479ecba83b62c3e1c100e28e1a7
dir=ports/ffmpeg/results/recode/hflip/9e5bd7e/macos
python3 "$dir/refusal_replay.py" \
  .research-cache/ffmpeg/hflip-build-evidence/m5-runtime-evidence.tar.gz \
  --helpers ".research-cache/ffmpeg/releases/$app/ports/ffmpeg" \
  --report /tmp/vive-hflip-m5-refusal-replay.json
cmp /tmp/vive-hflip-m5-refusal-replay.json "$dir/refusal-replay.json"
```
