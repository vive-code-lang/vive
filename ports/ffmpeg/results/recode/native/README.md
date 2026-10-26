# Native ownership, pipes and refusal results

Vive `a096baa` uses one successful input and output per command. The first attempted input can fail and be retried. A successful input remains claimed for the invocation, including after the caller closes it. A new command starts with a fresh claim. Native stream selection checks the supplied index before dereferencing FFmpeg’s stream array. [Executable fixture](../../../recode/native_check.c) · [Portable replay](../../../recode/native_check.py)

The earlier prototype accepted a decoder input at the wrong close operation and leaked a 49-byte identity allocation. A second accepted program closed an input, retained its encoder, and reopened the configured pathname after a replacement. Its writer truncated the original 4,177-byte file to a 610-byte Matroska file. The shipping source gives the recode input a distinct type, closes the state belonging to the actual acquired handle, and refuses the second acquisition. Both files in the corrected replacement test retained all 4,177 bytes. Two new jobs in the same process each recovered from an initial missing file. [Before-and-after observations](ownership-flow.json)

The exact macOS release and client-sanitizer builds retained packet and frame identities across backpressure. In the natural 29-picture case each codec refused a send 26 times. Eleven input packets remained pending across an encoder refusal before the decoder accepted them. A deliberately failed packet write while both inputs were live released both references. All seven registered handles were released on every tested exit. The package includes the actual pipe, display-matrix, stream-index and write-fault results plus the small rotation pair and the fault replayer. [Mac run summary](macos-summary.json) · [Fixtures and traces](macos-evidence.tar.gz)

The exact Linux builds also passed twelve pipe cases and twelve flow cases across the two diagnostic profiles. A separate run injected twelve failures in each of those profiles. A read failure retained the seven-picture stock prefix. A late trailer or close error returned failure after the complete stock output. Failed exports preserved both caller result words. The native client and generated C were instrumented in the sanitizer runs; the FFmpeg archives retained ordinary release flags. [Linux build and flow summary](linux-summary.json) · [Linux fault results](linux-faults.json) · [Two-host packet and pixel comparisons](../checked/)

With a previously built corpus, run the isolated native probe from the repository root. Add `--sanitize` with the matching instrumented build.

```sh
python3 ports/ffmpeg/recode/native_check.py --app-build "$OUT/public" \
  --ffmpeg-build "$HYBRID" --input "$OUT/corpus/source-29.mkv"
```
