# Registered Motion JPEG tables

FFmpeg 8.1.1 calls these procedures from its original `libavcodec/mjpegdec.o`. Vive reads quantization selectors and 8/16-bit coefficients, checks Huffman class and code lengths, and copies the defined symbols after FFmpeg constructs the VLC tables.

FFmpeg retains the VLC allocator, decoder context, error logger and other frame decoding stages.

The timings below were measured on private FFmpeg builds at the source revisions named in each table. The public-source replay at `affd618f` separately built three registered products with public Core `3d9a3b73`. Each matched stock on 69 invocations and 91,127,258 decoded bytes. Repeating the six bit-copy builds and nine registered exports with Core `c1da8796` and source composition `f4c1bd49` produced identical generated C and identical machine text in the three original MJPEG callers. The separately repaired native DHT reader appears only in its named comparison. [Public functional results](public-source-linux.json)

At `e2d3e20a`, each Clang linkage mode and GCC ASan/UBSan matched the original decoder through 811 marker calls, including 423 refusals. The comparison includes cursor positions, log order, quantization matrices, used Huffman symbols and every live VLC. Across 16 original files, all 48 command forms matched on status, frame properties and 33,737,494 decoded bytes. An edit that stores one in place of each quantization coefficient changed 8,194 of 8,256 decoded bytes in an original JPEG. Rejecting the AC Huffman table prevented the decode. Changing only the unused Huffman suffix changed 123,702 table bytes and preserved the decoded pixels. [Table-reader results](tables-linux.json)

At `62b3b7df`, the common length reader also serves SOF, SOS, APP and COM. A zero- or one-byte DQT/DHT field at a guard page faults in the original reader and in `e2d3e20a`. The checked reader returns invalid data and advances by zero or one on the four corresponding inputs. Of 811 padded FFmpeg marker calls, 60 intentionally consume fewer bytes than stock. The other decoded state, diagnostic values and error statuses match. The same media and twelve upstream FATE targets passed in all three builds. [Bounded-reader results](segment-linux.json)

The original DHT reader copied all 256 slots from a stack array after initializing only the declared symbol count. The direct native correction at `d5c7eb51` copies the defined prefix and zeros the remaining slots. Across 811 states, changing Clang’s automatic initialization from zero to pattern changed 123,623 stock table bytes. This includes 24,174 slots that the original VAAPI code copies. The corrected native and Vive tables agreed on all 1,660,928 bytes under both initializers. CPU frame outputs and all twelve upstream tests matched in separate ordinary and sanitizer builds of the native fix. The VAAPI observation concerns the actual parameter layout. Hardware decode was outside this run. [Native patch](../../upstream/mjpeg-huffman-padding.patch) · [Paired measurements](native-padding-linux.json)

At `71ded467`, MJPEG and MXPEG call the checked marker finder. The ordinary software decoder uses it alongside checked byte search, copy and zero-fill to remove stuffing and delimit restart markers. Stock and all three selected builds matched 8,892 marker/scan calls, including four real allocation failures. Seventeen original films and images produced 323 frame records and 89,033,494 decoded bytes across 51 command forms. Stock produced three interleavings of identical filter and encoder shutdown messages in 96 runs of a late-index MOV pipe. All returned 183 with zero output. The grader preserves the order of every message from each worker.

Changing only the stuffed byte from FF to FE changed output byte 8 in the original baseline JPEG, byte 32 in the field-order AVI and byte 120 in the MXPEG movie. Twenty unchanged MXPEG decodes gave identical pixels. After deliberately damaging the compressed stream, repeated decodes of the same altered binary differed by as many as 2,266,894 bytes. Those altered outputs demonstrate that the checked procedure ran. [Original and altered outputs](scan-linux.json)

| Input | Resident decoder / stock | Complete command / stock |
| --- | ---: | ---: |
| Baseline JPEG | 1.014 | 0.992 |
| SMJPEG movie | 0.995 | 1.004 |
| Field-order AVI | 1.001 | 1.003 |
| MXPEG movie | 0.985 | 0.995 |

CPU 16 ran 36 accepted groups per input and scope, six per permutation of stock, the previous checked decoder and the new checked decoder. Each resident trial opens, feeds, drains and closes a decoder on in-memory original packets. Complete commands include demux and rawvideo output. The previous decoder was rebuilt with the same MXPEG configuration. [Individual timings](scan-timing.tsv)

At `0c0ad525`, the registered JPEG-LS reader removes one stuffed bit after an FF byte. It appends the remaining bytes with the stdlib `bits_copy_bytes` operation at the current bit cursor. The DRI reader changes the restart interval only after reading its complete four-byte segment. Both native storage and the hardware-specific raw scan path remain in FFmpeg.

All five builds passed the same 19 upstream tests. The three selected builds reproduced 91,127,258 decoded bytes and 335 frame records across 69 file, pipe and seek commands. Their 8,922 direct marker and scan observations matched the stock padded reader. Ending the input against an inaccessible page caused 15 native JPEG-LS scan faults and four native DRI faults in 28 cases. Vive handled all 28. With the truncated bytes `00 04 a5`, stock with normal padding reads an interval of 42,240. Vive reports invalid data, consumes the two length bytes and preserves the previous interval.

Changing only the stuffed bit altered pixels in all six original JPEG-LS images. Forcing the restart interval to zero changed 33,395 output bytes in each of the two images with restart markers. The four originals without restart markers retained identical output. [Guard, media and mutation results](jpegls-linux.json)

| Original image | Resident decoder / stock | Complete command / stock |
| --- | ---: | ---: |
| `4.jls` | 1.0006 | 1.0033 |
| `128.jls` | 0.9972 | 0.9970 |
| `ilv0_rst.jls` | 1.0040 | 1.0029 |
| `ilv1_rst.jls` | 1.0010 | 1.0043 |

Each cell contains 36 accepted comparisons across the six orders of stock, `71ded467` and `0c0ad525`, built with the same decoder registry. The receipt includes individual CPU times, rejected groups and sibling idle ticks. [Individual timings](jpegls-timing.tsv)

Use `build.py stock` and `build.py vive --local-exports` on the pinned FFmpeg archive. Supply `--out`, `--core` and `--archive`. Use `check.py` for registered state and `products.py` for file, pipe and seek comparisons. For `62b3b7df`, pass `--bounded-length` to the state grade and run `short_input.py` on the stock and selected builds. `controls.py` rebuilds altered source rules in the original registration and emits their decoded pixel differences. `padding.py` requires the original build, a separately patched native build, the `e2d3e20a` build and a `markers.bin` emitted by the state grade.

In the original native `ff_copy_bits`, the tail expression read 16 bits even when the remainder needed one byte or none. On exactly sized buffers that ended at an inaccessible page, stock faulted in 208 of 320 length/alignment cases. The optional [native patch](../../upstream/mjpeg-copy-bits-tail.patch) reads a second byte only when the tail needs it. All 320 cases passed with both Clang and sanitized GCC, and the original JPEG-LS scan reader passed all 19 exact-length inputs. Four separate DRI faults remained. The two corrected original FFmpeg programs each matched stock on 69 commands and all 19 upstream tests. [Native comparison](native-bit-tail-linux.json)
