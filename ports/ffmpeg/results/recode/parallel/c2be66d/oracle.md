# Parallel recode acceptance

The macOS arm64 run used command source `c2be66d2fd9df4b24655e6d41ffdbdf43d6b28b3`, compiler `07ba3363cd5da14675a82a273c0977d19c17fa09` and paired stock and Vive-backed FFmpeg 8.1.1 libraries. The serial client was built with the sequential command selected from the same source. The harness generated its stock controls and input media on the same host. [Machine-readable result](oracle-macos-arm64.json)

Each of the five clients matched the 12 stock cases, covering 90 displayed pictures, 10,110 compressed packet bytes and 829,440 decoded YUV bytes. The harness compared FFprobe records for streams, packet clocks with and without timestamp filling, display times and picture types. Its byte comparisons read every compressed packet and every decoded plane. Each diagnostic build also followed all 90 original AVFrame addresses and their three plane and AVBuffer identities from decoder output, through the queue, to every encoder attempt. The harness checks native addresses and thread IDs in each process trace and omits them from the portable result.

The independent Linux x86-64 run used four parallel clients from the same application and compiler revisions and its archived serial client. All five matched their Linux stock build across 90 pictures, 10,099 compressed packet bytes and 829,440 decoded bytes. It used the existing repaired Linux libraries after checking the generated callback C, relevant module and support sources and repaired image-demuxer patch against the referenced implementation. Its original library build is separately attributed as Linux 3a/4f plus the image-demuxer repair. The retained Linux trace set passed the same frame, queue and native lifetime checks. The 517 subprocesses included 34 expected nonzero exits. [Linux result](oracle-linux-x86_64.json)

The ten diagnostic cases exercised a real full queue, cancellation with one picture queued and one still owned by the producer, an eighth-read refusal, a second-write refusal, a send/receive stall, and failures during header, flush, trailer and input/output close. A failed eighth read produced the same seven-picture prefix as stock. When a header succeeded the command attempted the trailer once. Each diagnostic run checked acquisition, release, both worker exits and the decoder join.

For the macOS live pipe test, the harness generated a 320×192 textured stream and supplied its first eight complete packets, 344,615 of 4,457,673 bytes. With the input writer held open, every client returned at a cap of four and matched stock’s four packets, clocks and 368,640 decoded bytes. In both diagnostic builds the decoder reported a real wait for a ninth packet. Closing only the stdout reader then caused an actual `EPIPE` after one muxed packet. The cancellation pipe woke the decoder, one queued picture was released, another offer was refused, all nine native handles were released, and the process returned failure before the input writer closed. Each native caller probe also preserved both prior output words on a same-file refusal and on the second-write failure.

On Linux, the complete texture was 4,460,969 bytes and the eight-packet prefix was 344,608 bytes. The broken-output cases supplied that full prefix. The capped cases returned after 278,528 bytes had actually been supplied, while the input writer was still open. The report records the prepared prefix size and the bytes the writer actually supplied.

To reproduce, provide the stock and Vive-backed FFmpeg build directories, four parallel clients and a serial control. The last two flags retain the raw command logs and a portable JSON record.

```sh
python3 ports/ffmpeg/recode/parallel_check.py \
  --stock-build "$STOCK" --ffmpeg-build "$HYBRID" \
  --serial "$SERIAL/vive-ffmpeg" --public "$PUBLIC/vive-ffmpeg" \
  --diagnostic "$DIAGNOSTIC/vive-ffmpeg" --public-sanitized "$PUBLIC_SAN/vive-ffmpeg" \
  --diagnostic-sanitized "$DIAGNOSTIC_SAN/vive-ffmpeg" \
  --source-revision c2be66d2fd9df4b24655e6d41ffdbdf43d6b28b3 \
  --work "$OUT" --report "$OUT/summary.json"
```
