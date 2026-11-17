# Video start-code scanning

MPEG video, VC-1, AVC and container readers call FFmpeg's shared start-code scanner. It returns the first position after a start code and its type byte, carrying the previous four bytes across packets. AVC and VC-1 also provide a zero-byte search through their DSP tables. Surface implements both operations using the standard byte-search primitive and the Annex B scanner. The portable zero-byte callback can return the end of its final machine word for nonzero padding. The selected RISC-V Zbb callback can report a zero inside that tail, and RVV checks only the logical buffer. ARMv6 scans aligned halfwords that can contain a start code before checking the short tail. Its two FFmpeg parser callers pass positive lengths. Vive returns zero for an empty buffer. The original ARMv6 assembly returns the low bits of its input address in that case. [Surface implementation](scan.vive)

Build the original and checked FFmpeg 8.1.1 configurations from one source archive. The public test exercises cross-packet state, padding, and the AVC and VC-1 dispatch tables, then compares real compressed packets and frame checksums through pipes.

```sh
P=ports/ffmpeg/h26x/startcode
python3 "$P/build.py" stock --out "$OUT" --archive "$ARCHIVE"
python3 "$P/build.py" vive --out "$OUT" --archive "$ARCHIVE"
python3 "$P/check.py" "$OUT/stock" "$OUT/vive" \
  "$SAMPLES/h264-conformance/BA1_FT_C.264" "$SAMPLES/vc1/SA00040.vc1" "$SAMPLES/mpeg2/sony-ct3.bs"
make -C "$OUT/vive" fate-h264 fate-vc1 fate-mpeg2-field-enc fate-mpeg2-ticket186 fate-mpeg2-ticket6677 SAMPLES="$SAMPLES"
```
