# AES counter-mode streams

FFmpeg uses AES-CTR for MP4 Common Encryption. Configure `--enable-libvive-aesctr` to use the [Surface stream](ctr.vive) through `libavutil/aes_ctr.h`. The stream retains unused keystream bytes across calls. A new block increments the low, big-endian 64-bit counter. Advancing the packet IV increments the high half, clears the low half and discards the remaining keystream.

The mode calls the independent `av_aes_crypt` primitive for each counter block. Select `--enable-libvive-aes` to use the checked AES provider as well. The native adapter supplies allocation, randomness, the AES block interface and the positions of overlapping byte ranges. The Surface code handles the order of reads and writes, including in-place streams and inputs that borrow the current IV.

Run `make fate-aes_ctr` and the public known-answer and streaming comparison:

```sh
python3 ports/ffmpeg/avutil/compare_client.py ports/ffmpeg/avutil/aes_ctr/check.c --stock "$STOCK" --vive "$VIVE" --work /tmp/vive-aes-ctr
```
