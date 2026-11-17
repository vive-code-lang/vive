# Public packet queue checks

`null` receives into the caller's packet shell. `text2movsub` detaches a heap shell and writes a length-prefixed subtitle into a new packet. The same public client drives send, receive, drain and flush through both filters.

A busy queue refuses a borrowed packet before converting it to a refcounted packet. An allocation failure during conversion preserves the caller's data, timestamps, side data and opaque reference. A successful retry takes a copy. The client changes the original bytes before receiving the converted packet.

Denying allocation still permits the null filter to return the original buffer and input data offset. In the subtitle filter the first failed allocation leaves the pending packet available for retry. Allowing the replacement shell and denying the larger subtitle output consumes the detached input. External aliases and release counts distinguish these cases.

Both a null pointer and an empty packet can signal EOF while a packet remains queued. A later send returns EINVAL and receive returns EOF until flush releases the pending reference. Separate cases submit zero bytes with side data alone or with a nonnull data pointer. Both are ordinary inputs.

Supply stock and checked FFmpeg build directories containing `null` and `text2movsub`, and the archive used by the checked build. The checker links both public clients, compares their operation traces, and inspects the shared BSF object's imports. It then changes the Vive source to give a pending packet precedence over EOF and relinks the same FFmpeg objects. Both filters must now report EAGAIN for a late send and deliver the queued packet.

```sh
python3 ports/ffmpeg/bsf/packet_queue/check.py \
  --stock "$stock" --vive "$checked" --library "$link/libvive_bsf_queue.a" \
  --work /tmp/vive-bsf-queue-check
```
