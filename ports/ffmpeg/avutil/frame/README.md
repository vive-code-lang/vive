# AVFrame

All 18 public functions defined in FFmpeg 8.1.1’s `libavutil/frame.c` use this provider when configured with `--enable-libvive-frame`.

| Surface source | Operations |
| --- | --- |
| [lifetime.vive](lifetime.vive) | Allocate, free, unreference, clone, move, reference and replace frames. Copy metadata and side-data references or payloads. |
| [storage.vive](storage.vive) | Allocate aligned video planes, packed audio and extended planar audio through `av_frame_get_buffer`. |
| [access.vive](access.vive) | Copy media data, test or acquire writability, locate a plane’s owning buffer, and add, find or remove side data. |
| [crop.vive](crop.vive) | Validate a crop, compute subsampled plane offsets, preserve alignment and publish the new dimensions. |
| [fields.vive](fields.vive) | Declare the scalar fields copied between FFmpeg structs. The build projects those declarations into native field assignments. |

The C adapters expose the FFmpeg struct layout, allocator and reference-counted services. Image layout, sample copying, dictionaries, channel layouts, side-data containers and hardware transfer remain calls to their respective libavutil APIs. A user buffer finalizer can change a frame while a reference is being released. The lifetime code rereads the extended buffer table after each such release.

Two failure and replacement cases correct the pinned upstream implementation. Replacing a 12-plane audio frame with a two-channel frame clears the removed table’s count. If `av_frame_make_writable` copies a custom channel map and then fails to acquire storage, it releases the temporary map before returning the error.

Run the public client against two configured builds.

```sh
python3 ports/ffmpeg/avutil/compare_client.py ports/ffmpeg/avutil/frame/check.c \
  --stock "$BUILD/stock" --vive "$BUILD/vive" --work /tmp/vive-frame-check
```

The client exercises reentrant buffer finalizers, borrowed images with negative stride, shallow and deep side-data copies, writable clones, packed and extended planar audio, crop geometry and allocator refusal. Pass `replace-extended` to either client executable to inspect the count after the extended table is removed.
