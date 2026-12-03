# Trace a call through libavcodec

Start here when several codecs show the same problem. The shared FFmpeg
code selects and opens a codec, manages packets and frame buffers, dispatches
work, and drains and closes the context. Each provider replaces a specific
part of that path. For a change to a bitstream or sample algorithm, start
with the [codec guide](../codecs.md).

| Where the behavior changes | Provider guide |
| --- | --- |
| Finding a codec by ID or name, or asking what it accepts | [Descriptor and profile registry](registry/README.md) · [Supported configuration queries](capabilities/README.md) · [Formatted descriptions](description/README.md) |
| Creating or opening a codec context | [Context defaults and option classes](options/README.md) · [Copying codec parameters](parameters/README.md) · [Open, flush and close](lifecycle/README.md) |
| Transferring encoded data or metadata | [Packet references, queues and side data](packet/README.md) · [Mapping packet side data to frame side data](side_map/README.md) |
| Allocating storage for a decoded picture | [Dimensions and alignment](geometry/README.md) · [Default frame buffers and pools](get_buffer/README.md) · [Shared AVFrame operations](../avutil/frame/README.md) |
| Assigning an audio packet's timing | [Duration and bitrate helpers](audio_duration/README.md) · [Encoder timestamp queue](audio_queue/README.md) |
| Deciding when a picture is ready for another worker | [Thread selection and slice jobs](threads/README.md) · [Decoder frame workers](threadframe/README.md) · [Pooled frames and progress counters](progressframe/README.md) · [Encoder packet ordering](encoder_threads/README.md) |
| Reading or writing auxiliary codec fields | [Padded bytes, codec metadata and timecode helpers](utilities/README.md) |

## Check the shared operation

For example, if an encoded packet loses metadata after a reference transfer,
compare the [packet client](packet/check.c) before running a whole encode.
It uses the public packet API and can isolate copy, allocation and release
behavior. Follow the [paired client commands](../libraries.md#compare-a-public-c-client).
Then recheck the codec and muxer that use the packet. If the client agrees
but the encoded stream differs, inspect whether the encoder set the metadata
on its output and whether the muxer read it. [Codec comparisons](../codecs.md#run-a-focused-comparison) ·
[Container guides](../libraries.md#choose-the-container)
