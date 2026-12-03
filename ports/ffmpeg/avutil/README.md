# Find a shared operation in libavutil

Several FFmpeg libraries call the same utility functions. For example, a
packet and a frame can both own a reference to an `AVBuffer`. If a failure
appears only when one of them acquires a writable copy, start at the buffer
and frame guides. They describe which bytes are copied and what happens to
the original reference when allocation fails. Then check the [codec caller](../avcodec/README.md)
that requested the copy.

## Objects, storage and workers

| What to inspect | Provider guides |
| --- | --- |
| Allocation, resize or last release | [Memory](memory/README.md) · [Buffers and pools](buffer/README.md) · [Reference-counted objects](refstruct/README.md) |
| Copying a picture or attaching metadata | [Frames](frame/README.md) · [Side-data arrays](side_data/README.md) · [HDR10+](hdr_plus/README.md) · [Dolby Vision](dovi_metadata/README.md) · [IAMF objects](iamf_objects/README.md) · [Encryption metadata](encryption_info/README.md) |
| Passing work between callers | [Task executors](executor/README.md) · [Slice threads](slicethread/README.md) · [Message queues](threadmessage/README.md) |
| Storing a sequence or looking up an entry | [Data and audio FIFOs](fifo/README.md) · [Pooled container FIFO](container_fifo/README.md) · [Dictionary](dict/README.md) · [Tree](tree/README.md) |

## Options, strings and diagnostics

Start with the [AVOption provider table](OPTIONS.md) to find the configure
option for a getter or setter. A string supplied to a setter may itself
borrow from an option that is about to be replaced. The [string parser
guide](option_string/README.md) follows ownership through that call.

| What to inspect | Provider guides |
| --- | --- |
| Parsing an option | [Text assignment](option_parse_values/README.md) · [Numeric expressions](option_expression/README.md) · [Typed media values](option_values/README.md) · [Arrays](option_arrays/README.md) |
| Printing options or failures | [Option values as text](option_render/README.md) · [Help listing](option_listing/README.md) · [Logging](logging/README.md) · [Error messages](errors/README.md) |
| Scanning text into values | [Tokenizers](text/README.md) · [Formatted input](scan/README.md) · [Expressions](expr/README.md) · [Format and calendar parsers](parseutils/README.md) |
| Constructing or searching strings | [String storage and paths](string_storage/README.md) · [Search and character decoding](strings/README.md) · [Print buffers and escaping](bprint/README.md) |

## Samples, clocks and transforms

| What to inspect | Provider guides |
| --- | --- |
| Converting between time bases | [Rational operations](rational/README.md) · [Integer timestamps](time/README.md) · [Timestamp text](timestamp_text/README.md) · [Timecode](timecode/README.md) |
| Interpreting a plane, sample or channel | [Image layout](imgutils/README.md) · [Pixel descriptors](pixdesc/README.md) · [Pixel differences](pixelutils/README.md) · [Color spaces](csp/README.md) · [Audio sample formats](samplefmt/README.md) · [Channel layouts](channel_layout/README.md) |
| Selecting a transform and comparing its output | [AVTX planning](tx_plan/README.md) · [Transform algorithms](tx_codelets/README.md) · [Fixed-point DSP](fixed_dsp/README.md) · [Floating-point DSP](float_dsp/README.md) |
| Isolating an arithmetic difference | [128-bit integers](integer/README.md) · [Bessel function](bessel/README.md) · [Least squares](lls/README.md) · [Random numbers](lfg/README.md) |

## Byte processing and devices

| What to inspect | Provider guides |
| --- | --- |
| Decoding bytes or text | [Backpointer copy](backptr/README.md) · [LZO](lzo/README.md) · [Base64](base64/README.md) · [UUIDs](uuid/README.md) |
| Computing a checksum or digest | [CRC](crc/README.md) · [Digest and HMAC](digest/README.md) · [SHA](sha/README.md) |
| Encrypting a block or stream | [AES](aes/README.md) · [AES-CTR](aes_ctr/README.md) · [Blowfish](blowfish/README.md) · [Camellia](camellia/README.md) · [RC4](rc4/README.md) · [TEA and XTEA](tea/README.md) |
| Acquiring device frames | [Hardware contexts](hwcontext/README.md) · [DRM PRIME](hwcontext_drm/README.md) · [Vulkan contexts](vulkan_context/README.md), [buffers](vulkan_buffer/README.md) and [image views](vulkan_images/README.md) |
| Preparing and dispatching a Vulkan shader | [Shader text](vulkan_shader_text/README.md) · [SPIR-V compilation](vulkan_spirv/README.md) · [Descriptor bindings](vulkan_bind/README.md) · [Pipelines](vulkan_pipeline/README.md) · [Command execution](vulkan_exec/README.md) |

## Run a public client

For a guide that uses `compare_client.py`, follow the [paired build and
client commands](../libraries.md#compare-a-public-c-client) with the C
source named in the guide. For example, a buffer test can compare when
each allocation's finalizer runs after its last reference is released.
A frame test can then show whether a shared image was copied when it
became writable. Use a build configured with the respective providers.
[Buffer client](buffer/check.c) · [Frame client](frame/check.c)
