/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#define FILTER_NAME "mpeg4_unpack_bframes"
#define INPUT_CODEC AV_CODEC_ID_MPEG4
#define INPUT_BUFFER_FLAGS (getenv("MPEG4_READONLY") ? AV_BUFFER_FLAG_READONLY : 0)
#include "../h264_annexb/client.c"

AVBufferRef *__real_av_buffer_ref(const AVBufferRef *);
AVBufferRef *__wrap_av_buffer_ref(const AVBufferRef *input)
{
    if (!fail('r'))
        return __real_av_buffer_ref(input);
    av_max_alloc(1);
    AVBufferRef *ref = __real_av_buffer_ref(input);
    av_max_alloc(INT_MAX);
    return ref;
}

int __real_av_packet_make_writable(AVPacket *);
int __wrap_av_packet_make_writable(AVPacket *packet)
{
    if (!fail('w'))
        return __real_av_packet_make_writable(packet);
    av_max_alloc(1);
    int rc = __real_av_packet_make_writable(packet);
    av_max_alloc(INT_MAX);
    return rc;
}
