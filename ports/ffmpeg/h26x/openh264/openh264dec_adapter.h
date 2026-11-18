/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_openh264.h>

typedef struct DecoderJob {
    AVCodecContext *av;
    AVFrame *frame;
    AVPacket *packet;
    int *got;
    uint8_t *planes[4];
    SBufferInfo info;
} DecoderJob;

static DecoderJob *job(uint64_t h) { return (DecoderJob *)(uintptr_t)h; }
static SVCContext *state(uint64_t h) { return ((AVCodecContext *)(uintptr_t)h)->priv_data; }

bool ff_ohd_create(uint64_t h, uint64_t *rc)
{
    *rc = WelsCreateDecoder(&state(h)->decoder);
    return true;
}

bool ff_ohd_initialize(uint64_t h, uint64_t *rc)
{
    ISVCDecoder *d = state(h)->decoder;
    AVCodecContext *av = (AVCodecContext *)(uintptr_t)h;
    WelsTraceCallback cb = ff_libopenh264_trace_callback;
    int level = WELS_LOG_DETAIL;
    SDecodingParam p = {0};
    (*d)->SetOption(d,DECODER_OPTION_TRACE_LEVEL,&level);
    (*d)->SetOption(d,DECODER_OPTION_TRACE_CALLBACK,&cb);
    (*d)->SetOption(d,DECODER_OPTION_TRACE_CALLBACK_CONTEXT,&av);
#if !OPENH264_VER_AT_LEAST(1, 6)
    p.eOutputColorFormat = videoFormatI420;
#endif
    p.eEcActiveIdc = ERROR_CON_DISABLE;
    p.sVideoProperty.eVideoBsType = VIDEO_BITSTREAM_DEFAULT;
    *rc = (*d)->Initialize(d,&p);
    return true;
}

bool ff_ohd_format(uint64_t h)
{
    ((AVCodecContext *)(uintptr_t)h)->pix_fmt = AV_PIX_FMT_YUV420P;
    return true;
}

bool ff_ohd_message(uint64_t h,uint64_t code)
{
    static const char *const msg[] = { "Unable to create decoder", "Initialize failed",
        "DecodeFrame failed", "No frame produced", "Unable to allocate buffer" };
    av_log((void *)(uintptr_t)h, code == 3 ? AV_LOG_DEBUG : AV_LOG_ERROR, "%s\n", msg[code]);
    return true;
}

bool ff_ohd_decode(uint64_t h,uint64_t flush,uint64_t *status,uint64_t *ready)
{
    DecoderJob *j = job(h);
    ISVCDecoder *d = state((uintptr_t)j->av)->decoder;
    if (flush) {
#if OPENH264_VER_AT_LEAST(1, 9)
        int eof = 1;
        (*d)->SetOption(d, DECODER_OPTION_END_OF_STREAM, &eof);
        *status = (*d)->FlushFrame(d, j->planes, &j->info);
#else
        return false;
#endif
    } else {
        j->info.uiInBsTimeStamp = j->packet->pts;
#if OPENH264_VER_AT_LEAST(1, 4)
        *status = (*d)->DecodeFrameNoDelay(d,j->packet->data,j->packet->size,j->planes,&j->info);
#else
        *status = (*d)->DecodeFrame2(d,j->packet->data,j->packet->size,j->planes,&j->info);
#endif
    }
    *ready = j->info.iBufferStatus;
    return true;
}

bool ff_ohd_dimensions(uint64_t h,uint64_t *rc)
{
    DecoderJob *j = job(h);
    *rc = ff_set_dimensions(j->av,j->info.UsrData.sSystemBuffer.iWidth,j->info.UsrData.sSystemBuffer.iHeight);
    return true;
}

bool ff_ohd_buffer(uint64_t h,uint64_t *rc)
{
    *rc = ff_get_buffer(job(h)->av, job(h)->frame, 0);
    return true;
}

bool ff_ohd_deliver(uint64_t h)
{
    DecoderJob *j = job(h);
    AVCodecContext *av = j->av;
    const int *stride = j->info.UsrData.sSystemBuffer.iStride;
    int pitch[] = {stride[0],stride[1],stride[1],0};
    av_image_copy2(j->frame->data,j->frame->linesize,j->planes,pitch,av->pix_fmt,av->width,av->height);
    j->frame->pts = j->info.uiOutYuvTimeStamp;
    j->frame->pkt_dts = AV_NOPTS_VALUE;
#if OPENH264_VER_AT_LEAST(1,7)
    ISVCDecoder *d = state((uintptr_t)av)->decoder;
    (*d)->GetOption(d,DECODER_OPTION_PROFILE,&av->profile);
    (*d)->GetOption(d,DECODER_OPTION_LEVEL,&av->level);
#endif
    *j->got = 1;
    return true;
}

static av_cold int svc_decode_init(AVCodecContext *av)
{
    uint64_t rc;
    return vive_oh_decoder_open((uintptr_t)av,AVERROR_UNKNOWN,&rc) ? (int)rc : AVERROR_BUG;
}

static int svc_decode_frame(AVCodecContext *av, AVFrame *out, int *got, AVPacket *input)
{
    DecoderJob j = { .av=av, .frame=out, .got=got, .packet=input };
    uint64_t rc;
    return vive_oh_decoder_frame((uintptr_t)&j,(uintptr_t)av,!!input->data,input->size,
                                 OPENH264_VER_AT_LEAST(1,9),AVERROR_UNKNOWN,AVERROR(ENOMEM),&rc)
         ? (int)rc : AVERROR_BUG;
}
