/* Exercise FFmpeg's public VP9 encoder with an application-owned SDK session. */
#include <errno.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <mfxvideo.h>
#include "libavcodec/avcodec.h"
#include "libavcodec/qsv.h"
#include "libavutil/opt.h"

#define CHECK(test) do { if (!(test)) { fprintf(stderr, "line %d: %s\n", __LINE__, #test); exit(1); } } while (0)
#define SDK(name) __typeof__(name) __wrap_##name
SDK(MFXQueryVersion);
SDK(MFXVideoCORE_GetHandle);
SDK(MFXVideoENCODE_Query);
SDK(MFXVideoENCODE_QueryIOSurf);
SDK(MFXVideoENCODE_Init);
SDK(MFXVideoENCODE_Reset);
SDK(MFXVideoENCODE_GetVideoParam);
SDK(MFXVideoENCODE_EncodeFrameAsync);
SDK(MFXVideoCORE_SyncOperation);
SDK(MFXVideoENCODE_Close);

enum Stage { SUCCESS, VERSION, QUERY, IOSURF, INIT, READBACK, ENCODE };

typedef struct {
    mfxVersion version;
    enum Stage reject;
    int profile, cols, rows, override, multiplier, kilobytes;
    int busy, sync_wait, frames, packets, drains, closes, variant;
} Session;

static mfxStatus result(mfxSession session, enum Stage stage)
{
    return ((Session *)session)->reject == stage ? MFX_ERR_DEVICE_FAILED : MFX_ERR_NONE;
}

mfxStatus MFX_CDECL __wrap_MFXQueryVersion(mfxSession session, mfxVersion *version)
{
    *version = ((Session *)session)->version;
    return result(session, VERSION);
}

mfxStatus MFX_CDECL __wrap_MFXVideoCORE_GetHandle(mfxSession session, mfxHandleType type, mfxHDL *handle)
{
    *handle = NULL; /* No string-config properties were requested. */
    return MFX_ERR_NONE;
}

/* The shared encoder can issue an early capability probe before filling extensions. */
static void picture(const char *stage, Session *s, const mfxVideoParam *p)
{
    const mfxExtVP9Param *vp9 = NULL;
    for (unsigned i = 0; i < p->NumExtParam; ++i)
        if (p->ExtParam[i]->BufferId == MFX_EXTBUFF_VP9_PARAM) {
            CHECK(!vp9 && p->ExtParam[i]->BufferSz == sizeof(*vp9));
            vp9 = (const mfxExtVP9Param *)p->ExtParam[i];
        }
    CHECK(vp9 && p->mfx.CodecId == MFX_CODEC_VP9 && p->mfx.CodecProfile == s->profile);
    CHECK(p->mfx.LowPower == MFX_CODINGOPTION_ON);
    CHECK(vp9->WriteIVFHeaders == (s->override ? MFX_CODINGOPTION_ON : MFX_CODINGOPTION_OFF));
    unsigned columns = 0, rows = 0;
#if MFX_VERSION >= 1029
    columns = vp9->NumTileColumns;
    rows = vp9->NumTileRows;
#endif
    CHECK(columns == (unsigned)s->cols && rows == (unsigned)s->rows);
    printf(" %s/%u,%u,%u,%u,%ux%u,%ux%u,%u,%08x,%u,%u,%u", stage,
           p->mfx.CodecProfile, p->mfx.LowPower, p->mfx.RateControlMethod, p->IOPattern,
           p->mfx.FrameInfo.Width, p->mfx.FrameInfo.Height, p->mfx.FrameInfo.CropW, p->mfx.FrameInfo.CropH,
           p->mfx.FrameInfo.BitDepthLuma, p->mfx.FrameInfo.FourCC,
           vp9->WriteIVFHeaders, columns, rows);
}

mfxStatus MFX_CDECL __wrap_MFXVideoENCODE_Query(mfxSession session, mfxVideoParam *in, mfxVideoParam *out)
{
    if (in != out) {
        out->mfx = in->mfx;
        return MFX_ERR_NONE;
    }
    picture("query", (Session *)session, in);
    return result(session, QUERY);
}

mfxStatus MFX_CDECL __wrap_MFXVideoENCODE_QueryIOSurf(mfxSession session, mfxVideoParam *p, mfxFrameAllocRequest *req)
{
    picture("surfaces", (Session *)session, p);
    req->Info = p->mfx.FrameInfo;
    req->NumFrameMin = req->NumFrameSuggested = 2;
    return result(session, IOSURF);
}

mfxStatus MFX_CDECL __wrap_MFXVideoENCODE_Init(mfxSession session, mfxVideoParam *p)
{
    picture("init", (Session *)session, p);
    return result(session, INIT);
}

mfxStatus MFX_CDECL __wrap_MFXVideoENCODE_Reset(mfxSession session, mfxVideoParam *p)
{
    picture("reset", (Session *)session, p);
    return MFX_ERR_NONE;
}

mfxStatus MFX_CDECL __wrap_MFXVideoENCODE_GetVideoParam(mfxSession session, mfxVideoParam *p)
{
    Session *s = (Session *)session;
    unsigned version = s->version.Major * 1000 + s->version.Minor;
    const mfxU32 ids[] = { MFX_EXTBUFF_CODING_OPTION2, MFX_EXTBUFF_CODING_OPTION3, MFX_EXTBUFF_VP9_PARAM };
    const size_t sizes[] = { sizeof(mfxExtCodingOption2), sizeof(mfxExtCodingOption3), sizeof(mfxExtVP9Param) };
    CHECK(p->NumExtParam == (version >= 1006) + (version >= 1011) + (version >= 1026));
    printf(" readback");
    for (unsigned i = 0; i < p->NumExtParam; ++i) {
        CHECK(p->ExtParam[i]->BufferId == ids[i] && p->ExtParam[i]->BufferSz == sizes[i]);
        printf("/%08x.%u", p->ExtParam[i]->BufferId, p->ExtParam[i]->BufferSz);
    }
    p->mfx.BufferSizeInKB = s->kilobytes;
    p->mfx.BRCParamMultiplier = s->multiplier;
    return result(session, READBACK);
}

mfxStatus MFX_CDECL __wrap_MFXVideoENCODE_EncodeFrameAsync(mfxSession session, mfxEncodeCtrl *ctrl,
        mfxFrameSurface1 *surface, mfxBitstream *bs, mfxSyncPoint *sync)
{
    Session *s = (Session *)session;
    CHECK(bs->MaxLength == (unsigned)s->kilobytes * s->multiplier * 1000);
    if (!surface) {
        ++s->drains;
        return MFX_ERR_MORE_DATA;
    }
    if (s->reject == ENCODE) return MFX_ERR_DEVICE_FAILED;
    if (!s->busy++) return MFX_WRN_DEVICE_BUSY;
    static const mfxU16 frame_types[][3] = {
        { MFX_FRAMETYPE_I, MFX_FRAMETYPE_P, MFX_FRAMETYPE_xI },
        { MFX_FRAMETYPE_IDR, MFX_FRAMETYPE_B, MFX_FRAMETYPE_xIDR },
        { MFX_FRAMETYPE_xI, MFX_FRAMETYPE_xP, MFX_FRAMETYPE_xB },
        { MFX_FRAMETYPE_UNKNOWN, MFX_FRAMETYPE_P | MFX_FRAMETYPE_xI, MFX_FRAMETYPE_B | MFX_FRAMETYPE_P },
        { MFX_FRAMETYPE_xP | MFX_FRAMETYPE_IDR, MFX_FRAMETYPE_xB, MFX_FRAMETYPE_I | MFX_FRAMETYPE_REF },
    };
    int i = s->frames++;
    CHECK(i < 3 && ctrl && bs->MaxLength >= (unsigned)(4 + i));
    CHECK(surface->Data.TimeStamp == (mfxU64)(7 + i) * 3600);
    bs->FrameType = frame_types[s->variant][i];
    bs->TimeStamp = surface->Data.TimeStamp;
    bs->DecodeTimeStamp = bs->TimeStamp - 3600;
    bs->DataLength = 4 + i;
    memset(bs->Data, 0x82 + i, bs->DataLength);
    *sync = (mfxSyncPoint)(uintptr_t)(i + 1);
    printf(" encode/%u,%u,%u", bs->MaxLength, ctrl->FrameType, bs->FrameType);
    return MFX_ERR_NONE;
}

mfxStatus MFX_CDECL __wrap_MFXVideoCORE_SyncOperation(mfxSession session, mfxSyncPoint sync, mfxU32 wait)
{
    Session *s = (Session *)session;
    CHECK((uintptr_t)sync == (unsigned)s->packets + 1 && wait > 0);
    return s->sync_wait++ ? MFX_ERR_NONE : MFX_WRN_IN_EXECUTION;
}

mfxStatus MFX_CDECL __wrap_MFXVideoENCODE_Close(mfxSession session)
{
    ++((Session *)session)->closes;
    return MFX_ERR_NONE;
}

static int receive(AVCodecContext *ctx, AVPacket *pkt, Session *s)
{
    int ret;
    while ((ret = avcodec_receive_packet(ctx, pkt)) == 0) {
        int i = s->packets++;
        CHECK(pkt->size == 4 + i && pkt->pts == 7 + i && pkt->dts == 7 + i);
        static const int keyframes[][3] = {{1,0,1}, {1,0,1}, {1,0,0}, {0,1,0}, {1,0,1}};
        CHECK(!!(pkt->flags & AV_PKT_FLAG_KEY) == keyframes[s->variant][i]);
        for (int j = 0; j < pkt->size; ++j) CHECK(pkt->data[j] == 0x82 + i);
        printf(" packet/%d,%lld,%lld,%d", pkt->size, (long long)pkt->pts, (long long)pkt->dts, pkt->flags);
        av_packet_unref(pkt);
    }
    return ret;
}

static void exercise(const AVCodec *codec, unsigned major, unsigned minor, unsigned n, enum Stage reject)
{
    static const int profiles[] = { MFX_PROFILE_VP9_0, MFX_PROFILE_VP9_1, MFX_PROFILE_VP9_2, MFX_PROFILE_VP9_3 };
    static const enum AVPixelFormat formats[] = { AV_PIX_FMT_NV12, AV_PIX_FMT_VUYX, AV_PIX_FMT_P010, AV_PIX_FMT_XV30 };
    Session s = { .version.Major = major, .version.Minor = minor, .reject = reject, .profile = profiles[n % 4],
                  .cols = (int[]){ 0, 1, 4, 32 }[n % 4], .rows = (int[]){ 0, 2, 1, 4 }[n % 4],
                  .override = n == 4, .variant = n, .multiplier = 1 + n, .kilobytes = 3 + minor };
    mfxExtVP9Param ext = { .Header = { MFX_EXTBUFF_VP9_PARAM, sizeof(ext) }, .WriteIVFHeaders = MFX_CODINGOPTION_ON };
    mfxExtBuffer *user_ext = &ext.Header;
    AVQSVContext device = { .session = (mfxSession)&s, .iopattern = MFX_IOPATTERN_IN_SYSTEM_MEMORY };
    AVCodecContext *ctx = avcodec_alloc_context3(codec);
    AVFrame *frame = av_frame_alloc();
    AVPacket *pkt = av_packet_alloc();
    CHECK(ctx && frame && pkt);
    ctx->hwaccel_context = &device;
    frame->format = ctx->pix_fmt = formats[n % 4];
    frame->width = ctx->width = 256 * (s.cols ? s.cols : 1);
    frame->height = ctx->height = 128;
    ctx->time_base = (AVRational){1,25};
    ctx->bit_rate = 1000000;
    CHECK(av_opt_set_int(ctx->priv_data, "profile", s.profile, 0) == 0);
    CHECK(av_opt_set_int(ctx->priv_data, "async_depth", 2, 0) == 0);
    CHECK(av_opt_set_int(ctx->priv_data, "low_power", 0, 0) == 0);
    CHECK(av_opt_set_int(ctx->priv_data, "tile_cols", 33, 0) == AVERROR(ERANGE));
    CHECK(av_opt_set_int(ctx->priv_data, "tile_rows", 5, 0) == AVERROR(ERANGE));
#if MFX_VERSION < 1029
    CHECK(av_opt_set_int(ctx->priv_data, "tile_cols", 1, 0) == AVERROR(ERANGE));
    CHECK(av_opt_set_int(ctx->priv_data, "tile_rows", 1, 0) == AVERROR(ERANGE));
    s.cols = s.rows = 0;
#endif
    CHECK(av_opt_set_int(ctx->priv_data, "tile_cols", s.cols, 0) == 0);
    CHECK(av_opt_set_int(ctx->priv_data, "tile_rows", s.rows, 0) == 0);
    if (s.override) {
        device.ext_buffers = &user_ext;
        device.nb_ext_buffers = 1;
#if MFX_VERSION >= 1029
        s.cols = ext.NumTileColumns = 2;
        s.rows = ext.NumTileRows = 1;
#endif
    }
    printf("sdk %u.%u case %u failure %d", major, minor, n, reject);
    int ret = avcodec_open2(ctx, codec, NULL);
    if (ret == 0) {
        CHECK(av_frame_get_buffer(frame, 32) == 0);
        for (int i = 0; i < 3; ++i) {
            frame->pts = 7 + i;
            frame->pict_type = i == 0 ? AV_PICTURE_TYPE_I : AV_PICTURE_TYPE_NONE;
            ret = avcodec_send_frame(ctx, frame);
            if (ret < 0) break;
            ret = receive(ctx, pkt, &s);
            if (ret != AVERROR(EAGAIN)) break;
        }
        if (ret == AVERROR(EAGAIN)) {
            CHECK(avcodec_send_frame(ctx, NULL) == 0);
            ret = receive(ctx, pkt, &s);
        }
    }
    if (reject == SUCCESS) CHECK(ret == AVERROR_EOF && s.frames == 3 && s.packets == 3 && s.drains > 0);
    else CHECK(ret == AVERROR(EIO) && s.packets == 0);
    avcodec_free_context(&ctx);
    av_frame_free(&frame);
    av_packet_free(&pkt);
    CHECK(s.closes == 1);
    printf(" ret/%d drain/%d close/%d\n", ret, s.drains, s.closes);
}

int main(void)
{
    const AVCodec *codec = avcodec_find_encoder_by_name("vp9_qsv");
    CHECK(codec && codec->id == AV_CODEC_ID_VP9);
    av_log_set_level(AV_LOG_QUIET);
    static const unsigned versions[][2] = {{1,5}, {1,6}, {1,10}, {1,11}, {1,25}, {1,26}, {1,29}, {1,35}, {2,9}};
    for (unsigned i = 0; i < sizeof(versions) / sizeof(*versions); ++i)
        for (unsigned n = 0; n < 5; ++n) exercise(codec, versions[i][0], versions[i][1], n, SUCCESS);
    for (enum Stage stage = VERSION; stage <= ENCODE; ++stage) exercise(codec, 2, 9, 2, stage);
    return 0;
}
