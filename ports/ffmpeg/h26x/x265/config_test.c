/* SPDX-License-Identifier: LGPL-2.1-or-later
 * Compare FFmpeg's libx265 init procedures at the x265 API boundary.
 */
#include <stdio.h>
#include <string.h>
#include <x265.h>
#include "libavcodec/encode.h"
#include "libavcodec/dovi_rpu.h"
#include "libavutil/intfloat.h"
#include "libavutil/mem.h"
#include "libavutil/mastering_display_metadata.h"

enum Fault { NORMAL, PRESET, PROFILE, PARAM_ALLOC, CPB, FALLBACK, OLD_GRAY, SMALL,
             UNMAPPED, OPEN, HEADERS_ZERO, HEADERS_ERROR, HEADERS_ALLOC, DOVI,
             ALPHA, ALPHA_RGB, ALPHA_API, DICTIONARY, PARSE };
static enum Fault fault;
static const char *bad_key;
static const x265_api *native;
static x265_api traced;
static int was_freed;
static int encoder_handle;

static x265_param *alloc_params(void)
{
    printf("alloc\n");
    return fault == PARAM_ALLOC ? NULL : native->param_alloc();
}
static void free_params(x265_param *p)
{
    printf("free %d\n", !!p);
    was_freed = 1;
    native->param_free(p);
}
static int defaults(x265_param *p, const char *preset, const char *tune)
{
    printf("preset %s %s\n", preset ? preset : "-", tune ? tune : "-");
    return fault == PRESET ? -1 : native->param_default_preset(p, preset, tune);
}
static int parse(x265_param *p, const char *key, const char *value)
{
    int rc;
    if ((fault == PARSE && !strcmp(key, bad_key)) || (fault == ALPHA_API && !strcmp(key, "alpha")))
        rc = X265_PARAM_BAD_VALUE;
    else
        rc = native->param_parse(p, key, value);
    printf("parse %s=%s -> %d\n", key, value, rc);
    return rc;
}
static int profile(x265_param *p, const char *id)
{
    int rc = fault == PROFILE ? -1 : native->param_apply_profile(p, id);
    printf("profile %s -> %d\n", id, rc);
    return rc;
}
static void dump_params(const x265_param *p)
{
    printf("video %d %d %u/%u threads %d cu %u csp %d psnr %d open %d log %d repeat %d\n",
           p->sourceWidth, p->sourceHeight, p->fpsNum, p->fpsDenom, p->frameNumThreads, p->maxCUSize,
           p->internalCsp, p->bEnablePsnr, p->bOpenGOP, p->logLevel, p->bRepeatHeaders);
    printf("vui %d %d %d %d/%d/%d loc %d/%d/%d CLL %d/%d\n", p->vui.bEnableVideoSignalTypePresentFlag,
           p->vui.bEnableVideoFullRangeFlag, p->vui.bEnableColorDescriptionPresentFlag, p->vui.colorPrimaries,
           p->vui.transferCharacteristics, p->vui.matrixCoeffs, p->vui.bEnableChromaLocInfoPresentFlag,
           p->vui.chromaSampleLocTypeTopField, p->vui.chromaSampleLocTypeBottomField, p->maxCLL, p->maxFALL);
    printf("rate mode %d avg %d max %d buffer %d fraction %a\n", p->rc.rateControlMode, p->rc.bitrate,
           p->rc.vbvMaxBitrate, p->rc.vbvBufferSize, p->rc.vbvBufferInit);
#if X265_BUILD >= 159
    printf("transfer %d\n", p->preferredTransferCharacteristics);
#endif
#if X265_BUILD >= 167
    printf("Dolby %d\n", p->dolbyProfile);
#endif
}
static x265_encoder *open_encoder(x265_param *p)
{
    puts("open");
    dump_params(p);
    return fault == OPEN ? NULL : (x265_encoder *)&encoder_handle;
}
static int headers(x265_encoder *encoder, x265_nal **out, uint32_t *count)
{
    static uint8_t input[] = { 0,0,1,0x40,1,15, 0,0,1,0x42,1,0x80 };
    static x265_nal nals[2];
    nals[0].payload = input; nals[0].sizeBytes = 6;
    nals[1].payload = input + 6; nals[1].sizeBytes = 6;
    *out = nals; *count = 2;
    puts("headers");
    if (fault == HEADERS_ALLOC) av_max_alloc(1);
    if (fault == HEADERS_ERROR) return -13;
    return fault == HEADERS_ZERO ? 0 : sizeof(input);
}
static void close_encoder(x265_encoder *encoder)
{
    puts("close");
}

static const x265_api *lookup(int depth)
{
    printf("lookup %d\n", depth);
    if (depth && fault == FALLBACK) return NULL;
    native = x265_api_get(depth);
    if (!native) return NULL;
    traced = *native;
    if (fault == OLD_GRAY) traced.api_build_number = 84;
    traced.param_alloc = alloc_params;
    traced.param_free = free_params;
    traced.param_default_preset = defaults;
    traced.param_apply_profile = profile;
    traced.param_parse = parse;
    traced.encoder_open = open_encoder;
    traced.encoder_headers = headers;
    traced.encoder_close = close_encoder;
    return &traced;
}
static AVCPBProperties *cpb(AVCodecContext *av)
{
    puts("cpb");
    return fault == CPB ? NULL : ff_encode_add_cpb_side_data(av);
}
#if X265_BUILD >= 167
static int configure_dovi(DOVIContext *ctx, AVCodecContext *av)
{
    puts("dovi");
    return fault == DOVI ? AVERROR_INVALIDDATA : ff_dovi_configure(ctx, av);
}
#endif

#undef x265_api_get
#define x265_api_get lookup
#define ff_encode_add_cpb_side_data cpb
#if X265_BUILD >= 167
#define ff_dovi_configure configure_dovi
#endif
#define ff_libx265_encoder ff_test_x265_encoder
#include X265_WRAPPER_SOURCE

static void log_line(void *unused, int level, const char *fmt, va_list vars)
{
    printf("log %d ", level);
    vprintf(fmt, vars);
    putchar('\n');
}

static void add_metadata(AVCodecContext *a)
{
    AVFrameSideData *sd = av_frame_side_data_new(&a->decoded_side_data, &a->nb_decoded_side_data,
                                                AV_FRAME_DATA_CONTENT_LIGHT_LEVEL, sizeof(AVContentLightMetadata), 0);
    AVContentLightMetadata *cll = (AVContentLightMetadata *)sd->data;
    cll->MaxCLL = 1001; cll->MaxFALL = 233;
    sd = av_frame_side_data_new(&a->decoded_side_data, &a->nb_decoded_side_data,
                                AV_FRAME_DATA_MASTERING_DISPLAY_METADATA, sizeof(AVMasteringDisplayMetadata), 0);
    AVMasteringDisplayMetadata *display = (AVMasteringDisplayMetadata *)sd->data;
    for (int c = 0; c < 3; c++)
        for (int xy = 0; xy < 2; xy++)
            display->display_primaries[c][xy] = (AVRational){1721 + 51 * c + xy * 2111, 10000};
    display->white_point[0] = (AVRational){3127,10000};
    display->white_point[1] = (AVRational){329,1000};
    display->max_luminance = (AVRational){1000,1};
    display->min_luminance = (AVRational){51,5000};
}

static int examine(int variant, enum Fault select, const char *refused)
{
    static const enum AVPixelFormat formats[] = { AV_PIX_FMT_YUV420P, AV_PIX_FMT_YUV422P,
        AV_PIX_FMT_YUV444P, AV_PIX_FMT_GRAY8, AV_PIX_FMT_GBRP, AV_PIX_FMT_YUVJ420P,
        AV_PIX_FMT_YUVJ422P, AV_PIX_FMT_YUVJ444P, AV_PIX_FMT_YUV420P10, AV_PIX_FMT_YUV444P12 };
    static const int levels[] = { -32, -8, -7, 16, 17, 24, 25, 32, 33, 48, 49, 56 };
    static const int widths[] = { 16, 17, 31, 32, 48, 63, 64, 128 };
    AVCodecContext *a = avcodec_alloc_context3(&ff_test_x265_encoder.p);
    libx265Context *x = a->priv_data;
    int ret;
    fault = select; bad_key = refused; was_freed = 0;
    printf("case %d %d %s\n", variant, select, refused ? refused : "-");
    a->codec_id = AV_CODEC_ID_HEVC;
    a->pix_fmt = formats[variant % FF_ARRAY_ELEMS(formats)];
    a->width = widths[variant % FF_ARRAY_ELEMS(widths)]; a->height = 96;
    a->thread_count = 1 + variant % 4;
    a->time_base = (AVRational){1001,30000};
    a->framerate = variant & 1 ? (AVRational){25,1} : (AVRational){0,-1};
    a->sample_aspect_ratio = variant & 2 ? (AVRational){997999,446493} : (AVRational){0,1};
    a->color_range = variant % 3; a->color_primaries = variant & 1 ? AVCOL_PRI_BT2020 : AVCOL_PRI_UNSPECIFIED;
    a->color_trc = variant & 1 ? AVCOL_TRC_ARIB_STD_B67 : AVCOL_TRC_UNSPECIFIED;
    a->colorspace = variant & 1 ? AVCOL_SPC_BT2020_NCL : AVCOL_SPC_UNSPECIFIED;
    a->chroma_sample_location = variant % 6;
    a->log_level_offset = levels[variant % FF_ARRAY_ELEMS(levels)] - av_log_get_level();
    a->flags = (variant & 1 ? AV_CODEC_FLAG_PSNR : 0) | (variant & 2 ? AV_CODEC_FLAG_CLOSED_GOP : 0)
             | (variant & 4 ? AV_CODEC_FLAG_GLOBAL_HEADER : 0) | (variant & 8 ? AV_CODEC_FLAG_PASS1 : 0)
             | (variant & 16 ? AV_CODEC_FLAG_PASS2 : 0);
    x->crf = variant % 4 == 1 ? 22.375f : variant % 4 == 2 ? -0.0f : -1.0f;
    x->cqp = variant & 2 ? 24 : -1;
    a->bit_rate = variant & 1 ? 1234567 : 0;
    a->rc_buffer_size = variant & 2 ? 2345678 : 0; a->rc_max_rate = 3456789;
    a->rc_initial_buffer_occupancy = variant & 4 ? 16777317 : 1000;
    a->qmin = variant & 1 ? 10 : -1; a->qmax = 39; a->max_qdiff = 4;
    a->qblur = variant & 2 ? av_int2float(0x7fc00000U) : 0.49f; a->qcompress = 0.71f;
    a->i_quant_factor = 1.4f; a->b_quant_factor = -1.0f;
    a->gop_size = variant & 1 ? 120 : -1; a->keyint_min = variant & 2 ? 3 : 0;
    a->max_b_frames = variant & 1 ? 2 : -1; a->refs = 3;
    if (variant & 1) add_metadata(a);
    if (variant & 2) av_opt_set(x, "stats", "x265-init-oracle.stats", 0);
    if (variant & 4) av_opt_set(x, "profile", "main444-12", 0);
    av_dict_set(&x->x265_opts, "vbv-init", variant & 1 ? "0.9" : "0.5", 0);
    if (select == OLD_GRAY) a->pix_fmt = AV_PIX_FMT_GRAY8;
    if (select == SMALL) a->width = 15;
    if (select == UNMAPPED) a->pix_fmt = AV_PIX_FMT_YUV410P;
    if (select == PROFILE) av_opt_set(x, "profile", "main", 0);
    if (select == HEADERS_ZERO || select == HEADERS_ERROR || select == HEADERS_ALLOC)
        a->flags |= AV_CODEC_FLAG_GLOBAL_HEADER;
    if (select == ALPHA || select == ALPHA_RGB) {
        a->pix_fmt = select == ALPHA ? AV_PIX_FMT_YUV420P : AV_PIX_FMT_YUVA444P;
        av_dict_set(&x->x265_opts, "alpha-unrelated-suffix", "1", 0);
    }
    if (select == ALPHA_API) a->pix_fmt = AV_PIX_FMT_YUVA444P;
    if (select == DICTIONARY) {
        av_dict_set(&x->x265_opts, "a", "1", 0);
        av_dict_set(&x->x265_opts, "alph", "1", 0);
        av_dict_set(&x->x265_opts, "unknown-config-option", "q", 0);
        av_dict_set(&x->x265_opts, "bframes", "no-integer", 0);
    }
    if (select == PARSE) {
        a->flags |= AV_CODEC_FLAG_PASS2;
        a->sample_aspect_ratio = (AVRational){113,97};
        x->crf = !strcmp(refused,"crf") ? 18.0f : -1.0f; a->bit_rate = 0; x->cqp = 24;
        a->qmin = 0; a->qmax = 43; a->max_qdiff = 2;
        a->qblur = 0.25f; a->qcompress = 0.75f; a->i_quant_factor = 1.5f; a->b_quant_factor = 1.2f;
        a->gop_size = 60; a->keyint_min = 3; a->max_b_frames = 1; a->refs = 2;
        av_opt_set(x,"stats","oracle.stats",0);
    }
    ret = libx265_encode_init(a);
    av_max_alloc(SIZE_MAX);
    printf("rc %d cpb records %d header %d\n", ret, a->nb_coded_side_data, a->extradata_size);
    for (int i = 0; i < a->nb_coded_side_data; i++) {
        const AVPacketSideData *sd = &a->coded_side_data[i];
        if (sd->type == AV_PKT_DATA_CPB_PROPERTIES) {
            const AVCPBProperties *p = (const AVCPBProperties *)sd->data;
            printf("cpb values %"PRId64" %"PRId64" %"PRId64"\n", p->buffer_size, p->max_bitrate, p->avg_bitrate);
        }
    }
    if (a->extradata) {
        fputs("extradata ", stdout);
        for (int i = 0; i < a->extradata_size + AV_INPUT_BUFFER_PADDING_SIZE; i++) printf("%02x", a->extradata[i]);
        putchar('\n');
    }
    if (x->params && !was_freed) libx265_encode_close(a);
    avcodec_free_context(&a);
    return ret;
}

int main(void)
{
    static const char *const keys[] = { "sar","master-display","crf","qp","qpmin","qpmax","qpstep","qblur",
        "qcomp","ipratio","pbratio","keyint","min-keyint","bframes","ref","pass","stats" };
    int success = 0, refused = 0;
    av_log_set_callback(log_line);
    for (int v = 0; v < 120; v++)
        if (examine(v,NORMAL,NULL) < 0) refused++; else success++;
    for (int f = PRESET; f < PARSE; f++)
        if (examine(7,f,NULL) < 0) refused++; else success++;
    for (int i = 0; i < FF_ARRAY_ELEMS(keys); i++)
        if (examine(7,PARSE,keys[i]) < 0) refused++; else success++;
    printf("complete %d configured, %d refused\n",success,refused);
    return 0;
}
