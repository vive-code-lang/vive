/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Use the real scheduler, buffers, frames and AVOptions with a controlled
 * hardware registry so the same device-selection branches run on any host. */
#include "fftools/ffmpeg.h"
#include "libavcodec/avcodec.h"
#include "libavutil/opt.h"
#include <stddef.h>
static const AVCodecHWConfig *probe_config(const AVCodec *, int);
static HWDevice *probe_named(const char *);
static HWDevice *probe_typed(enum AVHWDeviceType);
static int probe_init(enum AVHWDeviceType, const char *, HWDevice **);
#define avcodec_get_hw_config probe_config
#define hw_device_get_by_name probe_named
#define hw_device_get_by_type probe_typed
#define hw_device_init_from_type probe_init
#include DEC_SOURCE
#undef avcodec_get_hw_config
#undef hw_device_get_by_name
#undef hw_device_get_by_type
#undef hw_device_init_from_type
#define REQUIRE(x) do { if (!(x)) { fprintf(stderr, "failed %d: %s\n", __LINE__, #x); return 1; } } while(0)

typedef struct Options {
    AVCodecContext ctx;
    unsigned *ids;
    unsigned nids;
    unsigned *pos;
    unsigned npos;
    int *wanted;
    unsigned nwanted;
} Options;
static const AVOption fixture_options[] = {
    { "view_ids_available", NULL, offsetof(Options, ids), AV_OPT_TYPE_UINT|AV_OPT_TYPE_FLAG_ARRAY, {0}, 0, UINT_MAX, 0 },
    { "view_pos_available", NULL, offsetof(Options, pos), AV_OPT_TYPE_UINT|AV_OPT_TYPE_FLAG_ARRAY, {0}, 0, UINT_MAX, 0 },
    { "view_ids", NULL, offsetof(Options, wanted), AV_OPT_TYPE_INT|AV_OPT_TYPE_FLAG_ARRAY, {0}, INT_MIN, INT_MAX, 0 },
    {0}
};
static const AVClass opt_class = {
    .class_name = "ViewOpts", .item_name = av_default_item_name, .option = fixture_options, .version = LIBAVUTIL_VERSION_INT,
};
static int request(DecoderPriv *d, int type, unsigned value, unsigned expected)
{
    SchedulerNode source = {0};
    ViewSpecifier spec = {.type = type, .val = value};
    int ret = dec_request_view(&d->dec, &spec, &source);
    printf("request %d %u -> %d %u\n", type,value,ret,source.idx_stream);
    return ret < 0 ? ret : source.idx_stream != expected;
}
static int idle(void *p) { return 0; }
static int multiview(void)
{
    unsigned ids[] = {8, 3, 21};
    unsigned positions[] = {AV_STEREO3D_VIEW_RIGHT, AV_STEREO3D_VIEW_LEFT, AV_STEREO3D_VIEW_LEFT};
    Options o = {.ids = ids, .nids = 3, .pos = positions, .npos = 3};
    DecoderPriv d = {0};
    AVCodecContext *real;
    AVFrame *f;
    AVFrameSideData *sd;
    AVDictionary *opts = NULL;
    SchedulerNode source;
    d.sch = sch_alloc();
    REQUIRE(d.sch);
    d.sch_idx = sch_add_dec(d.sch, idle, NULL, 0);
    REQUIRE(d.sch_idx == 0);
    o.ctx.av_class = &opt_class;
    o.ctx.codec = avcodec_find_decoder(AV_CODEC_ID_RAWVIDEO);
    d.dec.class = &dec_class;
    REQUIRE(dec_request_view(&d.dec, NULL, &source) == 0 && source.idx_stream == 0);
    REQUIRE(!request(&d, VIEW_SPECIFIER_TYPE_IDX, 0, 0));
    REQUIRE(multiview_setup(&d, &o.ctx) == 0 && d.nb_view_map == 0);
    REQUIRE(!request(&d, VIEW_SPECIFIER_TYPE_ID, 3, 1));
    REQUIRE(!request(&d, VIEW_SPECIFIER_TYPE_POS, AV_STEREO3D_VIEW_LEFT, 2));
    REQUIRE(!request(&d, VIEW_SPECIFIER_TYPE_ALL, 0, 3));
    REQUIRE(!request(&d, VIEW_SPECIFIER_TYPE_ALL, 99, 3));
    REQUIRE(!request(&d, VIEW_SPECIFIER_TYPE_IDX, 71, 4));
    REQUIRE(!request(&d, VIEW_SPECIFIER_TYPE_ID, 19, 5));
    REQUIRE(!request(&d, VIEW_SPECIFIER_TYPE_POS, 50, 6));
    exit_on_error = 0;
    REQUIRE(multiview_setup(&d,&o.ctx) == 0 && d.nb_view_map == 3 && d.frame_tmp_ref);
    REQUIRE(o.nwanted == 3 && o.wanted[0] == 8 && o.wanted[1] == 3 && o.wanted[2] == 21);
    REQUIRE(d.view_map[0].out_mask == 9 && d.view_map[1].out_mask == 14 && d.view_map[2].out_mask == 8);
    for(int i = 0; i < d.nb_view_map; i++) printf("map %u %"PRIuPTR"\n", d.view_map[i].id, d.view_map[i].out_mask);

    real = avcodec_alloc_context3(o.ctx.codec);
    real->width = real->height = 16;
    real->pix_fmt = AV_PIX_FMT_RGB24;
    REQUIRE(avcodec_open2(real, o.ctx.codec, NULL) == 0);
    real->opaque = &d;
    f = av_frame_alloc();
    f->format = AV_PIX_FMT_RGB24;
    f->width = f->height = 16;
    sd = av_frame_new_side_data(f, AV_FRAME_DATA_VIEW_ID, sizeof(int));
    *(int *)sd->data = 3;
    REQUIRE(get_buffer(real, f, 0) == 0 && f->buf[0] && (uintptr_t)f->opaque == 14);
    av_frame_free(&f);
    avcodec_free_context(&real);
    exit_on_error = 1;
    REQUIRE(multiview_setup(&d,&o.ctx) == AVERROR(EINVAL));
    exit_on_error = 0;
    o.nids = 32;
    REQUIRE(multiview_setup(&d,&o.ctx) == AVERROR(ENOSYS) && d.nb_view_map == 0);
    o.nids = 0;
    REQUIRE(multiview_setup(&d,&o.ctx) == 0 && d.nb_view_map == 1 && o.nwanted == 1 && o.wanted[0] == 0);
    REQUIRE(d.view_map[0].out_mask == 9);
    o.nids = 3; o.npos = 1;
    REQUIRE(multiview_setup(&d,&o.ctx) == 0 && d.view_map[1].out_mask == 10);
    d.nb_views_requested = 1;
    d.views_requested[0].vs = (ViewSpecifier){ .type = VIEW_SPECIFIER_TYPE_ID, .val = 515 };
    REQUIRE(multiview_setup(&d,&o.ctx) == AVERROR(EINVAL));
    for (unsigned i=1; i < sizeof(uintptr_t)*8; i++)
        REQUIRE(!request(&d, VIEW_SPECIFIER_TYPE_ID, 1000+i, i + 6));
    REQUIRE(request(&d,VIEW_SPECIFIER_TYPE_ID,78000,0) == AVERROR(ENOSYS));
    multiview_check_manual(&d,NULL);
    REQUIRE(!d.multiview_user_config);
    av_dict_set(&opts,"view_ids","3",0);
    multiview_check_manual(&d,opts);
    REQUIRE(d.multiview_user_config);
    REQUIRE(!request(&d,VIEW_SPECIFIER_TYPE_NONE,99,0));
    REQUIRE(request(&d,VIEW_SPECIFIER_TYPE_IDX,0,0)==AVERROR(EINVAL));
    av_dict_free(&opts);
    av_freep(&o.wanted);
    av_freep(&d.view_map);
    av_freep(&d.views_requested);
    av_frame_free(&d.frame_tmp_ref);
    sch_free(&d.sch);
    return 0;
}

static int config_count, existing_type, init_type, named, qsv_named, calls;
static HWDevice devices[AV_HWDEVICE_TYPE_VULKAN + 1];
static const AVCodecHWConfig configs[] = {
    { .pix_fmt=AV_PIX_FMT_VAAPI, .device_type=AV_HWDEVICE_TYPE_VAAPI, .methods=AV_CODEC_HW_CONFIG_METHOD_HW_FRAMES_CTX },
    { .pix_fmt=AV_PIX_FMT_CUDA, .device_type=AV_HWDEVICE_TYPE_CUDA, .methods=AV_CODEC_HW_CONFIG_METHOD_HW_DEVICE_CTX },
    { .pix_fmt=AV_PIX_FMT_VAAPI, .device_type=AV_HWDEVICE_TYPE_QSV, .methods=AV_CODEC_HW_CONFIG_METHOD_HW_DEVICE_CTX },
};
static const AVCodecHWConfig *probe_config(const AVCodec *codec, int idx)
{
    return idx < config_count ? &configs[idx] : NULL;
}
static HWDevice *probe_named(const char *name)
{
    if (!strcmp(name, "__qsv_device")) return qsv_named ? &devices[AV_HWDEVICE_TYPE_QSV] : NULL;
    return named ? &devices[named] : NULL;
}
static HWDevice *probe_typed(enum AVHWDeviceType type)
{
    return type == existing_type ? &devices[type] : NULL;
}
static int probe_init(enum AVHWDeviceType type, const char *name, HWDevice **out)
{
    calls++;
    printf("init %d %s\n", (int)type, name ? name : "<default>");
    if (type != init_type) return AVERROR(ENODEV);
    *out = &devices[type];
    return 0;
}
static int hardware(void)
{
    DecoderPriv d = {0};
    AVCodecContext *ctx = avcodec_alloc_context3(avcodec_find_decoder(AV_CODEC_ID_RAWVIDEO));
    const AVCodec *codec = ctx->codec;
    const enum AVPixelFormat px[] = { AV_PIX_FMT_VAAPI, AV_PIX_FMT_CUDA, AV_PIX_FMT_RGB24, AV_PIX_FMT_NONE };
    d.dec.class = &dec_class;
    d.dec_ctx = ctx;
    ctx->opaque = &d;
    for (int i=0; i<FF_ARRAY_ELEMS(devices); i++) {
        devices[i].name = "fixture";
        devices[i].type = i;
        devices[i].device_ref = av_buffer_alloc(4);
    }
    config_count = FF_ARRAY_ELEMS(configs);
    d.hwaccel_id = HWACCEL_GENERIC;
    d.hwaccel_device_type = AV_HWDEVICE_TYPE_CUDA;
    REQUIRE(get_format(ctx,px) == AV_PIX_FMT_CUDA && d.hwaccel_pix_fmt == AV_PIX_FMT_CUDA);
    d.hwaccel_device_type = AV_HWDEVICE_TYPE_VAAPI;
    REQUIRE(get_format(ctx,px) == AV_PIX_FMT_RGB24);
    d.hwaccel_id = HWACCEL_NONE;
    REQUIRE(get_format(ctx,px) == AV_PIX_FMT_RGB24);
    existing_type = AV_HWDEVICE_TYPE_VAAPI;
    REQUIRE(hw_device_match_by_codec(codec) == NULL);
    existing_type = AV_HWDEVICE_TYPE_CUDA;
    REQUIRE(hw_device_match_by_codec(codec) == &devices[existing_type]);
    d.hwaccel_id = HWACCEL_AUTO;
    named = AV_HWDEVICE_TYPE_QSV;
    REQUIRE(hw_device_setup_for_decode(&d,codec,"existing")==0 && d.hwaccel_device_type == named);
    REQUIRE(ctx->hw_device_ctx->data == devices[named].device_ref->data);
    av_buffer_unref(&ctx->hw_device_ctx);
    d.hwaccel_id = HWACCEL_GENERIC;
    d.hwaccel_device_type = AV_HWDEVICE_TYPE_CUDA;
    REQUIRE(hw_device_setup_for_decode(&d,codec,"existing")==AVERROR(EINVAL));
    named = 0; existing_type = 0;
    REQUIRE(hw_device_setup_for_decode(&d,codec,"absent")==AVERROR(ENODEV));
    init_type = AV_HWDEVICE_TYPE_CUDA;
    REQUIRE(hw_device_setup_for_decode(&d,codec,"new")==0 && ctx->hw_device_ctx);
    av_buffer_unref(&ctx->hw_device_ctx);
    d.hwaccel_device_type = AV_HWDEVICE_TYPE_QSV;
    qsv_named = 1;
    REQUIRE(hw_device_setup_for_decode(&d,codec,NULL)==0 && ctx->hw_device_ctx->data==devices[AV_HWDEVICE_TYPE_QSV].device_ref->data);
    av_buffer_unref(&ctx->hw_device_ctx);
    d.hwaccel_id = HWACCEL_AUTO;
    existing_type = AV_HWDEVICE_TYPE_VAAPI;
    REQUIRE(hw_device_setup_for_decode(&d,codec,NULL)==0 && d.hwaccel_device_type==existing_type);
    av_buffer_unref(&ctx->hw_device_ctx);
    existing_type = 0;
    calls = 0;
    REQUIRE(hw_device_setup_for_decode(&d,codec,"auto-new")==0 && d.hwaccel_device_type==init_type && calls==2);
    av_buffer_unref(&ctx->hw_device_ctx);
    init_type = 0;
    REQUIRE(hw_device_setup_for_decode(&d,codec,NULL)==0 && d.hwaccel_id == HWACCEL_NONE);
    config_count = 0;
    d.hwaccel_id = HWACCEL_AUTO;
    REQUIRE(hw_device_setup_for_decode(&d,codec,NULL)==0 && d.hwaccel_id == HWACCEL_AUTO);
    for (int i=0; i<FF_ARRAY_ELEMS(devices); i++) av_buffer_unref(&devices[i].device_ref);
    avcodec_free_context(&ctx);
    return 0;
}
