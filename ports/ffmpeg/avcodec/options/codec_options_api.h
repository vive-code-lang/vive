/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_codec_options.h>

#define CX_ADDR(p) ((uint64_t)(uintptr_t)(p))
#define CX_PTR(type, p) ((type *)(uintptr_t)(p))
#define CX_CTX(p) CX_PTR(AVCodecContext, p)
#define CX_CODEC(p) CX_PTR(const AVCodec, p)
#define CX_CALL(name, ...) av_assert0(vive_cx_##name(__VA_ARGS__))

FF_DISABLE_DEPRECATION_WARNINGS
#include <codec_options_catalog.h>
FF_ENABLE_DEPRECATION_WARNINGS

static const char *cx_item_name(void *ctx)
{
    uint64_t text;
    CX_CALL(name, CX_ADDR(ctx), &text);
    return CX_PTR(const char, text);
}

static void *cx_child_object(void *ctx, void *previous)
{
    uint64_t object;
    CX_CALL(child, CX_ADDR(ctx), CX_ADDR(previous), &object);
    return CX_PTR(void, object);
}

static const AVClass *cx_child_class(void **iter)
{
    uint64_t cls;
    CX_CALL(child_class, CX_ADDR(iter), &cls);
    return CX_PTR(const AVClass, cls);
}

static AVClassCategory cx_category(void *ctx)
{
    uint64_t category;
    CX_CALL(category, CX_ADDR(ctx), AV_CLASS_CATEGORY_ENCODER, AV_CLASS_CATEGORY_DECODER, &category);
    return (AVClassCategory)category;
}

static const AVClass cx_context = {
    .class_name = CX_CLASS_CONTEXT,
    .item_name = cx_item_name,
    .option = cx_context_options,
    .version = LIBAVUTIL_VERSION_INT,
    .log_level_offset_offset = offsetof(AVCodecContext, log_level_offset),
    .child_next = cx_child_object,
    .child_class_iterate = cx_child_class,
    .category = AV_CLASS_CATEGORY_ENCODER,
    .get_category = cx_category,
};

static const AVClass cx_subtitle = {
    .class_name = CX_CLASS_SUBTITLE,
    .option = cx_subtitle_options,
    .version = LIBAVUTIL_VERSION_INT,
};

const AVClass *avcodec_get_class(void) { return &cx_context; }
const AVClass *avcodec_get_subtitle_rect_class(void) { return &cx_subtitle; }

bool ff_vive_cx_new(uint64_t *ctx)
{
    *ctx = CX_ADDR(av_mallocz(sizeof(AVCodecContext)));
    return true;
}

bool ff_vive_cx_take(uint64_t slot, uint64_t *ctx)
{
    AVCodecContext **p = CX_PTR(AVCodecContext *, slot);
    *ctx = CX_ADDR(*p);
    *p = NULL;
    return true;
}

bool ff_vive_cx_free(uint64_t ctx) { av_free(CX_CTX(ctx)); return true; }
bool ff_vive_cx_codec(uint64_t ctx, uint64_t *codec) { *codec = CX_ADDR(CX_CTX(ctx)->codec); return true; }
bool ff_vive_cx_name(uint64_t codec, uint64_t *name) { *name = CX_ADDR(CX_CODEC(codec)->name); return true; }
bool ff_vive_cx_null_name(uint64_t *name) { *name = CX_ADDR("NULL"); return true; }
bool ff_vive_cx_private_size(uint64_t codec, uint64_t *size) { *size = ffcodec(CX_CODEC(codec))->priv_data_size; return true; }
bool ff_vive_cx_private_class(uint64_t codec, uint64_t *cls) { *cls = CX_ADDR(CX_CODEC(codec)->priv_class); return true; }
bool ff_vive_cx_private(uint64_t ctx, uint64_t *data) { *data = CX_ADDR(CX_CTX(ctx)->priv_data); return true; }
bool ff_vive_cx_next(uint64_t iter, uint64_t *codec) { *codec = CX_ADDR(av_codec_iterate(CX_PTR(void *, iter))); return true; }
bool ff_vive_cx_decoder(uint64_t codec, uint64_t *yes) { *yes = ff_codec_is_decoder(CX_CODEC(codec)); return true; }
bool ff_vive_cx_overrides(uint64_t codec, uint64_t *items) { *items = CX_ADDR(ffcodec(CX_CODEC(codec))->defaults); return true; }

bool ff_vive_cx_identity(uint64_t object, uint64_t ref)
{
    AVCodecContext *s = CX_CTX(object);
    const AVCodec *codec = CX_CODEC(ref);
    s->av_class = &cx_context;
    s->codec = codec;
    s->codec_type = codec ? codec->type : AVMEDIA_TYPE_UNKNOWN;
    s->codec_id = codec ? codec->id : AV_CODEC_ID_NONE;
    return true;
}

bool ff_vive_cx_defaults(uint64_t ctx, uint64_t flags)
{
    av_opt_set_defaults2(CX_CTX(ctx), (int)flags, (int)flags);
    return true;
}
bool ff_vive_cx_clear_layout(uint64_t ctx) { av_channel_layout_uninit(&CX_CTX(ctx)->ch_layout); return true; }
bool ff_vive_cx_initial_values(uint64_t ctx, uint64_t num, uint64_t den, uint64_t order, uint64_t format)
{
    AVCodecContext *s = CX_CTX(ctx);
    s->time_base = s->framerate = s->pkt_timebase = s->sample_aspect_ratio = (AVRational){(int)num, (int)den};
    s->ch_layout.order = (enum AVChannelOrder)order;
    s->pix_fmt = s->sw_pix_fmt = (enum AVPixelFormat)(int)format;
    s->sample_fmt = (enum AVSampleFormat)(int)format;
    return true;
}
bool ff_vive_cx_callbacks(uint64_t ctx)
{
    AVCodecContext *s = CX_CTX(ctx);
    s->get_buffer2 = avcodec_default_get_buffer2;
    s->get_format = avcodec_default_get_format;
    s->get_encode_buffer = avcodec_default_get_encode_buffer;
    s->execute = avcodec_default_execute;
    s->execute2 = avcodec_default_execute2;
    return true;
}
bool ff_vive_cx_new_private(uint64_t ctx, uint64_t bytes, uint64_t *data)
{
    void *private_data = av_mallocz((size_t)bytes);
    CX_CTX(ctx)->priv_data = private_data;
    *data = CX_ADDR(private_data);
    return true;
}
bool ff_vive_cx_init_private(uint64_t data, uint64_t cls)
{
    *CX_PTR(const AVClass *, data) = CX_PTR(const AVClass, cls);
    av_opt_set_defaults(CX_PTR(void, data));
    return true;
}
bool ff_vive_cx_override_at(uint64_t items, uint64_t index, uint64_t *key, uint64_t *value)
{
    const FFCodecDefault *o = &CX_PTR(const FFCodecDefault, items)[index];
    *key = CX_ADDR(o->key);
    *value = CX_ADDR(o->value);
    return true;
}
bool ff_vive_cx_apply_override(uint64_t ctx, uint64_t key, uint64_t value, uint64_t *status)
{
    *status = (uint64_t)(int64_t)av_opt_set(CX_CTX(ctx), CX_PTR(const char, key), CX_PTR(const char, value), 0);
    return true;
}
bool ff_vive_cx_nomem(uint64_t *status) { *status = (uint64_t)(int64_t)AVERROR(ENOMEM); return true; }
bool ff_vive_cx_require_override(uint64_t status) { av_assert0((int)status >= 0); return true; }
bool ff_vive_cx_close(uint64_t ctx) { ff_codec_close(CX_CTX(ctx)); return true; }
#define CX_RELEASE(field) \
    bool ff_vive_cx_release_##field(uint64_t ctx) { av_freep(&CX_CTX(ctx)->field); return true; }
CX_RELEASE(extradata)
CX_RELEASE(subtitle_header)
CX_RELEASE(intra_matrix)
CX_RELEASE(chroma_intra_matrix)
CX_RELEASE(inter_matrix)
CX_RELEASE(rc_override)
#undef CX_RELEASE

AVCodecContext *avcodec_alloc_context3(const AVCodec *codec)
{
    uint64_t ctx, flags;
    CX_CALL(media_flags, (uint64_t)(int64_t)(codec ? codec->type : AVMEDIA_TYPE_UNKNOWN), &flags);
    CX_CALL(allocate, CX_ADDR(codec), flags, &ctx);
    return CX_CTX(ctx);
}
void avcodec_free_context(AVCodecContext **ctx)
{
    CX_CALL(free, CX_ADDR(ctx));
}
