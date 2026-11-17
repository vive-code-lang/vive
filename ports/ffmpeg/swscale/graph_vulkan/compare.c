/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "config.h"
#include <stdio.h>
#include <stdlib.h>
#include "libavutil/cpu.h"
#include "libavutil/frame.h"
#include "libavutil/hwcontext.h"
#include "libavutil/imgutils.h"
#include "libavutil/pixdesc.h"
#include "libswscale/swscale_internal.h"
#include "libswscale/ops_internal.h"
#include "libswscale/vulkan/ops.h"
#if CONFIG_LIBVIVE_SWSCALE_GRAPH_VULKAN
#include <vk_graph_copy.h>
#endif

extern const SwsOpBackend backend_vulkan;
static int programs, pixels;
static bool stock_oracle, immutable_images;
#if CONFIG_LIBGLSLANG || CONFIG_LIBSHADERC
static int (*real_compile)(FFVulkanContext *, FFVkSPIRVCompiler *, FFVulkanShader *,
                           uint8_t **, size_t *, const char *, void **);
#endif

static void hex(const uint8_t *p, size_t n)
{
    static const char digits[] = "0123456789abcdef";
    for (size_t j = 0; j < n; j++) {
        putchar(digits[p[j] >> 4]);
        putchar(digits[p[j] & 15]);
    }
    putchar('\n');
}

#if CONFIG_LIBGLSLANG || CONFIG_LIBSHADERC
static int observe_shader(FFVulkanContext *v, FFVkSPIRVCompiler *c, FFVulkanShader *s,
                          uint8_t **data, size_t *bytes, const char *entry, void **opaque)
{
    printf("glsl %u\n", s->src.len);
    fwrite(s->src.str, 1, s->src.len, stdout);
    int rc = real_compile(v, c, s, data, bytes, entry, opaque);
    printf("spirv %d", rc);
    if (rc < 0) { putchar('\n'); return rc; }
    printf(" %zu ", *bytes);
    hex(*data, *bytes);
    programs++;
    return rc;
}
#endif

static int image(AVBufferRef *dev, int fmt, int w, int h, AVFrame *out)
{
    AVBufferRef *pool = av_hwframe_ctx_alloc(dev);
    if (!pool) return AVERROR(ENOMEM);
    AVHWFramesContext *ctx = (AVHWFramesContext *)pool->data;
    ctx->format = AV_PIX_FMT_VULKAN;
    ctx->sw_format = fmt;
    const AVPixFmtDescriptor *d = av_pix_fmt_desc_get(fmt);
    ctx->width = FFALIGN(w, 1 << d->log2_chroma_w);
    ctx->height = FFALIGN(h, 1 << d->log2_chroma_h);
    if (immutable_images) {
        AVVulkanFramesContext *vf = ctx->hwctx;
        vf->img_flags = VK_IMAGE_CREATE_ALIAS_BIT;
    }
    int rc = av_hwframe_ctx_init(pool);
    if (rc >= 0) {
        rc = av_hwframe_get_buffer(pool, out, 0);
        out->width = w; out->height = h;
    }
    av_buffer_unref(&pool);
    return rc;
}

static AVFrame *software(int fmt, int w, int h, int seed)
{
    AVFrame *f = av_frame_alloc();
    f->format = fmt; f->width = w; f->height = h;
    if (av_frame_get_buffer(f, 256) < 0) abort();
    const AVPixFmtDescriptor *d = av_pix_fmt_desc_get(fmt);
    for (int p = 0; p < av_pix_fmt_count_planes(fmt); p++) {
        int rows = p == 1 || p == 2 ? AV_CEIL_RSHIFT(h, d->log2_chroma_h) : h;
        for (int y = 0; y < rows; y++)
            for (int x = 0; x < av_image_get_linesize(fmt, w, p); x++)
                f->data[p][y * f->linesize[p] + x] = (seed * 19 + 7 * x + 13 * y + 59 * p) & 255;
    }
    return f;
}

static void props(AVFrame *f, int fmt, int field)
{
    const AVPixFmtDescriptor *d = av_pix_fmt_desc_get(fmt);
    f->color_range = d->flags & AV_PIX_FMT_FLAG_RGB ? AVCOL_RANGE_JPEG : AVCOL_RANGE_MPEG;
    f->colorspace = d->flags & AV_PIX_FMT_FLAG_RGB ? AVCOL_SPC_RGB : AVCOL_SPC_BT709;
    f->color_primaries = AVCOL_PRI_BT709;
    f->color_trc = AVCOL_TRC_BT709;
    if (field) f->flags |= AV_FRAME_FLAG_INTERLACED;
}

static void dump_frame(AVFrame *out)
{
    const int df = out->format, h = out->height, w = out->width;
    const AVPixFmtDescriptor *d = av_pix_fmt_desc_get(df);
    for (int p = 0; p < av_pix_fmt_count_planes(df); p++) {
        int rows = p == 1 || p == 2 ? AV_CEIL_RSHIFT(h, d->log2_chroma_h) : h;
        for (int y = 0; y < rows; y++)
            hex(out->data[p] + y * out->linesize[p], av_image_get_linesize(df, w, p));
    }
}

static int public_frame(SwsContext *sws, AVBufferRef *dev, int sf, int df, int w, int h, int field)
{
    AVFrame *a = av_frame_alloc(), *b = av_frame_alloc();
    AVFrame *sw = software(sf, w, h, 7), *out = software(df, w, h, 8);
    printf("frame %d %d %d %d %d\n", sf, df, w, h, field);
    int rc = image(dev, sf, w, h, a);
    if (rc >= 0) rc = image(dev, df, w, h, b);
    if (rc >= 0) rc = av_hwframe_transfer_data(a, sw, 0);
    if (rc >= 0) rc = av_hwframe_transfer_data(b, out, 0);
    if (rc >= 0) {
        props(a, sf, field); props(b, df, field);
        if (stock_oracle) {
            rc = sws_frame_setup(sws, b, a);
            if (rc >= 0) {
                /* Compare the image actually supplied to the hardware scaler,
                 * including libavutil's odd planar upload/download geometry. */
                av_frame_free(&sw);
                sw = software(sf, w, h, 8);
                rc = av_hwframe_transfer_data(sw, a, 0);
            }
            if (rc >= 0 && sf == df) {
                /* libavutil copies the ceil-sized chroma planes for odd
                 * dimensions. The old host graph floors its final slice. */
                rc = av_frame_copy(out, sw);
            } else if (rc >= 0) {
                SwsContext *cpu = sws_alloc_context();
                av_force_cpu_flags(0);
                cpu->flags = sws->flags;
                cpu->threads = 1;
                props(sw, sf, field); props(out, df, field);
                rc = sws_scale_frame(cpu, out, sw);
                sws_free_context(&cpu);
            }
        } else {
            rc = sws_scale_frame(sws, b, a);
            if (rc >= 0) rc = av_hwframe_transfer_data(out, b, 0);
        }
    }
    printf("result %d\n", rc);
    if (rc >= 0) {
        dump_frame(out);
        pixels++;
    }
    av_frame_free(&out); av_frame_free(&sw);
    av_frame_free(&a); av_frame_free(&b);
    return rc;
}

static void direct(SwsContext *sws, int type, bool packed, int variant)
{
    SwsOp ops[3] = {
        { .op = SWS_OP_READ, .type = type, .rw = { .elems = 4, .packed = packed } },
        { .op = SWS_OP_SWIZZLE, .type = type, .swizzle = SWS_SWIZZLE(2, 1, 0, 3) },
        { .op = SWS_OP_WRITE, .type = type, .rw = { .elems = 4, .packed = packed } },
    };
    SwsOpList list = { .ops = ops, .num_ops = 3 };
    switch (variant) {
    case 1:
        ops[1] = (SwsOp){ .op = SWS_OP_CLEAR, .type = type,
                          .c.q4 = { {1, 1}, {0, 1}, {0, 0}, {type == SWS_PIXEL_F32 ? -7 : 7, 3} } };
        break;
    case 2: list.src.interlaced = true; break;
    case 3: ops[0].rw.frac = 1; break;
    case 4: ops[1] = (SwsOp){ .op = SWS_OP_MIN, .type = type }; break;
    }
    printf("direct %d %d %d\n", type, packed, variant);
    SwsCompiledOp out = {0};
    int rc = backend_vulkan.compile(sws, &list, &out);
    printf("result %d %d %d\n", rc, out.slice_align, out.block_size);
    if (rc >= 0 && !stock_oracle) out.free(out.priv);
}

/* Exercise the Vulkan operation backend directly for integer and float
 * representations wider than the public color planner currently accepts.
 * The reference reads each raw input lane and applies a permutation and a
 * rational clear. It never calls the candidate shader implementation. */
static void typed_dispatch(SwsContext *ctx, AVBufferRef *dev, int index)
{
    const int fmts[][2] = {{AV_PIX_FMT_GBRAP, AV_PIX_FMT_RGBA},
                            {AV_PIX_FMT_GBRAP16LE, AV_PIX_FMT_RGBA64LE},
                            {AV_PIX_FMT_GBRAP32LE, AV_PIX_FMT_RGBA128LE},
                            {AV_PIX_FMT_GBRAPF32LE, AV_PIX_FMT_RGBAF32LE}};
    const int packed = index & 1, kind = (index >> 1) + SWS_PIXEL_U8;
    const int fmt = fmts[index >> 1][packed], w = 33, h = 5;
    const unsigned size = kind == SWS_PIXEL_U8 ? 1 : kind == SWS_PIXEL_U16 ? 2 : 4;
    const int lanes[4] = {2, 1, 0, 3};
    AVFrame *a = av_frame_alloc(), *b = av_frame_alloc();
    AVFrame *src = software(fmt, w, h, 7), *out = software(fmt, w, h, 8);
    SwsOp ops[] = {
        { .op = SWS_OP_READ, .type = kind, .rw = { .elems = 4, .packed = packed } },
        { .op = SWS_OP_SWIZZLE, .type = kind, .swizzle = SWS_SWIZZLE(2, 1, 0, 3) },
        { .op = SWS_OP_CLEAR, .type = kind, .c.q4[1] = { 7, 2 } },
        { .op = SWS_OP_WRITE, .type = kind, .rw = { .elems = 4, .packed = packed } },
    };
    SwsOpList list = { .ops = ops, .num_ops = 4, .order_src = SWS_SWIZZLE(0, 1, 2, 3),
                       .order_dst = SWS_SWIZZLE(0, 1, 2, 3) };
    SwsCompiledOp program = {0};
    printf("dispatch %d %d\n", kind, packed);
    int rc = image(dev, fmt, w, h, a);
    if (rc >= 0) rc = image(dev, fmt, w, h, b);
    if (rc >= 0) rc = av_hwframe_transfer_data(a, src, 0);
    if (rc >= 0) rc = av_hwframe_transfer_data(b, out, 0);
    if (rc >= 0) rc = backend_vulkan.compile(ctx, &list, &program);
    if (rc >= 0 && stock_oracle) {
        rc = av_hwframe_transfer_data(src, a, 0);
        const uint32_t three = 3;
        const float three_half = 3.5f;
        for (int c = 0; rc >= 0 && c < 4; c++)
            for (int y = 0; y < h; y++)
                for (int x = 0; x < w; x++) {
                    int from = packed ? 0 : lanes[c], to = packed ? 0 : c;
                    const uint8_t *in = src->data[from] + y * src->linesize[from] + size * (packed ? 4*x + lanes[c] : x);
                    uint8_t *dst = out->data[to] + y * out->linesize[to] + size * (packed ? 4*x + c : x);
                    if (c != 1) memcpy(dst, in, size);
                    else if (kind == SWS_PIXEL_F32) memcpy(dst, &three_half, size);
                    else for (unsigned k = 0; k < size; k++) dst[k] = k ? 0 : three;
                }
    } else if (rc >= 0) {
        SwsFrame in, target;
        ff_sws_frame_from_avframe(&in, a);
        ff_sws_frame_from_avframe(&target, b);
        SwsOpExec exec = { .width = w, .height = h, .in_frame = &in, .out_frame = &target };
        program.func(&exec, program.priv, 0, 0, w, h);
#if CONFIG_LIBVIVE_SWSCALE_GRAPH_VULKAN
        rc = ff_vive_sws_vk_result(ctx);
#endif
        if (rc >= 0) rc = av_hwframe_transfer_data(out, b, 0);
    }
    printf("result %d\n", rc);
    if (rc >= 0) { dump_frame(out); pixels++; }
    if (!stock_oracle && program.priv) program.free(program.priv);
    av_frame_free(&src); av_frame_free(&out); av_frame_free(&a); av_frame_free(&b);
}

static const int formats[][2] = {
    {AV_PIX_FMT_RGBA, AV_PIX_FMT_BGRA}, {AV_PIX_FMT_0RGB, AV_PIX_FMT_RGBA},
    {AV_PIX_FMT_GBRP, AV_PIX_FMT_GBRAP}, {AV_PIX_FMT_GBRAP, AV_PIX_FMT_GBRP},
    {AV_PIX_FMT_GBRP16LE, AV_PIX_FMT_GBRAP16LE}, {AV_PIX_FMT_GRAY8, AV_PIX_FMT_GBRP},
    {AV_PIX_FMT_YUV420P, AV_PIX_FMT_RGBA}, {AV_PIX_FMT_RGB24, AV_PIX_FMT_BGR24},
    {AV_PIX_FMT_YUV420P, AV_PIX_FMT_YUV420P}, {AV_PIX_FMT_NV12, AV_PIX_FMT_NV12},
    {AV_PIX_FMT_RGBA, AV_PIX_FMT_RGBA}, {AV_PIX_FMT_GBRPF32LE, AV_PIX_FMT_GBRAPF32LE},
};

int main(int argc, char **argv)
{
    if (argc != 4) return 64;
    AVBufferRef *dev = NULL, *second = NULL;
    SwsContext *sws = sws_alloc_context();
    sws->flags |= SWS_UNSTABLE;
    sws->threads = 1;
    av_log_set_level(AV_LOG_ERROR);
    stock_oracle = !strcmp(argv[1], "stock");
    int rc = av_hwdevice_ctx_create(&dev, AV_HWDEVICE_TYPE_VULKAN, NULL, NULL, 0);
    if (rc < 0) { fprintf(stderr, "Vulkan device: %s\n", av_err2str(rc)); return 2; }
    if (ff_sws_vk_init(sws, dev) < 0 || ff_sws_vk_init(sws, dev) < 0) return 3;
#if CONFIG_LIBGLSLANG || CONFIG_LIBSHADERC
    FFVulkanOpsCtx *v = sws_internal(sws)->hw_priv;
    real_compile = v->spvc->compile_shader;
    v->spvc->compile_shader = observe_shader;
#endif
    const int id = atoi(argv[3]);
    if (!strcmp(argv[2], "direct")) {
        for (int packed = 0; packed < 2; packed++)
            for (int variant = 0; variant < 5; variant++) direct(sws, id, packed, variant);
    } else if (!strcmp(argv[2], "dispatch")) {
        typed_dispatch(sws, dev, id);
    } else if (!strcmp(argv[2], "frame")) {
        int k = id % 3, j = id / 3;
        public_frame(sws, dev, formats[j][0], formats[j][1], k ? 33 : 17, k ? 35 : 9, k == 2);
    } else if (!strcmp(argv[2], "lifetime")) {
        if (av_hwdevice_ctx_create(&second, AV_HWDEVICE_TYPE_VULKAN, NULL, NULL, 0) < 0)
            return 4;
        /* More successive compiles than the pin's pool can register. */
        for (int i = 0; i < 20; i++) {
            direct(sws, SWS_PIXEL_U8, 1, 0);
            int dst = CONFIG_LIBGLSLANG || CONFIG_LIBSHADERC ? AV_PIX_FMT_BGRA : AV_PIX_FMT_RGBA;
            if (public_frame(sws, i & 1 ? dev : second, AV_PIX_FMT_RGBA, dst, 33, 35, 0) < 0)
                return 5;
        }
#if CONFIG_LIBGLSLANG || CONFIG_LIBSHADERC
    } else if (!strcmp(argv[2], "limits")) {
        VkPhysicalDeviceLimits *limits = &v->vkctx.props.properties.limits;
        limits->maxComputeWorkGroupSize[0] = 7;
        limits->maxComputeWorkGroupSize[1] = 11;
        limits->maxComputeWorkGroupInvocations = 35;
        if (public_frame(sws, dev, AV_PIX_FMT_RGBA, AV_PIX_FMT_BGRA, 33, 35, 0) < 0) return 8;
#endif
    } else if (!strcmp(argv[2], "retry")) {
        immutable_images = true;
        rc = public_frame(sws, dev, AV_PIX_FMT_RGBA, AV_PIX_FMT_BGRA, 17, 9, 0);
        if (rc != AVERROR(ENOTSUP)) return 6;
        immutable_images = false;
        rc = public_frame(sws, dev, AV_PIX_FMT_RGBA, AV_PIX_FMT_BGRA, 17, 9, 0);
        if (rc < 0) return 7;
    } else return 64;
    printf("summary %d %d\n", programs, pixels);
    /* 8.1.1's inline shader-source buffer and registered shader retain
     * addresses in its temporary VulkanPriv. The source/SPIR-V oracle exits
     * after observing compilation and admission, before the invalid dtor.
     * Checked runs execute the shader and exercise ordinary teardown. */
    if (!stock_oracle) {
        sws_free_context(&sws);
        av_buffer_unref(&dev);
        av_buffer_unref(&second);
    }
    return ferror(stdout);
}
