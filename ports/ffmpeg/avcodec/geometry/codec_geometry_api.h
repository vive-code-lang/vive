/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_codec_geometry.h>
#include <codec_geometry_rules.h>

#define CG_WORD(p) ((uint64_t)(uintptr_t)(p))
#define CG_SIGN(n) ((uint64_t)(int64_t)(n))
#define CG_CALL(name, ...) av_assert0(vive_cg_##name(__VA_ARGS__))
static inline AVCodecContext *cg_ctx(uint64_t addr) { return (AVCodecContext *)(uintptr_t)addr; }
static inline AVFrame *cg_frame(uint64_t addr) { return (AVFrame *)(uintptr_t)addr; }
static inline const CgCodec *cg_policy(enum AVCodecID id)
{
    static const CgCodec empty = {0};
    return (unsigned)id < FF_ARRAY_ELEMS(cg_codecs) ? &cg_codecs[id] : &empty;
}
bool ff_vive_cg_rules(uint64_t addr, uint64_t *family, uint64_t *block, uint64_t *flags,
                      uint64_t *chroma_x, uint64_t *chroma_y)
{
    const AVCodecContext *ctx = cg_ctx(addr);
    const AVPixFmtDescriptor *d = av_pix_fmt_desc_get(ctx->pix_fmt);
    const CgCodec *codec = cg_policy(ctx->codec_id);
    *family = (unsigned)ctx->pix_fmt < FF_ARRAY_ELEMS(cg_formats) ? cg_formats[ctx->pix_fmt] : 0;
    *block = codec->blocks[*family]; *flags = codec->flags;
    *chroma_x = d ? d->log2_chroma_w : 0; *chroma_y = d ? d->log2_chroma_h : 0;
    return true;
}
bool ff_vive_cg_flags(uint64_t addr, uint64_t *flags, uint64_t *lowres)
{ const AVCodecContext *c = cg_ctx(addr); *flags = cg_policy(c->codec_id)->flags; *lowres = CG_SIGN(c->lowres); return true; }
bool ff_vive_cg_read(uint64_t addr, uint64_t *value) { *value = *(const unsigned *)(uintptr_t)addr; return true; }
bool ff_vive_cg_write(uint64_t addr, uint64_t value) { *(int *)(uintptr_t)addr = (int)(uint32_t)value; return true; }
bool ff_vive_cg_line_slot(uint64_t addr, uint64_t i, uint64_t *out)
{ *out = CG_WORD(&((int *)(uintptr_t)addr)[i]); return true; }
bool ff_vive_cg_stride(uint64_t *bytes) { *bytes = STRIDE_ALIGN; return true; }
bool ff_vive_cg_check_size(uint64_t addr, uint64_t w, uint64_t h, uint64_t *status)
{
    AVCodecContext *c = cg_ctx(addr);
    *status = CG_SIGN(av_image_check_size2(w, h, c->max_pixels, AV_PIX_FMT_NONE, 0, c)); return true;
}
bool ff_vive_cg_dimensions(uint64_t addr, uint64_t w, uint64_t h, uint64_t dw, uint64_t dh)
{
    AVCodecContext *c = cg_ctx(addr); c->coded_width = (int)w; c->coded_height = (int)h;
    c->width = (int)dw; c->height = (int)dh; return true;
}
bool ff_vive_cg_validate_sar(uint64_t addr, uint64_t num, uint64_t den, uint64_t *status)
{ const AVCodecContext *c = cg_ctx(addr); *status = CG_SIGN(av_image_check_sar(c->width, c->height,(AVRational){(int)num,(int)den})); return true; }
bool ff_vive_cg_log_sar(uint64_t addr, uint64_t num, uint64_t den)
{ av_log(cg_ctx(addr), AV_LOG_WARNING, "ignoring invalid SAR: %d/%d\n", (int)num, (int)den); return true; }
bool ff_vive_cg_store_sar(uint64_t addr, uint64_t num, uint64_t den)
{ cg_ctx(addr)->sample_aspect_ratio = (AVRational){(int)num,(int)den}; return true; }
bool ff_vive_cg_sample_size(uint64_t f, uint64_t channels, uint64_t fmt, uint64_t align, uint64_t *needed)
{ *needed = CG_SIGN(av_samples_get_buffer_size(NULL, (int)channels, cg_frame(f)->nb_samples, (enum AVSampleFormat)fmt, (int)align)); return true; }
bool ff_vive_cg_planar(uint64_t fmt, uint64_t *yes) { *yes = av_sample_fmt_is_planar((enum AVSampleFormat)fmt); return true; }
bool ff_vive_cg_fixed(uint64_t *n) { *n = AV_NUM_DATA_POINTERS; return true; }
bool ff_vive_cg_new_table(uint64_t f, uint64_t n, uint64_t *table)
{ AVFrame *frame = cg_frame(f); frame->extended_data = av_calloc(n, sizeof(*frame->extended_data)); *table = CG_WORD(frame->extended_data); return true; }
bool ff_vive_cg_inline(uint64_t f) { AVFrame *frame = cg_frame(f); frame->extended_data = frame->data; return true; }
bool ff_vive_cg_samples(uint64_t f, uint64_t ch, uint64_t fmt, uint64_t data, uint64_t align, uint64_t *status)
{
    AVFrame *frame = cg_frame(f);
    *status = CG_SIGN(av_samples_fill_arrays(frame->extended_data, &frame->linesize[0], (const uint8_t *)(uintptr_t)data,
                                            (int)ch, frame->nb_samples, (enum AVSampleFormat)fmt, (int)align));
    return true;
}
bool ff_vive_cg_external(uint64_t f, uint64_t *yes) { AVFrame *frame = cg_frame(f); *yes = frame->extended_data != frame->data; return true; }
bool ff_vive_cg_free_table(uint64_t f) { av_freep(&cg_frame(f)->extended_data); return true; }
bool ff_vive_cg_copy_view(uint64_t f, uint64_t i) { AVFrame *frame = cg_frame(f); frame->data[i] = frame->extended_data[i]; return true; }
bool ff_vive_cg_error(uint64_t invalid, uint64_t *status) { *status = CG_SIGN(invalid ? AVERROR(EINVAL) : AVERROR(ENOMEM)); return true; }

int ff_set_dimensions(AVCodecContext *s, int width, int height)
{ uint64_t status; CG_CALL(dimensions, CG_WORD(s), (unsigned)width, (unsigned)height, &status); return (int)status; }
int ff_set_sar(AVCodecContext *s, AVRational sar)
{ uint64_t status; CG_CALL(sar, CG_WORD(s), (unsigned)sar.num, (unsigned)sar.den, &status); return (int)status; }
void avcodec_align_dimensions2(AVCodecContext *s, int *w, int *h, int lines[AV_NUM_DATA_POINTERS])
{ uint64_t result; CG_CALL(align, CG_WORD(s), CG_WORD(w), CG_WORD(h), CG_WORD(lines), 0, &result); }
void avcodec_align_dimensions(AVCodecContext *s, int *w, int *h)
{ uint64_t result; CG_CALL(align, CG_WORD(s), CG_WORD(w), CG_WORD(h), 0, 1, &result); }
int avcodec_fill_audio_frame(AVFrame *f, int channels, enum AVSampleFormat fmt, const uint8_t *data, int size, int align)
{ uint64_t status; CG_CALL(audio, CG_WORD(f), CG_SIGN(channels), (unsigned)fmt, CG_WORD(data), CG_SIGN(size), CG_SIGN(align), &status); return (int)status; }
