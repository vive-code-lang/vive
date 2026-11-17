/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavcodec/av1dec.h"
#include "libavcodec/hwaccel_internal.h"
#include "libavcodec/internal.h"
#include "libavcodec/vaapi_decode.h"
#include "libavcodec/cbs.h"
#include "libavformat/avformat.h"
#include "libavutil/avassert.h"
#include "libavutil/mem.h"
#include <stdio.h>

/* Each executable links an original or checked registered accelerator.
 * Capture the exact parameters passed to the driver and use real AVFrames. */
extern const FFHWAccel capture_av1_vaapi;
static unsigned serial, pictures, groups, tiles, packet_bytes, cancels, releases;
static int param_rc, slice_rc, issue_rc, buffer_rc, init_rc, uninit_rc;
static int alloc_at, refuse_alloc, ref_at, refuse_ref, refuse_grow;
static void emit(const void *p, size_t n) { av_assert0(fwrite(p, 1, n, stdout) == n); }
static void event(char id, int status) { emit(&id, 1); emit(&status, sizeof(status)); }
static void buffer_freed(void *cookie, uint8_t *p) { releases++; av_free(p); }
static void attach(AVFrame *f)
{
    f->format = AV_PIX_FMT_VAAPI;
    f->width = f->height = 32;
    f->buf[0] = av_buffer_create(av_malloc(1), 1, buffer_freed, NULL, 0);
    av_assert0(f->buf[0]);
    f->data[3] = (uint8_t *)(uintptr_t)++serial;
}
int probe_get_buffer(AVCodecContext *c, AVFrame *f, int flags)
{
    event('B', flags);
    if (buffer_rc >= 0) attach(f);
    return buffer_rc;
}
AVFrame *probe_alloc(void)
{
    event('A', ++alloc_at);
    return alloc_at == refuse_alloc ? NULL : av_frame_alloc();
}
void probe_free(AVFrame **p) { event('F', !!*p); av_frame_free(p); }
int probe_ref(AVFrame *to, const AVFrame *from)
{
    event('R', ff_vaapi_get_surface_id((AVFrame *)from));
    return ++ref_at == refuse_ref ? AVERROR(ENOMEM) : av_frame_ref(to, from);
}
void *probe_grow(void *old, size_t n, size_t size)
{
    event('G', n);
    return refuse_grow ? NULL : av_realloc_array(old, n, size);
}
int probe_param(AVCodecContext *c, VAAPIDecodePicture *pic, int type, const void *data, size_t n)
{
    av_assert0(type == VAPictureParameterBufferType && n == sizeof(VADecPictureParameterBufferAV1));
    pictures++;
    event('P', pic->output_surface); emit(data, n);
    return param_rc;
}
int probe_slice(AVCodecContext *c, VAAPIDecodePicture *pic, const void *params, int count,
                size_t param_size, const void *bytes, size_t n)
{
    av_assert0(param_size == sizeof(VASliceParameterBufferAV1));
    groups++; tiles += count; packet_bytes += n;
    event('S', count);
    /* The libva record has ABI padding between its byte anchor and word
     * tile-list index. FFmpeg leaves that byte indeterminate on x86. */
    for (int i = 0; i < count; i++) {
        const uint8_t *tile = (const uint8_t *)params + i * param_size;
        size_t occupied = offsetof(VASliceParameterBufferAV1, anchor_frame_idx) + sizeof(uint8_t);
        size_t next = offsetof(VASliceParameterBufferAV1, tile_idx_in_tile_list);
        emit(tile, occupied); emit(tile + next, param_size - next);
    }
    event('D', n); emit(bytes, n);
    return slice_rc;
}
int probe_issue(AVCodecContext *c, VAAPIDecodePicture *p) { event('I', p->output_surface); return issue_rc; }
int probe_cancel(AVCodecContext *c, VAAPIDecodePicture *p) { cancels++; event('C', p->output_surface); return 0; }
int probe_init(AVCodecContext *c) { event('N', init_rc); return init_rc; }
int probe_uninit(AVCodecContext *c) { event('U', uninit_rc); return uninit_rc; }
int probe_frame_params(AVCodecContext *c, AVBufferRef *r) { return 0; }

typedef struct {
    AVCodecContext ctx;
    AVCodecInternal internal;
    AV1DecContext decoder;
    AV1RawSequenceHeader sequence;
    AV1RawFrameHeader header;
    VAAPIDecodePicture picture;
} Input;
static Input *open_input(void)
{
    Input *in = av_mallocz(sizeof(*in));
    av_assert0(in);
    in->ctx.priv_data = &in->decoder;
    in->ctx.internal = &in->internal;
    in->internal.hwaccel_priv_data = av_mallocz(capture_av1_vaapi.priv_data_size);
    in->decoder.cur_frame.hwaccel_picture_private = &in->picture;
    in->decoder.raw_frame_header = &in->header;
    in->decoder.raw_seq = &in->sequence;
    in->decoder.cur_frame.f = av_frame_alloc();
    attach(in->decoder.cur_frame.f);
    return in;
}
static void close_input(Input *in)
{
    event('u', capture_av1_vaapi.uninit(&in->ctx));
    av_free(in->internal.hwaccel_priv_data);
    for (int i = 0; i < 8; ++i) av_frame_free(&in->decoder.ref[i].f);
    av_frame_free(&in->decoder.cur_frame.f);
    av_freep(&in->decoder.tile_group_info);
    av_free(in);
}
static void fill(void *object, size_t n, unsigned seed)
{
    uint8_t *p = object;
    for (size_t i = 0; i < n; i++) { seed = seed * 1664525u + 1013904223u; p[i] = seed >> 24; }
}
static void synthetic_header(Input *in, unsigned k, int boundary)
{
    AV1RawFrameHeader *h = &in->header;
    AV1RawFilmGrainParams *g = &in->decoder.cur_frame.film_grain;
    AV1RawSequenceHeader *s = &in->sequence;
    fill(h, sizeof(*h), k + 79); fill(s, sizeof(*s), k + 111); fill(g, sizeof(*g), k + 113);
    fill(in->decoder.cur_frame.gm_params, sizeof(in->decoder.cur_frame.gm_params), k + 9);
    s->seq_profile = k % 29 ? k % 3 : 3;
    s->color_config.high_bitdepth = k / 3 & 1; s->color_config.twelve_bit = k / 6 & 1;
    s->film_grain_params_present = k / 5 & 1;
    in->ctx.export_side_data = k & 8 ? AV_CODEC_EXPORT_DATA_FILM_GRAIN : 0;
    g->apply_grain = k & 1;
    g->num_y_points = k % 15; g->num_cb_points = k % 11; g->num_cr_points = (k + 7) % 11;
    h->frame_type = k % 4; h->show_frame = k / 4 & 1; h->cdef_bits = k % 4;
    h->use_superres = k & 1; h->coded_denom = k & 7;
    for (int i = 0; i < 3; i++) h->lr_type[i] = (k + i) % 4;
    h->tile_cols = k % 63 + 1;
    h->tile_rows = 1 + (17*k) % FFMIN(63, 512 / h->tile_cols);
    if (boundary && (k & 3) == 1) {
        h->tile_cols = 64; h->tile_rows = 1 + k / 4 % 8;
    } else if (boundary && (k & 3) == 2) {
        h->tile_rows = 64; h->tile_cols = 1 + k / 4 % 8;
    }
    for (int i = 0; i < 64; i++) h->feature_enabled[i >> 3][i & 7] &= 1;
    for (int i = 0; i < 8; i++) {
        in->decoder.cur_frame.gm_invalid[i] = (k + i) & 1;
        in->decoder.cur_frame.gm_type[i] = (k + i) & 3;
    }
    in->decoder.cur_frame.force_integer_mv = k & 1;
}
static void stress(int boundary)
{
    uint8_t packet[128]; fill(packet, sizeof(packet), 711);
    for (int nth = 1; nth <= 10; nth++) {
        Input *in = open_input();
        alloc_at = 0; refuse_alloc = nth;
        init_rc = nth == 10 ? AVERROR(EINVAL) : 0; uninit_rc = -nth;
        event('n', capture_av1_vaapi.init(&in->ctx));
        close_input(in);
    }
    refuse_alloc = init_rc = uninit_rc = 0;
    Input *in = open_input();
    av_assert0(!capture_av1_vaapi.init(&in->ctx));
    in->decoder.tile_group_info = av_calloc(96, sizeof(TileGroupInfo));
    av_assert0(in->decoder.tile_group_info);
    for (int j = 0; j < 8; j += 2) {
        in->decoder.ref[j].f = av_frame_alloc();
        attach(in->decoder.ref[j].f);
    }
    for (unsigned k = 1; k <= 1024; k++) {
        synthetic_header(in, k, boundary);
        param_rc = k % 19 ? (k % 23 ? 0 : 7) : AVERROR(ENOSYS);
        slice_rc = k % 11 ? (k % 13 ? 0 : 9) : AVERROR(EACCES);
        issue_rc = k % 17 ? 0 : AVERROR(EIO);
        buffer_rc = k % 31 ? 0 : AVERROR(EINVAL);
        ref_at = 0; refuse_ref = k % 7 ? 0 : 1 + k % 6;
        int rc = capture_av1_vaapi.start_frame(&in->ctx, NULL, NULL, 0);
        event('p', rc);
        if (rc < 0 || in->sequence.seq_profile > 2) continue;
        for (int pass = 0; pass < 2; pass++) {
            unsigned first = k % 12, count = pass ? 1 + k % 8 : 1 + k % 72;
            in->decoder.tg_start = first; in->decoder.tg_end = first + count - 1;
            for (unsigned j = first; j < first + count; j++) {
                TileGroupInfo *t = &in->decoder.tile_group_info[j];
                t->tile_offset = j; t->tile_size = 1; t->tile_row = j / 5; t->tile_column = j % 5;
            }
            refuse_grow = !pass && k % 5 == 0;
            event('s', capture_av1_vaapi.decode_slice(&in->ctx, packet, sizeof(packet)));
        }
        event('e', capture_av1_vaapi.end_frame(&in->ctx));
    }
    close_input(in);
}
/* Compile these test entry points with the stock software decoder to feed
 * genuine reconstructed grain, motion parameters and tile offsets to VA. */
void probe_decoder_prepare(AV1DecContext *s);
int probe_decoder_tiles(AVCodecContext *av, const AV1RawTileGroup *tiles);

static void begin_frame(Input *in, const AV1RawFrameHeader *h)
{
    in->header = *h;
    av_frame_unref(in->decoder.cur_frame.f);
    attach(in->decoder.cur_frame.f);
    probe_decoder_prepare(&in->decoder);
    int rc = capture_av1_vaapi.start_frame(&in->ctx, NULL, NULL, 0);
    event('p', rc); av_assert0(rc == 0);
}
static void end_frame(Input *in)
{
    int rc = capture_av1_vaapi.end_frame(&in->ctx);
    event('e', rc); av_assert0(rc == 0);
    for (int i = 0; i < 8; ++i) {
        if (!(in->header.refresh_frame_flags & (1 << i))) continue;
        AV1Frame *dst = &in->decoder.ref[i];
        if (!dst->f) dst->f = av_frame_alloc();
        av_frame_unref(dst->f);
        av_assert0(!av_frame_ref(dst->f, in->decoder.cur_frame.f));
        dst->film_grain = in->decoder.cur_frame.film_grain;
        memcpy(dst->gm_params, in->decoder.cur_frame.gm_params, sizeof(dst->gm_params));
    }
}
static void units(Input *in, const CodedBitstreamFragment *f)
{
    for (int i = 0; i < f->nb_units; i++) {
        AV1RawOBU *raw = f->units[i].content;
        if (!raw) continue;
        int type = f->units[i].type;
        if (type == AV1_OBU_SEQUENCE_HEADER) { in->sequence = raw->obu.sequence_header; continue; }
        if (type == AV1_OBU_FRAME || type == AV1_OBU_FRAME_HEADER) {
            const AV1RawFrameHeader *h = type == AV1_OBU_FRAME ? &raw->obu.frame.header : &raw->obu.frame_header;
            if (h->show_existing_frame) continue;
            begin_frame(in, h);
        }
        if (type == AV1_OBU_FRAME || type == AV1_OBU_TILE_GROUP) {
            const AV1RawTileGroup *g = type == AV1_OBU_FRAME ? &raw->obu.frame.tile_group : &raw->obu.tile_group;
            av_assert0(!probe_decoder_tiles(&in->ctx, g));
            av_assert0(!capture_av1_vaapi.decode_slice(&in->ctx, g->tile_data.data, g->tile_data.data_size));
            if (g->tg_end + 1 == in->header.tile_cols * in->header.tile_rows) end_frame(in);
        }
    }
}
static void media(const char *path)
{
    Input *in = open_input();
    CodedBitstreamContext *reader = NULL;
    CodedBitstreamFragment frag = { 0 };
    AVFormatContext *format = NULL;
    AVPacket *pkt = av_packet_alloc();
    av_assert0(!capture_av1_vaapi.init(&in->ctx));
    av_assert0(!avformat_open_input(&format, path, NULL, NULL));
    av_assert0(avformat_find_stream_info(format, NULL) >= 0);
    int video = av_find_best_stream(format, AVMEDIA_TYPE_VIDEO, -1, -1, NULL, 0);
    av_assert0(video >= 0 && !ff_cbs_init(&reader, AV_CODEC_ID_AV1, NULL));
    AVCodecParameters *par = format->streams[video]->codecpar;
    if (par->extradata_size) {
        av_assert0(!ff_cbs_read_extradata(reader, &frag, par));
        units(in, &frag); ff_cbs_fragment_reset(&frag);
    }
    while (av_read_frame(format, pkt) >= 0) {
        if (pkt->stream_index == video) {
            av_assert0(!ff_cbs_read_packet(reader, &frag, pkt));
            units(in, &frag); ff_cbs_fragment_reset(&frag);
        }
        av_packet_unref(pkt);
    }
    ff_cbs_fragment_free(&frag); ff_cbs_close(&reader);
    av_packet_free(&pkt); avformat_close_input(&format); close_input(in);
}
int main(int argc, char **argv)
{
    av_log_set_level(AV_LOG_QUIET);
    if (argc == 2 && !strcmp(argv[1], "--stress")) stress(0);
    else if (argc == 2 && !strcmp(argv[1], "--max-grid")) stress(1);
    else for (int i = 1; i < argc; ++i) media(argv[i]);
    av_assert0(pictures && groups && tiles && packet_bytes && serial == releases);
    fprintf(stderr, "%u pictures, %u tile groups, %u tiles, %u compressed bytes, %u cancels, %u surfaces released\n",
            pictures, groups, tiles, packet_bytes, cancels, releases);
    return 0;
}
