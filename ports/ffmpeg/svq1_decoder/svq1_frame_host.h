/* SPDX-License-Identifier: LGPL-2.1-or-later */
typedef struct SVQ1FrameJob {
    AVCodecContext *av;
    SVQ1Context *s;
    AVFrame *frame;
    const AVPacket *packet;
    int *got;
    int buggy;
} SVQ1FrameJob;

static SVQ1FrameJob *svq1_job(uint64_t job) { return (SVQ1FrameJob *)(uintptr_t)job; }

static uint64_t svq1_read_prefix(GetBitContext *gb, int skip)
{
    uint64_t value;
    uint8_t state[24] = {0};
    vive_ff_load_bits(state, gb);
    av_assert0(vive_svq1_prefix(gb->buffer, (gb->size_in_bits + 7u) / 8 + AV_INPUT_BUFFER_PADDING_SIZE,
                                state, sizeof(state), skip, &value));
    vive_ff_store_bits(gb, state);
    return value;
}

bool ff_vive_svq1_reader(uint64_t token, uint64_t swapped, uint64_t *status)
{
    SVQ1FrameJob *j = svq1_job(token);
    *status = init_get_bits8(&j->s->gb, swapped ? j->s->pkt_swapped : j->packet->data, j->packet->size);
    if (swapped && !*status) svq1_read_prefix(&j->s->gb, 1);
    return true;
}

bool ff_vive_svq1_code(uint64_t token, uint64_t *code)
{
    SVQ1Context *s = svq1_job(token)->s;
    *code = s->frame_code = svq1_read_prefix(&s->gb, 0);
    return true;
}

bool ff_vive_svq1_rotation(uint64_t token, uint64_t size, uint64_t *ok)
{
    SVQ1FrameJob *j = svq1_job(token);
    av_fast_padded_malloc(&j->s->pkt_swapped, &j->s->pkt_swapped_allocated, size);
    *ok = !!j->s->pkt_swapped;
    return !*ok || vive_svq1_rotate(j->packet->data, size, j->s->pkt_swapped, size, HAVE_BIGENDIAN);
}

bool ff_vive_svq1_temporal(uint64_t token, uint64_t reference, uint64_t buggy)
{
    SVQ1FrameJob *j = svq1_job(token);
    j->s->last_tempref = reference;
    j->s->nonref = 0;
    j->buggy = buggy;
    return true;
}

bool ff_vive_svq1_picture(uint64_t token, uint64_t kind, uint64_t nonref)
{
    SVQ1FrameJob *j = svq1_job(token);
    j->frame->pict_type = kind;
    j->s->nonref = nonref;
    return true;
}

bool ff_vive_svq1_checksum(uint64_t token, uint64_t value)
{
    SVQ1FrameJob *j = svq1_job(token);
    GetBitContext *gb = &j->s->gb;
    int sum = av_bswap16(av_crc(av_crc_get_table(AV_CRC_16_CCITT), av_bswap16(value), gb->buffer, gb->size_in_bits >> 3));
    ff_dlog(j->av, "%s checksum (%02x) for packet data\n", sum ? "incorrect" : "correct", sum);
    return true;
}

bool ff_vive_svq1_message(uint64_t token, const uint8_t *text, size_t size)
{
    av_log(svq1_job(token)->av, AV_LOG_INFO, "embedded message:\n%s\n", (const char *)text);
    return true;
}

bool ff_vive_svq1_geometry(uint64_t token, uint64_t width, uint64_t height)
{
    SVQ1Context *s = svq1_job(token)->s;
    s->width = width;
    s->height = height;
    return true;
}

bool ff_vive_svq1_frame_header(uint64_t token, uint64_t *fault, uint64_t *width, uint64_t *height,
                               uint64_t *kind, uint64_t *nonref, uint64_t *left)
{
    SVQ1FrameJob *j = svq1_job(token);
    SVQ1Context *s = j->s;
    GetBitContext *gb = &s->gb;
    uint8_t state[24] = {0}, text[256];
    vive_ff_load_bits(state, gb);
    bool ok = vive_svq1_header(token, gb->buffer, (gb->size_in_bits + 7u) / 8 + AV_INPUT_BUFFER_PADDING_SIZE,
         string_table, sizeof(string_table), (const uint8_t *)ff_svq1_frame_size_table, sizeof(ff_svq1_frame_size_table),
         state, sizeof(state), text, sizeof(text), s->frame_code, s->last_tempref, j->av->extradata_size,
         s->width, s->height, HAVE_BIGENDIAN, fault);
    vive_ff_store_bits(gb, state);
    *width = s->width; *height = s->height; *kind = j->frame->pict_type; *nonref = s->nonref;
    *left = get_bits_left(gb);
    return ok;
}

bool ff_vive_svq1_dimensions(uint64_t token, uint64_t w, uint64_t h, uint64_t *status)
{
    *status = ff_set_dimensions(svq1_job(token)->av, w, h);
    return true;
}

bool ff_vive_svq1_buffer(uint64_t token, uint64_t reference, uint64_t *status)
{
    SVQ1FrameJob *j = svq1_job(token);
    *status = ff_get_buffer(j->av, j->frame, reference ? AV_GET_BUFFER_FLAG_REF : 0);
    return true;
}

bool ff_vive_svq1_vectors(uint64_t token, uint64_t bytes, uint64_t *ok)
{
    SVQ1Context *s = svq1_job(token)->s;
    av_fast_padded_malloc(&s->pmv, &s->pmv_allocated, bytes);
    *ok = !!s->pmv;
    return true;
}

bool ff_vive_svq1_previous(uint64_t token, uint64_t plane, uint64_t w, uint64_t h, uint64_t *ok)
{
    AVFrame *previous = svq1_job(token)->s->prev;
    *ok = previous->data[plane] && previous->width == w && previous->height == h;
    return true;
}

bool ff_vive_svq1_clear(uint64_t token, uint64_t count)
{
    SVQ1Context *s = svq1_job(token)->s;
    memset(s->pmv, 0, count * sizeof(*s->pmv));
    return true;
}

bool ff_vive_svq1_decode_block(uint64_t token, uint64_t kind, uint64_t plane, uint64_t x, uint64_t y,
                               uint64_t w, uint64_t h, uint64_t *status)
{
    SVQ1FrameJob *j = svq1_job(token);
    SVQ1Context *s = j->s;
    int pitch = j->frame->linesize[plane];
    uint8_t *target = j->frame->data[plane] + x + (ptrdiff_t)y * pitch;
    *status = kind == AV_PICTURE_TYPE_I ? svq1_decode_block_intra(&s->gb, target, pitch) :
              svq1_decode_delta_block(j->av, &s->hdsp, &s->gb, target, s->prev->data[plane], pitch,
                                      s->pmv, x, y, w, h, j->buggy);
    return true;
}

bool ff_vive_svq1_record(uint64_t token, uint64_t *status)
{
    SVQ1FrameJob *j = svq1_job(token);
    *status = av_frame_replace(j->s->prev, j->frame);
    return true;
}

bool ff_vive_svq1_output(uint64_t token)
{
    *svq1_job(token)->got = 1;
    return true;
}

bool ff_vive_svq1_notice(uint64_t token, uint64_t code)
{
    AVCodecContext *c = svq1_job(token)->av;
    if (code == 0) av_log(c, AV_LOG_ERROR, "Input packet too small\n");
    if (code == 1) av_log(c, AV_LOG_ERROR, "Invalid frame type.\n");
    if (code == 2) av_log(c, AV_LOG_ERROR, "Missing reference frame.\n");
    if (code == 3) av_log(c, AV_LOG_ERROR, "Error in svq1_decode_block %i (keyframe)\n", AVERROR_INVALIDDATA);
    return true;
}

bool ff_vive_svq1_allocate_reference(uint64_t token, uint64_t *ok)
{
    AVCodecContext *c = (AVCodecContext *)(uintptr_t)token;
    SVQ1Context *s = c->priv_data;
    s->prev = av_frame_alloc();
    *ok = !!s->prev;
    return true;
}

bool ff_vive_svq1_configure(uint64_t token, uint64_t width, uint64_t height, uint64_t temp)
{
    AVCodecContext *c = (AVCodecContext *)(uintptr_t)token;
    SVQ1Context *s = c->priv_data;
    static AVOnce once = AV_ONCE_INIT;
    s->width = width; s->height = height;
    c->pix_fmt = AV_PIX_FMT_YUV410P;
    ff_hpeldsp_init(&s->hdsp, c->flags);
    ff_thread_once(&once, svq1_build_books);
    s->last_tempref = temp;
    return true;
}

bool ff_vive_svq1_dispose(uint64_t token, uint64_t owner)
{
    AVCodecContext *c = (AVCodecContext *)(uintptr_t)token;
    SVQ1Context *s = c->priv_data;
    switch (owner) {
    case 0: av_frame_free(&s->prev); break;
    case 1: av_freep(&s->pkt_swapped); s->pkt_swapped_allocated = 0; break;
    case 2: av_freep(&s->pmv); s->pmv_allocated = 0; break;
    case 3: av_frame_unref(s->prev); break;
    }
    return true;
}

static int svq1_decode_frame(AVCodecContext *c, AVFrame *frame, int *got, AVPacket *packet)
{
    SVQ1FrameJob job = { c, c->priv_data, frame, packet, got, 0 };
    uint64_t status;
    av_assert0(vive_svq1_frame((uintptr_t)&job, packet->size, (int)c->skip_frame, !!(c->flags & AV_CODEC_FLAG_GRAY),
                               AVERROR_INVALIDDATA, AVERROR(ENOMEM), &status));
    return (int)status;
}

static av_cold int svq1_decode_init(AVCodecContext *c)
{
    uint64_t status;
    av_assert0(vive_svq1_decode_start((uintptr_t)c, c->width, c->height, AVERROR(ENOMEM), &status));
    return (int)status;
}

static av_cold int svq1_decode_end(AVCodecContext *c) { av_assert0(vive_svq1_decode_end((uintptr_t)c, 0)); return 0; }
static void svq1_flush(AVCodecContext *c) { av_assert0(vive_svq1_decode_end((uintptr_t)c, 1)); }
