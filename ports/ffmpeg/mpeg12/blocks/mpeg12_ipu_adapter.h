/* SPDX-License-Identifier: LGPL-2.1-or-later */
#define IPU_BYTES(a) (const uint8_t *)(a), sizeof(a)
#define IPU_EDIT(a) (uint8_t *)(a), sizeof(a)

static int ipu_decode_frame(AVCodecContext *av, AVFrame *frame, int *got, AVPacket *packet)
{
    IPUContext *ipu = av->priv_data;
    Mpeg12SliceContext *s = &ipu->m;
    MPVContext *c = &s->c;
    uint64_t fit, flags, pos, q, issue;
    vive_mpeg12_ipu_fit(av->width, av->height, packet->size, &fit);
    if (!fit) return AVERROR_INVALIDDATA;
    int ret = ff_get_buffer(av, frame, 0);
    if (ret < 0) return ret;
    if ((ret = init_get_bits8(&s->gb, packet->data, packet->size)) < 0) return ret;
    size_t capacity = mpeg12_reader_storage(&s->gb);
    if (!vive_mpeg12_ipu_start(packet->data, capacity, IPU_BYTES(ff_zigzag_direct), IPU_BYTES(ff_alternate_vertical_scan),
                               IPU_BYTES(c->idsp.idct_permutation), IPU_EDIT(c->intra_scantable.permutated),
                               IPU_EDIT(s->last_dc), HAVE_BIGENDIAN, &flags))
        return AVERROR_INVALIDDATA;
    ipu->flags = flags;
    c->intra_dc_precision = flags & 3; c->q_scale_type = !!(flags & 64);
    c->intra_vlc_format = !!(flags & 32); c->alternate_scan = !!(flags & 16);
    c->qscale = 1; s->gb.index = 8;
    int alt = !(flags & 128) && c->intra_vlc_format;
    const RL_VLC_ELEM *rl = alt ? ff_mpeg2_rl_vlc : ff_mpeg1_rl_vlc;
    const uint16_t *chroma = flags & 128 ? c->intra_matrix : c->chroma_intra_matrix;
    for (int y = 0; y < av->height; y += 16) {
        for (int x = 0; x < av->width; x += 16) {
            if (!vive_mpeg12_ipu_mb(packet->data, capacity, (const uint8_t *)rl,
                                    alt ? sizeof(ff_mpeg2_rl_vlc) : sizeof(ff_mpeg1_rl_vlc),
                                    IPU_BYTES(ff_dc_lum_vlc), IPU_BYTES(ff_dc_chroma_vlc),
                                    IPU_BYTES(c->intra_scantable.permutated), IPU_BYTES(c->intra_matrix),
                                    (const uint8_t *)chroma, 64 * sizeof(*chroma),
                                    IPU_EDIT(s->block), IPU_EDIT(c->block_last_index), IPU_EDIT(s->last_dc),
                                    s->gb.index, flags, c->qscale, x == 0 && y == 0, HAVE_BIGENDIAN, &pos, &q, &issue))
                return AVERROR_INVALIDDATA;
            s->gb.index = pos; c->qscale = q;
            if (issue) {
                if (issue == 2 && !(flags & 128))
                    av_log(av, AV_LOG_ERROR, "ac-tex damaged at %d %d\n", c->mb_x, c->mb_y);
                return AVERROR_INVALIDDATA;
            }
            for (int n = 0; n < 6; n++) {
                uint64_t plane, px, py;
                vive_mpeg12_ipu_plane(n, x, y, &plane, &px, &py);
                c->idsp.idct_put(frame->data[plane] + py * frame->linesize[plane] + px, frame->linesize[plane], s->block[n]);
            }
        }
    }
    vive_mpeg12_ipu_end(s->gb.index, s->gb.size_in_bits, &pos, &fit);
    s->gb.index = pos;
    if (!fit) return AVERROR_INVALIDDATA;
    *got = 1;
    return packet->size;
}

static av_cold int ipu_decode_init(AVCodecContext *av)
{
    IPUContext *ipu = av->priv_data;
    MPVContext *c = &ipu->m.c;
    av->pix_fmt = AV_PIX_FMT_YUV420P;
    c->avctx = av;
    ff_idctdsp_init(&c->idsp, av);
    ff_mpeg12_init_vlcs();
    vive_mpeg12_default_matrix(IPU_EDIT(c->intra_matrix), IPU_EDIT(c->chroma_intra_matrix),
                               (const uint8_t *)ff_mpeg1_default_intra_matrix, 64 * sizeof(uint16_t),
                               IPU_BYTES(c->idsp.idct_permutation), HAVE_BIGENDIAN);
    return 0;
}
#undef IPU_BYTES
#undef IPU_EDIT
