/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <stdarg.h>
#include VIVE_TEST_HEVC_DEC

static unsigned observed, original_ok, refused;
static void message(void *ctx, int level, const char *fmt, va_list args)
{
    if (level <= av_log_get_level()) vfprintf(stderr, fmt, args);
}
static void free_entries(SliceHeader *h)
{
    av_freep(&h->entry_point_offset); av_freep(&h->offset); av_freep(&h->size);
}
static int inspect(HEVCContext *s, SliceHeader *h, GetBitContext *gb, unsigned variation)
{
    int ret = hls_slice_header(h, s, gb);
    SliceHeader state = *h;
    int origin = h->short_term_rps == NULL ? -2 : -3;
    if (h->short_term_rps == &h->slice_rps) origin = -1;
    for (unsigned i = 0; i < FF_ARRAY_ELEMS(s->ps.sps_list); i++) {
        const HEVCSPS *p = s->ps.sps_list[i];
        if (!p) continue;
        for (unsigned j = 0; j < FF_ARRAY_ELEMS(p->st_rps); j++)
            if (h->short_term_rps == &p->st_rps[j])
                origin = i * HEVC_MAX_SHORT_TERM_REF_PIC_SETS + j;
    }
    state.short_term_rps = NULL;
    state.entry_point_offset = NULL; state.offset = state.size = NULL;
    int meta[] = { variation, ret, get_bits_count(gb), origin, !!h->entry_point_offset,
                   !!h->offset, !!h->size, h->num_entry_point_offsets };
    fwrite(meta, sizeof(meta), 1, stdout); fwrite(&state, sizeof(state), 1, stdout);
    if (h->entry_point_offset)
        fwrite(h->entry_point_offset, sizeof(*h->entry_point_offset), h->num_entry_point_offsets, stdout);
    observed++;
    original_ok += variation == 0 && ret == 0;
    refused += ret < 0;
    return ret;
}

static void variants(HEVCContext *s, const H2645NAL *nal, unsigned sequence)
{
    for (unsigned v = 1; v <= 6; v++) {
        int start = get_bits_count(&nal->gb), end = nal->size_bits;
        unsigned cut[] = { 0, 0, 5 + sequence % 23, 25 + sequence % 97 };
        int extent = v <= 3 ? FFMIN(end, start + (int)cut[v]) : end;
        size_t n = (extent + 7) / 8;
        uint8_t *data = av_mallocz(n + AV_INPUT_BUFFER_PADDING_SIZE);
        memcpy(data, nal->data, n);
        if (v >= 4 && extent > start) {
            unsigned at = start + (sequence * 97u + v * 13u) % FFMIN((unsigned)(end - start), 256u);
            data[at / 8] ^= 128u >> (at & 7);
        }
        SliceHeader h = s->sh;
        if (h.short_term_rps == &s->sh.slice_rps) h.short_term_rps = &h.slice_rps;
        unsigned count = h.num_entry_point_offsets;
        h.entry_point_offset = h.entry_point_offset && count ? av_memdup(h.entry_point_offset, count * sizeof(unsigned)) : NULL;
        h.offset = h.offset && count ? av_calloc(count + 1, sizeof(int)) : NULL;
        h.size = h.size && count ? av_calloc(count + 1, sizeof(int)) : NULL;
        GetBitContext gb;
        init_get_bits(&gb, data, extent); skip_bits_long(&gb, start);
        int initialized = s->slice_initialized;
        if (v == 6) s->slice_initialized = 0;
        s->avctx->err_recognition = v & 1 ? AV_EF_EXPLODE : 0;
        inspect(s, &h, &gb, v);
        s->slice_initialized = initialized;
        s->avctx->err_recognition = 0;
        free_entries(&h); av_free(data);
    }
}

int main(int argc, char **argv)
{
    if (argc != 2) return 1;
    FILE *file = fopen(argv[1], "rb");
    if (!file || fseek(file, 0, SEEK_END)) return 1;
    long n = ftell(file);
    if (n < 0 || n > INT_MAX || fseek(file, 0, SEEK_SET)) return 1;
    uint8_t *data = av_mallocz(n + AV_INPUT_BUFFER_PADDING_SIZE);
    if (!data || fread(data, 1, n, file) != (size_t)n) return 1;
    fclose(file);
    av_log_set_level(AV_LOG_WARNING); av_log_set_callback(message);
    HEVCContext *s = av_mallocz(sizeof(*s));
    s->avctx = avcodec_alloc_context3(NULL);
    H2645Packet pkt = { 0 };
    if (ff_h2645_packet_split(&pkt, data, n, s->avctx, 0, AV_CODEC_ID_HEVC, H2645_FLAG_SMALL_PADDING) < 0)
        return 2;
    uint32_t state_size = sizeof(SliceHeader);
    fwrite(&state_size, sizeof(state_size), 1, stdout);
    for (int i = 0; i < pkt.nb_nals; i++) {
        H2645NAL *nal = &pkt.nals[i];
        GetBitContext gb = nal->gb;
        s->nal_unit_type = nal->type;
        s->nuh_layer_id = nal->nuh_layer_id;
        s->temporal_id = nal->temporal_id;
        switch (nal->type) {
        case HEVC_NAL_VPS: ff_hevc_decode_nal_vps(&gb, s->avctx, &s->ps); break;
        case HEVC_NAL_SPS: ff_hevc_decode_nal_sps(&gb, s->avctx, &s->ps, nal->nuh_layer_id, 1); break;
        case HEVC_NAL_PPS: ff_hevc_decode_nal_pps(&gb, s->avctx, &s->ps); break;
        default:
            if (nal->type > HEVC_NAL_CRA_NUT) break;
            variants(s, nal, i);
            if (inspect(s, &s->sh, &gb, 0) == 0) {
                s->slice_initialized = 1;
                av_refstruct_replace(&s->pps, s->ps.pps_list[s->sh.pps_id]);
                if (!nal->temporal_id) s->poc_tid0 = s->sh.poc;
            }
        }
    }
    fprintf(stderr, "observed=%u original_ok=%u refused=%u\n", observed, original_ok, refused);
    free_entries(&s->sh); av_refstruct_unref(&s->pps);
    ff_hevc_ps_uninit(&s->ps); ff_h2645_packet_uninit(&pkt);
    avcodec_free_context(&s->avctx); av_free(s); av_free(data);
    return !original_ok || !refused || ferror(stdout);
}
